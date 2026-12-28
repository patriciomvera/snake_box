import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1779136 : Store4 := (node (node (node (node (node (lf 1138823) (lf 66526426882073) (lf 16643981408) (lf 1138823)) (node (lf 53328528777241) (lf 2007157) (lf 53328528777241) (lf 53328528777241)) (node (lf 106114751783081) (lf 3408241) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115557187765) (lf 11677319203) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 95118293082253) (lf 68725987057741) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482925) (lf 1761463) (lf 1482925) (lf 1482925)) (node (lf 133603213598867) (lf 3375485) (lf 133603213598867) (lf 133603213598867)) (node (lf 532527) (lf 11677581358) (lf 532527) (lf 532527))) (node (node (lf 14161436819) (lf 1612345848116068390) (lf 14161436819) (lf 14161436819)) (node (lf 12416589993) (lf 3350935) (lf 12416589993) (lf 12416589993)) (node (lf 12282290327) (lf 95667712540696) (lf 12282290327) (lf 12282290327)) (node (lf 811075) (lf 119858981978166) (lf 811075) (lf 811075))) (node (node (lf 102814874558603) (lf 16980484269) (lf 102814874558603) (lf 102814874558603)) (node (lf 15906218155) (lf 3342661) (lf 15906218155) (lf 15906218155)) (node (lf 136902151184553) (lf 1335326) (lf 136902151184553) (lf 136902151184553)) (node (lf 62128917192781) (lf 133053390143546) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 1335435) (lf 53332287234073) (lf 1335435) (lf 1335435)) (node (lf 106113677893777) (lf 68727597867061) (lf 106113677893777) (lf 106113677893777)) (node (lf 132504104607919) (lf 3539313) (lf 132504104607919) (lf 132504104607919)) (node (lf 103916399665309) (lf 12482723875) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 43433863553039) (lf 1585320401323032608) (lf 43433863553039) (lf 43433863553039)) (node (lf 100617059377319) (lf 1693419987324829752) (lf 100617059377319) (lf 100617059377319)) (node (lf 12416622771) (lf 3506557) (lf 12416622771) (lf 12416622771)) (node (lf 483359) (lf 11677769774) (lf 483359) (lf 483359))) (node (node (lf 100615582834835) (lf 66528037642313) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745468587) (lf 3359007) (lf 11745468587) (lf 11745468587)) (node (lf 66524279119897) (lf 10201333784) (lf 66524279119897) (lf 66524279119897)) (node (lf 56630687948871) (lf 131953610063926) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 120409073868939) (lf 62129722695729) (lf 120409073868939) (lf 120409073868939)) (node (lf 8707709976289488486540) (lf 3359067) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103916399648923) (lf 12885426206) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728595) (lf 117660629778496) (lf 1728595) (lf 1728595)))) (node (node (node (lf 10134610055) (lf 1558296054712582170) (lf 10134610055) (lf 10134610055)) (node (lf 811043) (lf 2040051) (lf 811043) (lf 811043)) (node (lf 132504104607913) (lf 3375481) (lf 132504104607913) (lf 132504104607913)) (node (lf 106115557138589) (lf 1335392) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 79174434898054) (lf 1089997568963535010) (lf 79174434898054) (lf 79174434898054)) (node (lf 100617059360903) (lf 1711436585663037532) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685090997) (lf 95667175669776) (lf 12685090997) (lf 12685090997)) (node (lf 1581121) (lf 133052584837166) (lf 1581121) (lf 1581121))) (node (node (lf 819738705199775878) (lf 15839543466) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12550791339) (lf 3326245) (lf 12550791339) (lf 12550791339)) (node (lf 101717107974297) (lf 10940022812) (lf 101717107974297) (lf 101717107974297)) (node (lf 14027432139) (lf 105565599039546) (lf 14027432139) (lf 14027432139))) (node (node (lf 8117414157133615939732) (lf 1657386792259289136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96768768655502) (lf 3440993) (lf 96768768655502) (lf 96768768655502)) (node (lf 103366643826842) (lf 14630469662) (lf 103366643826842) (lf 103366643826842)) (node (lf 133605361377491) (lf 131954281152576) (lf 133605361377491) (lf 133605361377491)))) (node (node (node (lf 11476787339) (lf 1810525) (lf 11476787339) (lf 11476787339)) (node (lf 1859747) (lf 1990887) (lf 1859747) (lf 1859747)) (node (lf 102816619602099) (lf 3473785) (lf 102816619602099) (lf 102816619602099)) (node (lf 9298010295745849426076) (lf 100067235512366) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 10403111059) (lf 1908965) (lf 10403111059) (lf 10403111059)) (node (lf 1384489) (lf 139104597410012) (lf 1384489) (lf 1384489)) (node (lf 31339772796951) (lf 9664315408) (lf 31339772796951) (lf 31339772796951)) (node (lf 106115490054320) (lf 105565330604086) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 7969822186296669536392) (lf 68727060930637) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4094042157) (lf 3277117) (lf 4094042157) (lf 4094042157)) (node (lf 101717107875993) (lf 105563585773596) (lf 101717107875993) (lf 101717107875993)) (node (lf 1712209) (lf 12483076154) (lf 1712209) (lf 1712209))) (node (node (lf 18144022470673) (lf 1666395641519816786) (lf 18144022470673) (lf 18144022470673)) (node (lf 62125695672337) (lf 3342691) (lf 62125695672337) (lf 62125695672337)) (node (lf 68723570860061) (lf 16107044894) (lf 68723570860061) (lf 68723570860061)) (node (lf 1540279456911376406) (lf 14362083414) (lf 1540279456911376406) (lf 1540279456911376406))))) (node (node (node (node (lf 1204359) (lf 66526963769429) (lf 16242221170) (lf 1204359)) (node (lf 53328528777233) (lf 68727597867123) (lf 53328528777233) (lf 53328528777233)) (node (lf 97318524493969) (lf 3441009) (lf 97318524493969) (lf 97318524493969)) (node (lf 106115557187757) (lf 11678277678) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 1171471) (lf 68725987057693) (lf 1171471) (lf 1171471)) (node (lf 1876141) (lf 66528306077785) (lf 1876141) (lf 1876141)) (node (lf 8929043885775664726162) (lf 3391869) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 532511) (lf 117659421818926) (lf 532511) (lf 532511))) (node (node (lf 99516339658901) (lf 15504007335) (lf 99516339658901) (lf 99516339658901)) (node (lf 15637815465) (lf 3449251) (lf 15637815465) (lf 15637815465)) (node (lf 828762948696850582) (lf 100065759117336) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 11953940565911115726914) (lf 12214599734) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 120407060603019) (lf 139104396091565) (lf 120407060603019) (lf 120407060603019)) (node (lf 12685025453) (lf 3359055) (lf 12685025453) (lf 12685025453)) (node (lf 9150449853405299277976) (lf 11677319198) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 62128917192777) (lf 136351925076026) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 1335443) (lf 66526963769369) (lf 1335443) (lf 1335443)) (node (lf 106113677861009) (lf 139104933028021) (lf 106113677861009) (lf 106113677861009)) (node (lf 106114751766673) (lf 3359091) (lf 106114751766673) (lf 106114751766673)) (node (lf 139100906021045) (lf 12483584058) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 43433863667727) (lf 1585320401054597152) (lf 43433863667727) (lf 43433863667727)) (node (lf 96218610196615) (lf 1121530463204868280) (lf 96218610196615) (lf 96218610196615)) (node (lf 12685058227) (lf 3383707) (lf 12685058227) (lf 12685058227)) (node (lf 450607) (lf 15369355310) (lf 450607) (lf 450607))) (node (node (lf 100615582834823) (lf 66528037642281) (lf 100615582834823) (lf 100615582834823)) (node (lf 102815948431499) (lf 3178789) (lf 102815948431499) (lf 102815948431499)) (node (lf 66524279021593) (lf 15369175064) (lf 66524279021593) (lf 66524279021593)) (node (lf 15638077641) (lf 133053121708086) (lf 15638077641) (lf 15638077641))) (node (node (lf 981870491076804746) (lf 1657386792527921232) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1433647) (lf 3318163) (lf 1433647) (lf 1433647)) (node (lf 103916399583387) (lf 548894) (lf 103916399583387) (lf 103916399583387)) (node (lf 63227757764691) (lf 119859653066816) (lf 63227757764691) (lf 63227757764691)))) (node (node (node (lf 11208351879) (lf 121510733373595) (lf 11208351879) (lf 11208351879)) (node (lf 1368227) (lf 2040039) (lf 1368227) (lf 1368227)) (node (lf 132504104607889) (lf 3408249) (lf 132504104607889) (lf 132504104607889)) (node (lf 139101174472885) (lf 16241680498) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 1187857) (lf 827491) (lf 1187857) (lf 1187857)) (node (lf 127005875364007) (lf 1711436585663037500) (lf 127005875364007) (lf 127005875364007)) (node (lf 16443220149) (lf 100065222246416) (lf 16443220149) (lf 16443220149)) (node (lf 106115557171361) (lf 136351119769646) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 963870385950048390) (lf 15839346858) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11745452171) (lf 3211569) (lf 11745452171) (lf 11745452171)) (node (lf 106115288719529) (lf 95667980976156) (lf 106115288719529) (lf 106115288719529)) (node (lf 15906480331) (lf 12482887738) (lf 15906480331) (lf 15906480331))) (node (node (lf 10551681742394114621454) (lf 132506990739632) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 96218677297294) (lf 3473761) (lf 96218677297294) (lf 96218677297294)) (node (lf 103366643761306) (lf 786462) (lf 103366643761306) (lf 103366643761306)) (node (lf 16443482325) (lf 133053792796736) (lf 16443482325) (lf 16443482325)))) (node (node (node (lf 13624270987) (lf 68725987057755) (lf 13624270987) (lf 13624270987)) (node (lf 10773348927599370633250) (lf 1990839) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 133603213615283) (lf 3506553) (lf 133603213615283) (lf 133603213615283)) (node (lf 9298023808193998979228) (lf 102266258800686) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 12013723795) (lf 1941733) (lf 12013723795) (lf 12013723795)) (node (lf 3825606697) (lf 139104597409980) (lf 3825606697) (lf 3825606697)) (node (lf 12416639155) (lf 9664462864) (lf 12416639155) (lf 12416639155)) (node (lf 106115490054304) (lf 12214362166) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 1269787) (lf 68727060930605) (lf 1269787) (lf 1269787)) (node (lf 4094009357) (lf 3309885) (lf 4094009357) (lf 4094009357)) (node (lf 106115288703129) (lf 10469769244) (lf 106115288703129) (lf 106115288703129)) (node (lf 62128917192783) (lf 15369453626) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 53328528793629) (lf 1666395641519816754) (lf 53328528793629) (lf 53328528793629)) (node (lf 91880723694654925561987088) (lf 3359079) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 68723570810909) (lf 16241279006) (lf 68723570810909) (lf 68723570810909)) (node (lf 1777753) (lf 15369683030) (lf 1777753) (lf 1777753))))) (node (node (node (node (lf 1335431) (lf 53332287332377) (lf 16644874360) (lf 1335431)) (node (lf 53328528744465) (lf 66528306159669) (lf 53328528744465) (lf 53328528744465)) (node (lf 132503030849705) (lf 3457393) (lf 132503030849705) (lf 132503030849705)) (node (lf 106115557187741) (lf 12214255651) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 25840603766799) (lf 1585320401323098192) (lf 25840603766799) (lf 25840603766799)) (node (lf 1026919682631073954) (lf 1693419988130267224) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 8929061900174174208146) (lf 3416479) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 483383) (lf 119858445107246) (lf 483383) (lf 483383))) (node (node (lf 1237015) (lf 1908841) (lf 1237015) (lf 1237015)) (node (lf 15637881001) (lf 3482023) (lf 15637881001) (lf 15637881001)) (node (lf 1515577) (lf 102264782405656) (lf 1515577) (lf 1515577)) (node (lf 56630151028807) (lf 12214640694) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 120409073885339) (lf 9298240007367613317292) (lf 120409073885339) (lf 120409073885339)) (node (lf 15906250925) (lf 3440975) (lf 15906250925) (lf 15906250925)) (node (lf 1531963) (lf 12214255646) (lf 1531963) (lf 1531963)) (node (lf 62128917192721) (lf 138550948364346) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 89070240874630) (lf 1794139) (lf 89070240874630) (lf 89070240874630)) (node (lf 88521156264080) (lf 9298276040563618513076) (lf 88521156264080) (lf 88521156264080)) (node (lf 132504104607917) (lf 3424627) (lf 132504104607917) (lf 132504104607917)) (node (lf 103916399599773) (lf 12886237248) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 96216999387275) (lf 1859683) (lf 96216999387275) (lf 96216999387275)) (node (lf 127005338443943) (lf 2072701) (lf 127005338443943) (lf 127005338443943)) (node (lf 12148170901) (lf 85771570872336) (lf 12148170901) (lf 12148170901)) (node (lf 450591) (lf 126455514972206) (lf 450591) (lf 450591))) (node (node (lf 118209782161559) (lf 9150634525732254580904) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550774955) (lf 3195173) (lf 12550774955) (lf 12550774955)) (node (lf 94298575369917379513745432) (lf 136349643374616) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1663051) (lf 136351656640566) (lf 1663051) (lf 1663051))) (node (node (lf 1286173) (lf 1657386792527921200) (lf 1286173) (lf 1286173)) (node (lf 96768768688294) (lf 3375457) (lf 96768768688294) (lf 96768768688294)) (node (lf 846779546229620890) (lf 639006) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 63227623530515) (lf 15369502784) (lf 63227623530515) (lf 63227623530515)))) (node (node (node (lf 11208417415) (lf 120960977617050) (lf 11208417415) (lf 11208417415)) (node (lf 1400995) (lf 2040023) (lf 1400995) (lf 1400995)) (node (lf 1466419) (lf 3424633) (lf 1466419) (lf 1466419)) (node (lf 106115557073053) (lf 16644333688) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 82209907429036952849072140) (lf 893029) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 127005338427527) (lf 1711436585662906428) (lf 127005338427527) (lf 127005338427527)) (node (lf 1499191) (lf 102264245534736) (lf 1499191) (lf 1499191)) (node (lf 106115557105825) (lf 138550143057966) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 1253401) (lf 15168258218) (lf 1253401) (lf 1253401)) (node (lf 12550758539) (lf 3162419) (lf 12550758539) (lf 12550758539)) (node (lf 106115288719513) (lf 100066027552796) (lf 106115288719513) (lf 106115288719513)) (node (lf 1504246261309063182) (lf 117660227125306) (lf 1504246261309063182) (lf 1504246261309063182))) (node (node (lf 1318945) (lf 132506990543024) (lf 1318945) (lf 1318945)) (node (lf 1450033) (lf 3490145) (lf 1450033) (lf 1450033)) (node (lf 102816283967642) (lf 1875998) (lf 102816283967642) (lf 102816283967642)) (node (lf 1540279456911474758) (lf 136352327729216) (lf 1540279456911474758) (lf 1540279456911474758)))) (node (node (node (lf 11476885643) (lf 53332555816989) (lf 11476885643) (lf 11476885643)) (node (lf 1417385) (lf 1892567) (lf 1417385) (lf 1417385)) (node (lf 102816619585683) (lf 3187075) (lf 102816619585683) (lf 102816619585683)) (node (lf 532539) (lf 105564793733166) (lf 532539) (lf 532539))) (node (node (lf 14161207443) (lf 2007269) (lf 14161207443) (lf 14161207443)) (node (lf 12416524455) (lf 139104597278908) (lf 12416524455) (lf 12416524455)) (node (lf 101717107859607) (lf 10200793112) (lf 101717107859607) (lf 101717107859607)) (node (lf 106115489988768) (lf 12214452278) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 50029859676187) (lf 16980517101) (lf 50029859676187) (lf 50029859676187)) (node (lf 11879686315) (lf 3547567) (lf 11879686315) (lf 11879686315)) (node (lf 136902151184565) (lf 15369207836) (lf 136902151184565) (lf 136902151184565)) (node (lf 53331750412305) (lf 126456320278586) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 53328528793625) (lf 1666395641519685682) (lf 53328528793625) (lf 53328528793625)) (node (lf 106114751783085) (lf 3285391) (lf 106114751783085) (lf 106114751783085)) (node (lf 68723570745373) (lf 16643981342) (lf 68723570745373) (lf 68723570745373)) (node (lf 66526963769431) (lf 136353804124246) (lf 66526963769431) (lf 66526963769431))))) (node (node (node (node (lf 1204363) (lf 66526963769417) (lf 16913309820) (lf 1204363)) (node (lf 106113677893785) (lf 68727597867093) (lf 106113677893785) (lf 106113677893785)) (node (lf 106114751783057) (lf 3506545) (lf 106114751783057) (lf 106114751783057)) (node (lf 139101174472891) (lf 12215148598) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 43432789811215) (lf 1585320401323098144) (lf 43432789811215) (lf 43432789811215)) (node (lf 1368103) (lf 1693419988130136120) (lf 1368103) (lf 1368103)) (node (lf 1482805) (lf 3441021) (lf 1482805) (lf 1482805)) (node (lf 483375) (lf 11677728814) (lf 483375) (lf 483375))) (node (node (lf 47830836387863) (lf 66528037642343) (lf 47830836387863) (lf 47830836387863)) (node (lf 102816082665643) (lf 3522833) (lf 102816082665643) (lf 102816082665643)) (node (lf 66524279136281) (lf 117657945423896) (lf 66524279136281) (lf 66524279136281)) (node (lf 56630687899719) (lf 15369420854) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 120409073868947) (lf 1974385) (lf 120409073868947) (lf 120409073868947)) (node (lf 15906349229) (lf 3359063) (lf 15906349229) (lf 15906349229)) (node (lf 103916399648939) (lf 12482723870) (lf 103916399648939) (lf 103916399648939)) (node (lf 114912656949392) (lf 12885540928) (lf 114912656949392) (lf 114912656949392)))) (node (node (node (lf 9597689991) (lf 1558296054712647706) (lf 9597689991) (lf 9597689991)) (node (lf 417827) (lf 9150688575524852891828) (lf 417827) (lf 417827)) (node (lf 106114751733905) (lf 3473779) (lf 106114751733905) (lf 106114751733905)) (node (lf 139100906021037) (lf 14362632278) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 96216999387271) (lf 13060754226330580041762) (lf 96216999387271) (lf 96216999387271)) (node (lf 127005875314855) (lf 68727329366077) (lf 127005875314855) (lf 127005875314855)) (node (lf 16443154611) (lf 9663922192) (lf 16443154611) (lf 16443154611)) (node (lf 385055) (lf 131953073193006) (lf 385055) (lf 385055))) (node (node (lf 118209782145171) (lf 15839543498) (lf 118209782145171) (lf 118209782145171)) (node (lf 102816082649227) (lf 3260709) (lf 102816082649227) (lf 102816082649227)) (node (lf 106115288719541) (lf 10469228572) (lf 106115288719541) (lf 106115288719541)) (node (lf 119860459298954) (lf 138550679928886) (lf 119860459298954) (lf 119860459298954))) (node (node (lf 121506840682651) (lf 1657386792527724592) (lf 121506840682651) (lf 121506840682651)) (node (lf 96768768688270) (lf 3408225) (lf 96768768688270) (lf 96768768688270)) (node (lf 103366643826858) (lf 14362001438) (lf 103366643826858) (lf 103366643826858)) (node (lf 63228026216531) (lf 126456722931776) (lf 63228026216531) (lf 63228026216531)))) (node (node (node (lf 10403045515) (lf 120410617757850) (lf 10403045515) (lf 10403045515)) (node (lf 1466531) (lf 2039991) (lf 1466531) (lf 1466531)) (node (lf 92484965266054652776169490) (lf 3449251) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 139101174472877) (lf 16912769148) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 114909770817679) (lf 1876195) (lf 114909770817679) (lf 114909770817679)) (node (lf 8486285992611741450374) (lf 1711436585126035516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 3825655859) (lf 105562780467216) (lf 3825655859) (lf 3825655859)) (node (lf 106115288670369) (lf 102266795671606) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 119309428072601) (lf 1941613) (lf 119309428072601) (lf 119309428072601)) (node (lf 1417261) (lf 3211577) (lf 1417261) (lf 1417261)) (node (lf 136902151184567) (lf 102265050841116) (lf 136902151184567) (lf 136902151184567)) (node (lf 1504246261309030414) (lf 12483035194) (lf 1504246261309030414) (lf 1504246261309030414))) (node (node (lf 18144022470681) (lf 132506722107568) (lf 18144022470681) (lf 18144022470681)) (node (lf 62125695688721) (lf 3514795) (lf 62125695688721) (lf 62125695688721)) (node (lf 1548349) (lf 15435874334) (lf 1548349) (lf 1548349)) (node (lf 1540279456911474710) (lf 138551351017536) (lf 1540279456911474710) (lf 1540279456911474710)))) (node (node (node (lf 13624369291) (lf 68725718605853) (lf 13624369291) (lf 13624369291)) (node (lf 1482921) (lf 1892535) (lf 1482921) (lf 1482921)) (node (lf 133603213631667) (lf 3219847) (lf 133603213631667) (lf 133603213631667)) (node (lf 532535) (lf 11677491246) (lf 532535) (lf 532535))) (node (node (lf 12013756563) (lf 1892455) (lf 12013756563) (lf 12013756563)) (node (lf 15637749927) (lf 139104060407996) (lf 15637749927) (lf 15637749927)) (node (lf 12416639143) (lf 10939990040) (lf 12416639143) (lf 12416639143)) (node (lf 106115221553312) (lf 117659958689846) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 102814874558611) (lf 16175177901) (lf 102814874558611) (lf 102814874558611)) (node (lf 12684992683) (lf 3293509) (lf 12684992683) (lf 12684992683)) (node (lf 106115288604825) (lf 286750) (lf 106115288604825) (lf 106115288604825)) (node (lf 62127843434513) (lf 131953878499386) (lf 62127843434513) (lf 62127843434513))) (node (node (lf 53328528793617) (lf 16309313715) (lf 53328528793617) (lf 53328528793617)) (node (lf 132503030849709) (lf 3375473) (lf 132503030849709) (lf 132503030849709)) (node (lf 95507501207548606221221916) (lf 16912449566) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 53332287348761) (lf 1876064) (lf 53332287348761) (lf 53332287348761))))))
set_option maxRecDepth 65536 in
private def p1779136 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb22204c32b05f5 0xc5c18a42c98656 0xc5418b83028817 0xc5c178440d84e2) (w 0x1046115840f862a 0x91c1524413854e 0xb2616482ec882b 0x3ca20bc32b05fd)) (q (w 0x103420a441981a2 0x106e0688366881b 0x214115441d86c6 0x6b41b4441f83ca) (w 0x6741cd43b98772 0xc7416a44218342 0xbee20b82fa85ab 0xc76077801b04a5))) (q (q (w 0x108e191832505dd 0x6fa212c2f705e9 0xb2411444278222 0x6941b3407380e6) (w 0xba619582e88593 0xba4190442985da 0x10b61cb800c8857 0x321c6c38d0019)) (q (w 0xe2c00643918722 0x70c16082e08717 0x2cc076442f85a2 0xb9e19582e68863) (w 0x6760ce81a906d1 0x6f2219c3870019 0xbb221ac19701fa 0xc94191443785ce)))) (q (q (q (w 0x60408080a48647 0xedc1e383870732 0xe3c052432581c6 0x8f415d438787f6) (w 0xe5c052438f8476 0x6b41b14397880e 0xd9221cc39907f7 0x10e40d5c1af0356)) (q (w 0x26c16082d08877 0x67e0cf83648583 0x60c0dc80dd02dd 0x10f606880ec85a3) (w 0x6e221fc0d104a5 0xcac17144418212 0x11160eb82ed0887 0x111e1b181a90735))) (q (q (w 0x111c0d781a706cd 0xda40d083628893 0x68c0d7839c8343 0x91c12041a18342) (w 0x112e1bb83790483 0x91c22582fb04e1 0x3217dc37706f2 0xbec1be43838706)) (q (w 0x2de04980b685f7 0x9d413981cb0499 0x2a408080f0849b 0x113608c816e8897) (w 0xb14182444f8302 0xe8c0fe83b2858b 0xc3618b830c860b 0xc9a185c32b0615))))) (q (q (q (q (w 0xb0e18a82b50586 0xdf218ac20b054d 0xc0218bc37f0506 0x51c18a43018646) (w 0x26411b8230828f 0xcae00f8254862b 0x9cc13a81cb03cd 0x79e20b82e28397)) (q (w 0xae2171c0d101dd 0xa4411842b984ba 0xa7c11842918526 0x4241bc42318536) (w 0x11460338214882f 0x114e06f80e301dd 0xafa22ac1530371 0x61c15e445783e6))) (q (q (w 0x85e0f8821688b3 0x6f219fc33f0019 0x26a22dc1bf0262 0x794115442f885e) (w 0xbde17b830688bb 0x117e0fc84370455 0x5ba230c0870375 0xaa2231c12f0266)) (q (w 0x91c208c20b0822 0xbd617b82f488cb 0x9bc17bc1db0741 0xb8617081c288cf) (w 0xe9a234c29b0871 0xbd41124305860a 0x6b408f839888d7 0x10a4114446d8892)))) (q (q (q (w 0x6840c384488853 0xbde17b822488df 0x892238c0750455 0x70a21bc1f9086e) (w 0x103c15241c385be 0x1116222822a85bf 0x682236c46d06c5 0xfee1fd839902ae)) (q (w 0xa3a092c0970249 0x25c091428f847a 0x8f611e828c8247 0xa42132c23b04c9) (w 0x264118428d8132 0x23e04781168133 0x26a048c091045d 0xb3404d41178596))) (q (q (w 0x26e167809a845f 0x8ba118c2dd058d 0xbf404d422f863e 0x70e17581c28137) (w 0x32049c0930019 0x25c0064095812a 0xa461b0800c812f 0x32163c3930019)) (q (w 0xe5400642cb86a2 0x1600280a4801b 0x292004c0090149 0x704048400b8016) (w 0x55c1cc40918466 0x7060d2839d014b 0x8ce0048005012d 0xaca166c02703a9)))))) (q (q (q (q (q (w 0xe0a167c26f0602 0xb76004800b000a 0xb92175c187057d 0x5541a042e5861a) (w 0x9ec17281d485fb 0x83e215820e85cb 0xb72052c1ad0149 0x5761d5815d02c2)) (q (w 0x7061cd84210381 0xa9a180c0130125 0xa7c1d642c38586 0x964217430d8732) (w 0x60c0de425984b6 0x4cc15f431f821a 0x6140aa84608267 0x6b40d084490732))) (q (q (w 0xb761d582dc86a3 0x9f409c829f0731 0x108c113413983ee 0x61c0b9427d856a) (w 0x354030817286c3 0xe4e0ab81b88707 0x8a41cac423056d 0x62c15e439d8446)) (q (w 0xfc09143ab8516 0xe62210c16f02e6 0x3340b7442b852e 0xbd41144473823e) (w 0x11de13182ba88eb 0xaea23cc1830371 0xbd4137447b84c2 0xad223fc22908fb)))) (q (q (q (w 0x103c11344818506 0x51c20a830c8907 0x4860908174828f 0xc3613582f50455) (w 0x92416fc2df0455 0xbd4138448583c6 0x7da17ac1e508ba 0x7bc0fa448783de)) (q (w 0x12260c0839a83eb 0x1122245c0f50371 0xe54113448d830a 0x11ac138448f8446) (w 0x11e40c082dc88d7 0xd8c0d6842a8923 0x79423e845c8857 0x124e111827c88fb))) (q (q (w 0x5dc03a848d06a6 0x88c041827c892b 0x125e0ab843884fb 0x92c143817d085d) (w 0xac415b81e103c6 0xb14191826f04da 0x49c11382f305de 0x42c1a982dd0446)) (q (w 0x11f4198810f0112 0x3d41c0839f0752 0x103c0a341e180ea 0x21c198834108ba) (w 0x4e20a3c0750112 0x96414e83a303d6 0xa9c0bd824b075a 0x102c15a82a5082a))))) (q (q (q (q (w 0xbc4173830b0646 0x88c11382ed05de 0xa0c242814706a6 0x1d41c0839f0752) (w 0x51e23483b08273 0x6e40dd81e10272 0xa761d981fb074e 0x103e111848d06a5)) (q (w 0x7941d682470819 0x43c1cc8331053e 0x6441cd82dd034a 0x103607180f5030a) (w 0xe6c14f81a50731 0xb7420a8181075a 0xcc4193810f0816 0xd4c111827d056a))) (q (q (w 0x38c0bb8283081a 0xcc40f2846a84fb 0xb741a9810f0446 0x6941cd8181030a) (w 0xa6c1d68399048e 0x3d413e83b10532 0x7ec0df827d81c6 0x125414181468533)) (q (w 0x7ec1d3829d0532 0x4dc04742998766 0x24413c827b03da 0xb0408b82f905aa) (w 0xa641d7408f84b2 0xb7408583308123 0xe641a0814f083e 0xd8c06081ad06a2)))) (q (q (q (w 0x4de0de81fb022f 0xb740d281530731 0x4c40c281950736 0xa1c12c846683db) (w 0xa9c12582490512 0xbc4162840b0552 0xe041cf83a905e6 0x5140fd813704f3)) (q (w 0x4de0de80f5075e 0xd4c111827905ed 0x7ec0de80f5026e 0xaa209bc3af028a) (w 0x102c13c82b704d2 0x9a617782f10646 0x7b41a9822305ee 0xada0f6c14502ee))) (q (q (w 0xb64170817f0442 0x35c04d82c104b2 0x92c1248289050e 0x54c15482a705ba) (w 0xe64191840b029e 0x6a40d682ef05e2 0x224198836308ba 0xe041cf83a900da)) (q (w 0x26e03a81450362 0xb4c07d80330119 0x9e415b80d9045e 0x924144828704b2) (w 0x102c15482a70496 0xbdc17782f10646 0x15c04d83530446 0x2440a281ed026e))))))) (q (q (q (q (q (q (w 0xe7c1d4842b0766 0x6c41da83af0702 0x96202bc1fb074e 0x23a048c289050e) (w 0x5ec0bc824b0492 0xa9c152841502fa 0xc2c14182b50562 0x102c177832305da)) (q (w 0x4e4158408f85e2 0x52c15440d78506 0xbf41cc40fb8496 0xeca03ec1ad00fa) (w 0xb7406182ab04fa 0x6fc07184490302 0x122209bc2810376 0x30c1cc82dd034a))) (q (q (w 0x6fc07182ab052e 0x924138414b8376 0x4dc15a41a583c6 0x6ec0bb82ef0646) (w 0x52c1d9413785ee 0x9c415a82a30502 0xbcc17782c50646 0x1ec19881e50452)) (q (w 0x61416e8353021e 0x3d41b184490302 0x4dc0bb81bf01c6 0x4de1d781bb081e) (w 0xecc06b829b0761 0xd8c0d68399052e 0x1d411382ef0646 0xe9c02b8137075e)))) (q (q (q (w 0x5ec15a40d7876a 0x9bc12582a304b2 0xbbc162832304e2 0xcc40f2822905e6) (w 0xd04230808b06a6 0xecc10182070416 0xea40dc80f50856 0x52e03a8381073e)) (q (w 0xc8c15a8091056d 0x124411480b905de 0x22c198844903ca 0xecc103820b0682) (w 0x52c0bb81b50856 0xe041cf83a901ae 0x15c09b8075075e 0x78206bc3b5074e))) (q (q (w 0xa5c1d9820b0272 0xe640b8846d0762 0x11240dc81ad00ca 0x21c246834106c6) (w 0x86c11183a506a6 0xed41d7813701ae 0x11f202bc057074e 0x69415383310122)) (q (w 0xb14205810b01f6 0xbcc17882dd0682 0xe64113814f02aa 0xe7c1d481ad00fa) (w 0x30407a81450702 0x6f424b83b306c6 0x7040c1815c81af 0x89c03e836281f7))))) (q (q (q (q (w 0x5dc07d83b304d2 0x45a03ec14501ae 0x3d41fd83b304f2 0x88c2078353037a) (w 0x1f60a283af00fa 0xd0406bc1550871 0x1f424b83b30416 0xd4c047814680fb)) (q (w 0xe7c1d482270136 0x1d41da83af0702 0x15c03e84970766 0xeca047c3b5074e) (w 0x26c052c363014a 0xebc047822306a6 0xed41d3805700fa 0x1f410580a480fb))) (q (q (w 0xe9c02b80d70682 0x1f6067817280af 0x75a047c0d102e9 0x92c12c409b8886) (w 0x2421940a58492 0x3ee00283c70016 0x5ca08bc02f01e1 0xc5412a413781a2)) (q (w 0x51e09582bc8273 0x73a0a5c11b02dd 0x57612a825103a6 0x3b207dc3c701f5) (w 0x60407d40ad815a 0xfc0b7417b8306 0xb341b2403f82e6 0x69622181cd077a)))) (q (q (q (w 0x88c1e0806506a9 0x69417682290436 0x3bc00980ec834b 0x3de07a80f70732) (w 0x7061e481df0665 0x9320e7c083069d 0x66a0f0c09d01fe 0x11e20cdc0e30256)) (q (w 0x39c13241e3821a 0x496095812483db 0x74e12881d304a9 0xa6014802b065d) (w 0xa41b680250671 0xa60ef8270804b 0x752015c1db0619 0x7b40b9420383b6))) (q (q (w 0x3ca0f6c1d304a2 0x10a4108420781a6 0x141634249843a 0x12125c4030012) (w 0x8ca134c10101fa 0xf0a13cc10101fa 0x141c5427d835a 0xd9214cc3db0012)) (q (w 0x24c076429d8592 0xa960048005012a 0x12155c3750011 0xaac14842b186ea) (w 0x3ec0d682ab8562 0xac41ba800a8563 0xc2158c0fb035a 0x3b400982b5802e)))))) (q (q (q (q (q (w 0xb06063817301de 0x3bc07680170601 0x6f404582c0858f 0x56c0aa82b10306) (w 0x6ac06b42c182be 0xeda06bc2c102aa 0xa620d5c1ad0352 0x6ac14e42998016)) (q (w 0x35e0aa80d70583 0x9a4004800b0521 0x3f407d81ad06ea 0x35c0af815b02aa) (w 0xb1a06bc1550876 0x2c15240fb807e 0x3ee07d817282b7 0x57e1ba815b018e))) (q (q (w 0x67e1dc81a3033d 0x9a61ba800b0555 0xafc15d81f3051d 0xa9609d816e83e7) (w 0x9a41b380dd01c6 0xaae09f80ec81bb 0xd9c13480c701ba 0x5640a881a1033a)) (q (w 0xe3206ec0d7033e 0x33c00282c98016 0x942166c3ed018e 0xb3415242d381ca) (w 0xf440d0815102b2 0x3740d1819f033a 0x2416442a581ae 0xaaa164c3ed000a)))) (q (q (q (w 0xb3416482a501c6 0x56406e81a307a2 0x6740d0819f02a2 0x120c15340d781ae) (w 0x944073816e81bb 0x38e06680990276 0x94c11681cd05c9 0x7241f4415184a2)) (q (w 0x4c40b7415987de 0x30405e80ec8263 0x94e0c78420817b 0x782147c457051d) (w 0x4a409842a584c6 0x8f6147823c8263 0xd5a147c47504e1 0x1112155c3450102))) (q (q (w 0x79423242d583ba 0x76c12442d9810a 0xb860c081ba8493 0x6fa172c0d10261) (w 0x35c17bc1bb064a 0xec04742f98686 0x6fc0cf42fd8072 0xb84134430181ae)) (q (w 0x35c180810101fa 0xc060cf843b067a 0x67c18081ad05f1 0xbe621d80eb02ca) (w 0xa4216ac1c905a9 0x572180c433035a 0x34412a415d81a2 0xc9612b843e861b))))) (q (q (q (q (w 0xde2193c27d06e5 0x2f219cc3c9035a 0x5840df435181a2 0x3ac0b282f682c3) (w 0xd960d6819f0876 0xd961b282e50875 0x95c05282730791 0xc8c20582b70552)) (q (w 0xa1c14482ef05e2 0x82c11180dd044e 0xf0c1e283850776 0x5840628077079a) (w 0x5dc0c2817b06aa 0x67c17c8145037a 0x3ac0b282f7035a 0x1de0d6819f0876))) (q (q (w 0x1dc1e781870379 0xac203bc1ad033e 0xd9403b80fd0202 0x6ea03bc19f0876) (w 0x11f2052c18105ca 0x5ba062c20b010a 0x5940dd8129083a 0xac40c0807701d6)) (q (w 0x67c21d80fd0202 0x9a405581168253 0x45e06380cf012a 0x3b4017802d0125) (w 0x9a2017c11701de 0x6fc0c1818106a2 0x67c03b8129037a 0xc9413741178876)))) (q (q (q (w 0x4400a80f08253 0x41407f826882c3 0x274050815e81ff 0x262072c0e701ca) (w 0x76c114422786ea 0xa260c381b8850f 0x4ce12e81330571 0xa2e145818b0575)) (q (w 0xdca15cc0650429 0x8041a242e583fa 0xa841b742ef87c6 0xbe60b282c085ef) (w 0xd260fe82010691 0xd241a681ff0801 0xfe410583468693 0xdcc105833c868f))) (q (q (w 0x4040a981be869b 0xd241a383fc86a3 0xd26083832e868f 0xd9607e81970371) (w 0x41c19781e5051d 0x11040dc837901ea 0x6600c80ec851f 0xdba1c0c0a904d1)) (q (w 0xa5c150837d03fa 0x6a414e8373070b 0x644134429d82ca 0x34c18e4399832a) (w 0x6600c80f081a7 0xc76088810d04d1 0x30e06180bf01e1 0x118a1cdc1c908bd)))))))) (q (q (q (q (q (q (q (w 0x7741de439f81a2 0xa3611b828c874b 0x6aa04cc2370131 0x2c119407780ee) (w 0x8ce05182a48357 0x962071c0a301c5 0x8d40484259846a 0x78605181e08123)) (q (w 0x8d6121827f0629 0x852121c3db0531 0x4240e042158432 0x56c16e41c1820e) (w 0x9dc13a823901ce 0x6f422d815304ff 0x76417c81a7037e 0xa740bc848e834f))) (q (q (w 0xa660a781b882f3 0x22419781dd06d9 0x69c03a8179069e 0xdfc0ec827504ae) (w 0x53c0ad41798352 0x5e41b941a782a6 0x76413a825d0352 0xe4c1264179833a)) (q (w 0x3bc05180e108a6 0xa9607880b30896 0xe4e0a9814f05b9 0x8e611c823b04e5) (w 0x54c11f825f0499 0x11240d48375034e 0xea617c819d02ca 0xc40de803704e9)))) (q (q (q (w 0x3b400c80df01c2 0xa941d483770166 0x11240d48375034e 0xea617c819d02ca) (w 0xede212822b06e5 0x1d412282a90636 0x37c07081bd04e6 0xa741d480b101da)) (q (w 0x69c0a2837d02f2 0x67422481a906ea 0x7821d4c16505f2 0xee607380df0862) (w 0x93605980a90499 0xf1e00c803101e1 0x440a1829b0249 0xdc1e381258006))) (q (q (w 0xdd413a824d01e2 0xacc1db8328878f 0xdfc14d837b062e 0x1d40bc829d04ba) (w 0x6e41e3825702ee 0x67422483a9037e 0x5e60b281a905f2 0x5e21d4c1c906d9)) (q (w 0xdca0bcc2f9052e 0x59422443b78926 0xf2614b82f8878f 0x54c0a780c904d1) (w 0xfbe14f82f887b7 0x3b21edc1a907b5 0x76c22243f98192 0xdbc1b683730392))))) (q (q (q (q (w 0x6fc03a837906ee 0x6740bc829d0352 0xa84078802307de 0xbe407683db05f2) (w 0x76c1cd43db833a 0xfee0ed837287df 0x53611782d70299 0xe6401080c901d1)) (q (w 0x8ac1978081069e 0x9ac12b8373083e 0xc64162829d07f6 0xdf4123831b084a) (w 0xddc0bc83790792 0x9a406b833d0166 0xf6c054819d029e 0xaa41b681a905f2))) (q (q (w 0xf241be8247053a 0x2cc1bb817906f2 0x6fc0d482f907b6 0x76c1b64021833a) (w 0x5140df40c986e6 0x9a2010c19d0042 0xdfc1b281b90326 0x71405d81450122)) (q (w 0x102c12082710552 0xbcc1788409058a 0x8ac16f802b05da 0x1d405480a7053a) (w 0xdf4123835f06d6 0xf6c05983770792 0xde401083fb05f2 0xdcc0d4819d02f2)))) (q (q (q (w 0x59422481a906da 0xae1c981ba8043 0x6a40f283490339 0x6a41b983c70042) (w 0xd3c1cc81ba8123 0x894115821d00ea 0x3f4134814f053a 0x6a401083c70202)) (q (w 0xdda05dc19d05f2 0x5960e480e9853e 0x5940fa829b06f5 0x6a405d82ed05ce) (w 0x2ee04882f9053a 0x4ac21284710375 0x29c1388143060e 0xa5c1be82fb048e))) (q (q (w 0xa7414f83770392 0x53c048826701ea 0xf1c08080fd04d2 0x67417c81a90042) (w 0x12c03182908257 0xe6402180710092 0x21410c834f067a 0x117c21b80750106)) (q (w 0x41c19782f9053a 0x67408080fd04d2 0x1140d48021078e 0x2ec1b8812b02ca) (w 0x10e17c81a90122 0x10c1b782a105f1 0x6a41b683730352 0x9440e982648087)))))) (q (q (q (q (q (w 0x1c6109824e80c7 0xf1c02184170339 0x57a010c1a90042 0x4240a781b302a6) (w 0x50a021c02106ce 0x56c05480ed02ce 0x10c22084790302 0x841b381090472)) (q (w 0x8421e83668087 0xe7419340838212 0x9cc13b825703b2 0xdfc1a78083017e) (w 0x5dc0c0818502b6 0x8e422084790512 0x1d401083670212 0x34407d40438086))) (q (q (w 0xd9c042c1b30107 0x10c048c1090042 0x6fc18f81a68087 0x2ee0848239022e) (w 0x24601083670122 0xd9c05d82fd0085 0x95c1ca412b8042 0x57e0ee82730452)) (q (w 0xc9c1b680bf0446 0xc040178019065e 0xa241bf817700ea 0xd3c23c818104d2) (w 0x5840488441030a 0x841b380bb0086 0x10f2017c12b0212 0x9a401780438152)))) (q (q (q (w 0x24422084790302 0xbe084802106ce 0x8e40d3813d07f1 0xc422540918212) (w 0x11040c881950486 0x4240b080890122 0xe401d808f000e 0x123c1f240078042)) (q (w 0x2ee010825704ba 0xf4c059839b07b9 0x840ec803701e2 0x5dc220412b80ea) (w 0x4ac13a80910176 0x7fc0038357011a 0xf5403a810907ae 0xec027808f068a))) (q (q (w 0x8402480450072 0x1c17e82c0800f 0x69c0ab83b8800f 0x8e40df81bd00ee) (w 0x31c1c5403b8212 0x69c09e80ed0032 0x4240b082390042 0xbb40e4809a809f)) (q (w 0x88c026822907aa 0xd5c03a83d7011a 0x2cc1e983dd0042 0xf9407681d9006e) (w 0x37c0ca827f0046 0x2740c182a506ca 0x42407580210142 0xec003804f0882))))) (q (q (q (q (w 0x50400c404d805e 0x4240b080210716 0x1de017803b000e 0x1dc0c0804302b5) (w 0x8e40278441009a 0xbc01d80070212 0x48c10b83c0809b 0x88c039817500ba)) (q (w 0x9c00d8181079e 0xccc1e1835503ba 0x3bc16384410512 0x35c0458087077a) (w 0x10cc0298051019e 0x584003804d0582 0x1d40d68109008a 0x57a003c02f0076))) (q (q (w 0x6e00c83bd017e 0x95c13980310185 0xd54111801b056e 0x5ec14483cf010e) (w 0xf0c06b844102ee 0x1d4160808b0666 0x42401781ad0076 0x10941d282288037)) (q (w 0xd54111801b0652 0x35c14483cf010e 0xb0404583330786 0xbc0d6803b00ea) (w 0x2ac21e401b8212 0x35c220817b0036 0xbc0d682c10212 0x1360ee84108037)))) (q (q (q (w 0x13e16081090879 0x424027801305c5 0x5c0b9404f8582 0x61404480310582) (w 0x13c01782c10076 0x5ea028c10901de 0xc0413b803f017e 0xec0d6802d006e)) (q (w 0x3bc076804f005e 0x23408482c101a2 0xec16080d100a2 0x56a00dc01b005e) (w 0x69a016c1830302 0x934016844104be 0x8e407680a9052e 0x50a027c01b0212))) (q (q (w 0x11040b3802d0152 0x8e402780c7034e 0x1e00d80070212 0xb60fc81c907a5) (w 0x95c1eb81fd091d 0xf941f1824d07aa 0x64c14b82a106ae 0x42411c82430322)) (q (w 0x2a4017803b00ea 0x5dc00380210036 0x13c14b83b8809f 0x13e00d81090882) (w 0x69c0ab825f03c1 0x42411c80b3009e 0x2ec13a404f8036 0xdc177835707ae))))))) (q (q (q (q (q (q (w 0xc41ea808b0112 0x11040bb81250542 0x6407880750042 0x6c003804f0212) (w 0xf5a028c02f0076 0x91401b8335009a 0xd14070827304ea 0x1440a280d7034e)) (q (w 0x8e401083e307a6 0x6c017803b00ea 0x13c07880ed000e 0x1e00d82970212) (w 0xbe18e81af05b9 0xee00382970875 0xc01c80b70285 0xe1416a836c8007))) (q (q (w 0xddc197837306de 0xa8414f81af004a 0xe8401382d4804b 0xeb419883a70746) (w 0xec012830506c6 0x6ec03a81b90226 0x6040a7829f0542 0x96003843b0892)) (q (w 0x1152026c25d05d5 0x444017404f8222 0xbe0128007021a 0x1461c981af04d1) (w 0x11240df831f02a6 0xbc01280070876 0x1c028843a80a7 0x6bc1da4051804a)))) (q (q (q (w 0xb941db405d86fe 0xd3c1bd836f062e 0x1d401d81af06fa 0x14c0dc848d02ee) (w 0xa84017828900ba 0x1ce00384490876 0xa0c1d383050925 0x1cc1d983530762)) (q (w 0x1d401d843b0542 0x14c0dc848d02ee 0xbc224828900ba 0x1c21d829b000e) (w 0xcbc044834e80e7 0x104c06e81dd0446 0x82c0a2805d062e 0xdec06b833d06fa))) (q (q (w 0x14c03a80730536 0x1de003843b0076 0x23e131823d08ed 0xa6c047807706d9) (w 0x14402981b3004a 0xec003843b02a6 0x960d7837300e6 0xa0c20981d904e9)) (q (w 0x112402e84730762 0x6cc0a28075005e 0x10ec0a9805100a6 0xec1d983a70416) (w 0x35c00380250682 0xa0406e402f80e6 0xbc15f84770432 0x51403a83a70416))))) (q (q (q (q (w 0x54c02880530366 0xd0401d83b30876 0x1cc06b8007004a 0x82c11180dc804b) (w 0x14412f8024805f 0x1c21d807302a6 0x960f381d6800f 0x10142018283080d)) (q (w 0x10b4141824a8077 0x14004800b001a 0x4640d5400d8076 0xd3c0d683548077) (w 0x7fc14a836e80a3 0xcbc062847d06fa 0x1c19c8075067a 0x67c19380870112))) (q (q (w 0xef2029c2c1022e 0xc241188035004e 0x6b419981e504de 0x144044832700a6) (w 0x36412d817d01b6 0xce4160811700ea 0x48a01ac19f000e 0x1040f8817f024e)) (q (w 0x19415c82db02e2 0x8841df83c10386 0x82410282190436 0x8420f822903fe) (w 0xeec0bb811700ea 0x4da020c1e5078a 0x3dc094405380ca 0xfc0b98301034a)))) (q (q (q (w 0x1d421d80d10706 0xbcc16281e502ee 0xccc04383430082 0x14408b83270112) (w 0x6c40038339006a 0x84201ac2c1033e 0x1940948371039a 0x20c0b980f500b6)) (q (w 0xbcc17482c501a2 0x1d421d822905da 0x6b419781e502ee 0x1441938089006a) (w 0x1c19c82c1022e 0x14c1b84041833e 0xd40d680410436 0xb0421d8051064e))) (q (q (w 0x6b41e0403582ee 0x77c0a8404186e2 0xcbc1bd836d00a7 0xf2c02983bc80bb) (w 0x14e02e81ad0666 0x17601a8223064d 0x67c00380530671 0xf2c14183cc80a7)) (q (w 0x1ce18b837a80cb 0xef2032c065035a 0x6b406440778382 0x1c19c843b00ee) (w 0xab40324077833e 0x5cc00f806a80cb 0x6b41b64091807e 0x122c137409b877a)))))) (q (q (q (q (q (w 0x80c0e68325016f 0x23419980d7004e 0xd403681770876 0xb14176844303b6) (w 0x45c03a828705e6 0x1c19c805d0582 0x9e0d68327033e 0x9c05dc1070105)) (q (w 0x67c16081770876 0x10ec05d832e804f 0x9c0cf82c102ee 0x9ec08d837a8177) (w 0x20c08a822d04f2 0x3440b7803f04a2 0x5dc21d8257055e 0x1d414382ed0616))) (q (q (w 0xce402e82c1022e 0xdd4193819f000e 0x23406b80b7004e 0xbcc16280bb0066) (w 0x45c03a81db050e 0x67c00383390582 0x17401a806d02ee 0x79423f4027864e)) (q (w 0x9e013809a8067 0x10201ac0b50629 0x16c03383270492 0x2ac18a83010242) (w 0x14407680d3015a 0x6040c281b50562 0xce408b80750306 0x344128819f000e)))) (q (q (q (w 0x10ec160843f039a 0xa4c03240418136 0x2d4079802300a6 0x9e4180811b062a) (w 0x3ec08a801f020e 0x1040b7803f02e6 0x34421f8251046e 0x67c160843b04ae)) (q (w 0x14e14682548083 0x18c00f80350125 0x7340ea802301e6 0x19417f844300a6) (w 0xac4167826f0236 0x3d407e810100ee 0x67c0038339055a 0x26c21d8041004e))) (q (q (w 0xb040b9803f02de 0xadc2118286803f 0x61402883270446 0xce408b807501f6) (w 0x1c21d8041004e 0x9e04d82c1033e 0x67c01381b5003d 0x10ec06882c1022e)) (q (w 0xa5c039401f8582 0x63401d40278536 0x5b201ac17502e6 0x106a020c1890232) (w 0x43c01d40518042 0x47c0b740538216 0x61402f816c80bb 0x1b6066826880cb))))) (q (q (q (q (w 0x942039c0b10521 0xd9c06880e5044e 0x5c14840938042 0x73414f81388137) (w 0x34420c802303aa 0x77c13782ff0886 0x67c054829b01ea 0x4141bc802106ce)) (q (w 0x2ae1b682570342 0x841b380d10341 0x30421e81a0815b 0x4fc010836702a6) (w 0x2b40a7806c816f 0x1b60108367016e 0x10ec08b81b70109 0x2160108367033e))) (q (q (w 0x2de0a980bd0341 0x2dc134818302c5 0x4ec036816f0262 0x841b38085052e) (w 0x88c1b9406d81ae 0x2de1008486810b 0x10ea05dc18f04d1 0x84c048405180a2)) (q (w 0xb1403b826e8123 0x10ec00d8339061e 0xa3a03bc0f5033e 0x9ec193847d0546) (w 0x24412a822d00ee 0x95c10c806f06f6 0xaec15e81150236 0x144231817302de)))) (q (q (q (w 0x1d400d833906fa 0xac407a8187022e 0x41c197810106ca 0xd9c00f837f0512) (w 0x10ec0cf806d0042 0x864019832680a3 0x14414583ab04ae 0x41c08082b1065e)) (q (w 0xdfc144836501ea 0x7c00d833900ea 0xd9c0cf843b022e 0xea00dc06d0042) (w 0x3fc07640338126 0x106030804080a3 0x120203bc2970035 0x2ea05fc21f041e))) (q (q (w 0x7bc05f837f0316 0xa6c1b780a906f6 0xa840a1834f06e2 0x16c01c805f00ce) (w 0x1b401f817502ee 0x6c08e807706fa 0xfa02fc02106ce 0x4740b740bb88de)) (q (w 0x2fe0f780be8183 0xdc414d836f06f6 0x5d402d80670542 0x2ec1bf80c102ee) (w 0x17c0d08065069e 0x6c0108367023a 0x68202fc07706fa 0xd9c0c2806100e6))))))))) (q (q (q (q (q (q (q (w 0x18a032c01b0042 0x1ce0d080070306 0xdc403482910162 0x1dc1be837f017e) (w 0xdec04c805b02ee 0x6c150836f0536 0xd9c0ba8065069e 0xe02032c05f0042)) (q (w 0x194237818b031e 0x19600d802106ce 0x9a408180110569 0x62c0c782c701e6) (w 0x17c010836708de 0x26e008809a8177 0x2ec04d80f300e5 0x1b404c80650286))) (q (q (w 0xd9c0ba805f0036 0x77c01240658042 0xdb419780290392 0x8c07a8103048e) (w 0x3cc076837706de 0x1441bc829f0542 0xdd40c7803b0152 0x6c08c807706fa)) (q (w 0x96010836700ca 0x940b4809903d9 0x6c032811900a2 0xca012c02106ce) (w 0x1941ba80250152 0x9601083670036 0xc2c19080850901 0xd9c0f6822d04f6)))) (q (q (q (w 0x684003837d0042 0x1dc1bd831706fe 0x6842378185069e 0x45408f8169004a) (w 0x6c010836700ca 0x11341b3402582ee 0xa6012801b0042 0xa4019c0ff0105)) (q (w 0x91c1bc80070342 0xd9c012807706fa 0x9401940518042 0x1c0d0802106ce) (w 0x6c0108367089a 0x940b74033804a 0xbda032c02106ce 0xc0c205841505ca))) (q (q (w 0x3d40f9825704da 0x1dc1be806d0512 0xd9c00d802500ba 0xcc1bc80290042) (w 0x18a014c36900a2 0xc5403681b905a6 0x6c012805d047e 0xda4019802106ce)) (q (w 0x1b40dc40298052 0x40c055832e8067 0x24c01d8251058e 0x5cc02f801b06ea) (w 0x684012802106ce 0x19401481b100a3 0x9402e823f062a 0xa601083670036))))) (q (q (q (q (w 0x3a202fc29f0035 0x952014c01b0052 0xaf403780910132 0xa418b81730502) (w 0x6c012805d06f6 0x6ec010836700ee 0x142014c02500da 0x5bc014805f062a)) (q (w 0xd9c00d802500ba 0x2dc1b840258042 0x864188845105ce 0xdfc01382c3054e) (w 0xdf4100802106ce 0x92013c01b052e 0xa6c00d4029815a 0x7241fd82fa80a3))) (q (q (w 0xa841bb836f06da 0x1b40dc80f5053e 0xa400383790036 0x90202ec077014e) (w 0x105418884090752 0xddc150836f05ca 0x60418b8269015e 0xdf402e80df030e)) (q (w 0x841b380a700ee 0x1c1bc80250036 0x176028837b0052 0xacc0e381eb04b1) (w 0xb9c19181f903ee 0x10540a483110626 0x12419e834d004e 0xde41af836b007a)))) (q (q (q (w 0xddc0228029000e 0xa841b7837d053e 0x6c14b831706fe 0xdc40f48214804f) (w 0xc8c05b81f70902 0x1054188831305ce 0xa44025833d069a 0xc5c13480b9004e)) (q (w 0x5ac0c3818106fe 0x1c1bc802502ee 0x50c022805106f6 0xa4010836705a2) (w 0xa5c1be829f06ee 0x1b402e82a106de 0xfec1cd40278036 0x1c1bc837306da))) (q (q (w 0xcf410080750052 0x6ec01c82910096 0xdf41b7802702e2 0xa5c150804506ee) (w 0xd9c02e8143053e 0xa400d806d0042 0x59c0198028804f 0x940108367004e)) (q (w 0x91c17a83728067 0xdf41b7807505ca 0xa5c15081bb06ee 0x3d4029832f053e) (w 0xdd401381670066 0x6c036802106ce 0xa40038379004a 0x841b3802501aa)))))) (q (q (q (q (q (w 0x9e0c58170804b 0xd2c004800b067d 0x252014c34b000a 0x5ba019c00b000a) (w 0x61c15d403d830e 0x12611c815a808b 0x2400580050721 0xd9c02383d48097)) (q (w 0xffc0254051868a 0x14e0c981ba8097 0x9202ec1a30049 0x4c40b1405f835e) (w 0xdc0e54065817a 0x97413a403783a2 0x1ce12680ec80db 0x7c00d81ad079d))) (q (q (w 0x7e00480328037 0xce004803b004d 0x24002800b0595 0x260c782c8800b) (w 0x2e03d807f0659 0x2e00581cf065d 0xf203bc07906b5 0xe3c01d8079803e)) (q (w 0x1fe0a9842680f7 0xcd2042c19708f5 0xf8c1ee83df05b2 0x98411e80848127) (w 0xd740024085832e 0x1ac12e8070800b 0x7c001801d0266 0x78c01d803d02e2)))) (q (q (q (w 0xd12001c187071e 0xa0c017401d8126 0xf941f083e306ae 0x841558021068a) (w 0x1c6050808480d7 0x23a009c0130249 0x20401740858142 0x2060488172805f)) (q (w 0x9440b7823b0355 0x38400f408f889e 0x1e60d58078803f 0x14a048c24705e9) (w 0x53c1704053829e 0x26e01082428127 0xec01e40a782a6 0xe3c0f98261003e))) (q (q (w 0x17c0808056803f 0x4c04480308157 0x3b400c80d10332 0x27c02b80a901e2) (w 0x17c0a981b9013a 0xbc00240138156 0x6600683970052 0xf5a014c0d1011d)) (q (w 0xf7c1ee83350122 0x7f41eb402f8042 0x84017803187aa 0x6e407a8075005f) (w 0x24601083e2811f 0x3f40838029011e 0x72047c3150372 0xf5a00ec0210106))))) (q (q (q (q (w 0x1aa04ec04b01c6 0x74044801901c6 0x53c0a28021013a 0x4c0478155036e) (w 0x20c048805f00ae 0x15c009808f036e 0xb200cc29f00be 0xa0c20a831105ce)) (q (w 0xf7c1ee80510402 0xd141ea83e507c2 0x7f4249401d87c6 0x141c3800d072e) (w 0x6140c081830096 0xa0c249400582ee 0xf841eb835703fa 0x8400283d507ca))) (q (q (w 0x344031400582ee 0x1d4002400d8306 0x21c010801c800b 0xc540068091000a) (w 0x4c02f8057053e 0x60c16e40058032 0x12009c4470302 0xc540144005800e)) (q (w 0xc5400680fd0202 0x6400681bc8033 0x1414f8057062a 0x53c04d400d80be) (w 0xdca00cc0fd0202 0xbc005833b00ee 0x3d4083829f0122 0x39c18a82508017)))) (q (q (q (w 0x66406f843101be 0x2e005845b037a 0x640dd81910135 0x6607e81010016) (w 0x6f40df8195014d 0x34005801908b6 0x2e002805f00ae 0x122006c0130055)) (q (w 0x1fc006810908b6 0x39c06f8072801b 0x43418f81bd088e 0x14005800d0146) (w 0x117419a400580be 0xa6c002400b87ae 0xfbc1d340058542 0x11c1d083a3060a))) (q (q (w 0xcc404580250682 0xe8c03a83a705ea 0xecc1d783ad048e 0xe4c0dc830501ea) (w 0x140c3805f00e2 0x54c00f40138542 0x61c00980930376 0xa009c29b000a)) (q (w 0x9c0a7804d00de 0x21403d803b00a6 0x61c027838f062a 0xe00280130536) (w 0x1c401481010085 0x140018315030e 0x4e22480038536 0x66010802f07c5))))))) (q (q (q (q (q (w 0x3d400ec1930531 0x7e01080190486 0xf5c02883ef07a5 0x841ea83df07ba) (w 0x9e001834700ea 0x102c142814d0551 0x91c0f282f105be 0xc405c80f90016)) (q (w 0xe241ee83d7066a 0xf8c1f083df07b2 0x4d4010801f0032 0x9c02a808b0362) (w 0x1403880750006 0xc04d400b8536 0x14c009843506a2 0xe15080050016))) (q (q (w 0x9740368037049d 0x56c00683150896 0x8cc11c801d0536 0xc00980eb0212) (w 0x5b2001c29f000a 0x63c0194005831a 0x32c019400b82e6 0x47404a400b8016)) (q (w 0xcaa006c17302e2 0x4740ba4013862a 0x2a4076401981a2 0x1f4006401d820a) (w 0x7e0978146801b 0x942013c29f02b1 0xbfc13782570132 0xcdc0ef81d70886)))) (q (q (q (w 0x40c1f883e7004e 0x10c00e802301ea 0x841e880d10832 0xa840cf81a10152) (w 0x62c004401d833e 0x18400282c88013 0x1601083d10082 0x841e8800902dd)) (q (w 0x1a405f83ea8013 0x5d41fa817700b6 0xa5c1ac83f702de 0xa84002800907d2) (w 0x4a002c02107a2 0x841e880cf053e 0x34a004c19f0342 0xd4006819b01ce))) (q (q (w 0xec00080090016 0x68406783f3000a 0xf4400e83ed033e 0x60cf829b0042) (w 0x161c680390031 0x2cc004c31502b9 0x67c0d0802107a2 0x1062005c20d0002)) (q (w 0x841e8800d8022 0xa6c00580050342 0x67c0d0802107a2 0xa6c00540058002) (w 0x16002819f0286 0xa7c002811f0011 0x68401083d1041a 0x3b2002c001033e))))) (q (q (q (q (w 0x46401d82cd05a6 0xf4400e83ed0286 0x68414f83150042 0x19c00c4009833e) (w 0x24058838d0017 0xf4400283eb0002 0xa6c0cf81a10042 0x2c40064009833e)) (q (w 0xfac004800b071a 0x841e88001000a 0x192000c19f0342 0x841e8829701a2) (w 0x406b819f0342 0x1609884208003 0xa000c05d0001 0x6b40124003852e))) (q (q (w 0x7c03780808013 0x2e0c3803d06c2 0x2008c0a104a5 0x1e2003c339000e) (w 0xb02009c187071e 0x52a00cc0010006 0x2c052401d8302 0xc068830d0842)) (q (w 0x3600a800c8017 0x7200ac1870105 0x40407e801301a2 0x61c0054015802a) (w 0x5c11a82068017 0x61c068816f026e 0x2423e8332802f 0x1e13e81fb000e)))) (q (q (w 0xcbc1bc847d06e5 0x23402c81fb000e 0x3405a8419001e 0x2c18a8017012e) (w 0x1bc0b7803f025a 0x116412b813701a2 0x540c38003008a 0x6dc03a810701ea)) (q (w 0x4240808013014a 0x1e0808013073e 0x1c0dc80d10009 0x1600a81870006) (w 0x5400280c70021 0xc21d40058006 0x6400d8001000a 0x10006)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1779136 : (runProg 5 (evenMask 217) (s1779136,get4 s1779136 0) p1779136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  intro h31 h55 h59 h79 h95 h97 h103 h112 h117 h123 h125
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1779136 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z2233,(R Z4139 u112 112),(R u65 Z24 65)⟩,⟨Z790,Z2965,Z790,Z790⟩,⟨Z1213,Z3827,Z1213,Z1213⟩,⟨Z1527,Z3981,Z1527,Z1527⟩⟩,⟨⟨Z287,Z2343,Z287,Z287⟩,⟨(R u82 Z910 82),(R u127 (R u123 Z3063 123) 127),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1280,Z3873,Z1280,Z1280⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z4022 u103 103),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z2619 u55 55) u59 59),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 Z1007 82),Z3328,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u123 Z1387 123),Z3922,(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z4040,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z652,(R u117 Z2788 117),Z652,Z652⟩,⟨(R u82 Z1109 82),Z3641,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1438,(R Z3962 u79 79),Z1438,Z1438⟩,⟨Z2025,Z4062,Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2241,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z817,Z2978,Z817,Z817⟩,⟨Z1217,Z3832,Z1217,Z1217⟩,⟨Z1532,Z3985,Z1532,Z1532⟩⟩,⟨⟨Z310,(R (R Z2459 u47 47) u64 64),Z310,Z310⟩,⟨Z948,(R (R Z3096 u59 59) u64 64),Z948,Z948⟩,⟨(R u82 Z1316 82),Z3878,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z4026,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩⟩,⟨⟨Z541,Z2664,Z541,Z541⟩,⟨(R u117 Z1053 117),Z3460,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1410,(R Z3931 u112 112),Z1410,Z1410⟩,⟨Z1763,Z4046,Z1763,Z1763⟩⟩,⟨⟨Z664,Z2872,Z664,Z664⟩,⟨Z1126,Z3733,Z1126,Z1126⟩,⟨Z1479,(R Z3966 u79 79),Z1479,Z1479⟩,⟨Z2064,Z4068,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z2300 u47 47) u61 61),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u127 (R u123 Z3045 123) 127),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1226,Z3858,Z1226,Z1226⟩,⟨Z1538,(R Z4000 u112 112),Z1538,Z1538⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z2538 u97 97),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z960,(R (R Z3198 u61 61) u64 64),Z960,Z960⟩,⟨(R u82 Z1325 82),Z3900,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1606,Z4031,Z1606,Z1606⟩⟩,⟨⟨(R Z559 u79 79),(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u117 Z1064 117),Z3496,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1423,Z3942,Z1423,Z1423⟩,⟨(R u98 Z1932 98),Z4050,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨Z720,(R (R Z2884 u55 55) u64 64),Z720,Z720⟩,⟨(R (R Z1180 u95 95) u119 119),Z3760,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3971 u79 79),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2102,Z4075,Z2102,Z2102⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z2329,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u127 (R u123 Z3055 123) 127),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1262,Z3862,Z1262,Z1262⟩,⟨Z1551,Z4017,Z1551,Z1551⟩⟩,⟨⟨(R u65 Z443 65),(R u98 (R u82 Z2583 82) 98),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z970,(R (R Z3224 u125 125) u128 128),Z970,Z970⟩,⟨Z1344,(R Z3906 u103 103),Z1344,Z1344⟩,⟨(R (R Z1654 u95 95) u128 128),Z4035,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z615,Z2767,Z615,Z615⟩,⟨(R u18 Z1087 18),Z3602,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1428,Z3946,Z1428,Z1428⟩,⟨Z2011,Z4057,Z2011,Z2011⟩⟩,⟨⟨Z779,(R (R Z2933 u59 59) u61 61),Z779,Z779⟩,⟨Z1198,Z3774,Z1198,Z1198⟩,⟨Z1510,(R Z3977 u79 79),Z1510,Z1510⟩,⟨(R (R Z2195 u47 47) u59 59),(R Z4115 u112 112),(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2235,Z4148,(R u65 Z25 65)⟩,⟨Z792,Z2966,Z792,Z792⟩,⟨Z1214,Z3828,Z1214,Z1214⟩,⟨Z1528,Z3982,Z1528,Z1528⟩⟩,⟨⟨Z300,Z2345,Z300,Z300⟩,⟨(R u82 Z912 82),Z3085,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1285,Z3874,Z1285,Z1285⟩,⟨(R u63 (R u31 Z1563 31) 63),Z4023,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩⟩,⟨⟨Z497,(R u123 Z2635 123),Z497,Z497⟩,⟨(R u82 Z1009 82),Z3333,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R Z1388 u95 95),Z3923,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R Z4041 u112 112),(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z653,Z2794,Z653,Z653⟩,⟨(R u82 Z1113 82),Z3680,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1446,(R Z3963 u79 79),Z1446,Z1446⟩,⟨Z2028,Z4063,Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2242,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z820,Z3004,Z820,Z820⟩,⟨Z1222,Z3833,Z1222,Z1222⟩,⟨Z1533,Z3986,Z1533,Z1533⟩⟩,⟨⟨Z320,(R (R Z2460 u47 47) u64 64),Z320,Z320⟩,⟨Z949,(R Z3123 u128 128),Z949,Z949⟩,⟨(R u82 Z1319 82),Z3881,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z4027,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩⟩,⟨⟨Z546,Z2665,Z546,Z546⟩,⟨Z1057,Z3488,Z1057,Z1057⟩,⟨Z1414,Z3933,Z1414,Z1414⟩,⟨(R u98 Z1837 98),Z4047,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R Z666 u79 79),(R (R Z2880 u55 55) u64 64),(R Z666 u79 79),(R Z666 u79 79)⟩,⟨Z1129,Z3756,Z1129,Z1129⟩,⟨Z1481,(R Z3967 u79 79),Z1481,Z1481⟩,⟨Z2067,Z4069,Z2067,Z2067⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2311,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u127 (R u123 Z3049 123) 127),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1228,Z3859,Z1228,Z1228⟩,⟨Z1539,Z4012,Z1539,Z1539⟩⟩,⟨⟨Z353,(R u34 (R u18 Z2551 18) 34),Z353,Z353⟩,⟨Z961,(R (R Z3199 u61 61) u64 64),Z961,Z961⟩,⟨(R u82 Z1332 82),Z3901,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1644,Z4032,Z1644,Z1644⟩⟩,⟨⟨(R Z564 u79 79),(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u117 Z1065 117),Z3546,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1425,Z3943,Z1425,Z1425⟩,⟨(R u98 Z1937 98),(R Z4053 u103 103),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R Z746 u47 47),(R (R Z2907 u119 119) u128 128),(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R (R Z1181 u95 95) u119 119),Z3761,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3972 u79 79) u112 112),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u98 Z2160 98),Z4076,(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z2332,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u127 (R u123 Z3057 123) 127),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1268,Z3863,Z1268,Z1268⟩,⟨Z1552,Z4018,Z1552,Z1552⟩⟩,⟨⟨(R u65 Z446 65),(R u98 (R u82 Z2586 82) 98),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u18 Z981 18),(R (R Z3225 u125 125) u128 128),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u123 Z1371 123),(R Z3909 u112 112),(R u123 Z1371 123),(R u123 Z1371 123)⟩,⟨(R (R Z1655 u95 95) u128 128),Z4036,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z618,Z2768,Z618,Z618⟩,⟨(R u18 Z1093 18),Z3603,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z1432,(R Z3952 u112 112),Z1432,Z1432⟩,⟨Z2019,Z4058,Z2019,Z2019⟩⟩,⟨⟨Z781,(R (R Z2934 u59 59) u61 61),Z781,Z781⟩,⟨Z1203,Z3784,Z1203,Z1203⟩,⟨Z1519,(R Z3978 u79 79),Z1519,Z1519⟩,⟨Z2223,Z4117,Z2223,Z2223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2236,Z4150,(R u65 Z26 65)⟩,⟨Z795,Z2969,Z795,Z795⟩,⟨Z1215,Z3829,Z1215,Z1215⟩,⟨Z1529,Z3983,Z1529,Z1529⟩⟩,⟨⟨Z308,(R (R Z2456 u47 47) u64 64),Z308,Z308⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z3092 u59 59) u64 64),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1286,Z3875,Z1286,Z1286⟩,⟨(R u63 (R u31 Z1566 31) 63),Z4024,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩,⟨⟨Z512,Z2647,Z512,Z512⟩,⟨(R u82 Z1011 82),Z3335,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1394,Z3924,Z1394,Z1394⟩,⟨Z1752,Z4042,Z1752,Z1752⟩⟩,⟨⟨Z654,Z2805,Z654,Z654⟩,⟨(R u82 Z1115 82),Z3683,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1447,(R Z3964 u79 79),Z1447,Z1447⟩,⟨Z2031,Z4064,Z2031,Z2031⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2276,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R (R Z825 u79 79) u112 112),Z3013,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨Z1223,Z3837,Z1223,Z1223⟩,⟨Z1534,Z3988,Z1534,Z1534⟩⟩,⟨⟨Z329,Z2488,Z329,Z329⟩,⟨Z950,Z3177,Z950,Z950⟩,⟨(R u82 Z1322 82),Z3896,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z4028,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩⟩,⟨⟨Z548,Z2697,Z548,Z548⟩,⟨(R u117 Z1058 117),Z3489,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1415,Z3938,Z1415,Z1415⟩,⟨Z1852,Z4048,Z1852,Z1852⟩⟩,⟨⟨Z671,(R (R Z2881 u55 55) u64 64),Z671,Z671⟩,⟨(R (R Z1177 u95 95) u119 119),Z3758,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R Z1494 u95 95),(R (R Z3969 u79 79) u103 103),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2074,Z4072,Z2074,Z2074⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z2325 u111 111) u125 125),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u127 (R u123 Z3050 123) 127),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1235,Z3860,Z1235,Z1235⟩,⟨Z1540,Z4014,Z1540,Z1540⟩⟩,⟨⟨Z377,(R u34 (R u18 Z2560 18) 34),Z377,Z377⟩,⟨Z962,(R (R Z3200 u61 61) u64 64),Z962,Z962⟩,⟨Z1341,Z3902,Z1341,Z1341⟩,⟨Z1646,Z4033,Z1646,Z1646⟩⟩,⟨⟨Z565,(R (R (R u117 Z2752 117) u119 119) u125 125),Z565,Z565⟩,⟨(R u117 Z1069 117),Z3553,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1426,Z3944,Z1426,Z1426⟩,⟨(R (R Z1982 u47 47) u55 55),Z4054,(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩,⟨⟨Z777,(R (R Z2909 u119 119) u128 128),Z777,Z777⟩,⟨Z1182,Z3762,Z1182,Z1182⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z3974 u79 79),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R Z2191 u47 47) u59 59),Z4077,(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z2333,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z906 82),(R u127 (R u123 Z3061 123) 127),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1273,Z3866,Z1273,Z1273⟩,⟨(R u63 (R u31 Z1557 31) 63),Z4019,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 (R u82 Z2587 82) 98),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u82 Z998 82),(R (R Z3226 u125 125) u128 128),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1375,(R Z3919 u79 79),Z1375,Z1375⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z4038 u103 103),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨Z622,(R u117 Z2781 117),Z622,Z622⟩,⟨(R u82 Z1103 82),Z3620,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1433,Z3954,Z1433,Z1433⟩,⟨Z2020,Z4059,Z2020,Z2020⟩⟩,⟨⟨Z784,(R (R Z2935 u59 59) u61 61),Z784,Z784⟩,⟨Z1210,Z3823,Z1210,Z1210⟩,⟨Z1520,(R Z3979 u79 79),Z1520,Z1520⟩,⟨Z2229,Z4122,Z2229,Z2229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2240,Z4152,(R u65 Z28 65)⟩,⟨Z815,Z2977,Z815,Z815⟩,⟨Z1216,Z3831,Z1216,Z1216⟩,⟨Z1530,Z3984,Z1530,Z1530⟩⟩,⟨⟨Z309,(R (R Z2458 u47 47) u64 64),Z309,Z309⟩,⟨Z917,(R (R Z3094 u59 59) u64 64),Z917,Z917⟩,⟨Z1288,Z3876,Z1288,Z1288⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z4025 u112 112),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩⟩,⟨⟨Z519,Z2652,Z519,Z519⟩,⟨Z1051,Z3399,Z1051,Z1051⟩,⟨Z1404,Z3929,Z1404,Z1404⟩,⟨Z1754,Z4043,Z1754,Z1754⟩⟩,⟨⟨Z663,Z2859,Z663,Z663⟩,⟨(R u82 Z1120 82),Z3716,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1478,(R Z3965 u79 79),Z1478,Z1478⟩,⟨(R (R Z2059 u103 103) u112 112),(R Z4067 u103 103),(R (R Z2059 u103 103) u112 112),(R (R Z2059 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z2299 u47 47) u61 61),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 (R u1 Z838 1) 18),Z3015,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1225,Z3839,Z1225,Z1225⟩,⟨Z1535,Z3996,Z1535,Z1535⟩⟩,⟨⟨Z332,(R Z2511 u53 53),Z332,Z332⟩,⟨Z952,Z3195,Z952,Z952⟩,⟨(R u82 Z1323 82),(R Z3897 u79 79),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u63 (R u31 Z1573 31) 63),Z4030,(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩⟩,⟨⟨Z554,(R (R (R u117 Z2747 117) u119 119) u125 125),Z554,Z554⟩,⟨Z1063,Z3493,Z1063,Z1063⟩,⟨Z1421,(R Z3940 u79 79),Z1421,Z1421⟩,⟨(R (R Z1900 u97 97) u103 103),Z4049,(R (R Z1900 u97 97) u103 103),(R (R Z1900 u97 97) u103 103)⟩⟩,⟨⟨Z701,(R (R Z2883 u55 55) u64 64),Z701,Z701⟩,⟨(R (R Z1179 u95 95) u119 119),Z3759,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3970 u79 79),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2076,Z4073,Z2076,Z2076⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z2328 u111 111) u125 125),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u127 (R u123 Z3051 123) 127),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1256,Z3861,Z1256,Z1256⟩,⟨Z1541,Z4016,Z1541,Z1541⟩⟩,⟨⟨Z388,(R u98 (R u82 Z2577 82) 98),Z388,Z388⟩,⟨Z966,(R (R Z3201 u61 61) u64 64),Z966,Z966⟩,⟨(R u31 Z1342 31),Z3903,(R u31 Z1342 31),(R u31 Z1342 31)⟩,⟨Z1649,Z4034,Z1649,Z1649⟩⟩,⟨⟨Z610,Z2753,Z610,Z610⟩,⟨Z1076,Z3582,Z1076,Z1076⟩,⟨Z1427,Z3945,Z1427,Z1427⟩,⟨(R (R Z1983 u47 47) u55 55),(R Z4056 u112 112),(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩,⟨⟨Z778,(R (R Z2910 u119 119) u128 128),Z778,Z778⟩,⟨Z1192,Z3763,Z1192,Z1192⟩,⟨Z1500,(R Z3975 u79 79),Z1500,Z1500⟩,⟨(R (R Z2193 u47 47) u59 59),Z4078,(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z2339,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z907 82),(R u127 (R u123 Z3062 123) 127),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1274,Z3868,Z1274,Z1274⟩,⟨(R u63 (R u31 Z1560 31) 63),Z4020,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩⟩,⟨⟨(R u65 Z449 65),Z2594,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u82 Z1000 82),(R (R Z3227 u125 125) u128 128),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u123 Z1376 123),Z3921,(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨(R (R Z1657 u95 95) u128 128),Z4039,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨Z650,(R u117 Z2783 117),Z650,Z650⟩,⟨(R u82 Z1107 82),Z3639,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1437,(R Z3961 u79 79),Z1437,Z1437⟩,⟨Z2021,Z4061,Z2021,Z2021⟩⟩,⟨⟨Z786,(R u123 Z2953 123),Z786,Z786⟩,⟨Z1212,Z3826,Z1212,Z1212⟩,⟨Z1521,(R Z3980 u79 79),Z1521,Z1521⟩,⟨Z2230,(R Z4134 u112 112),Z2230,Z2230⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1779136 ok1779136)
