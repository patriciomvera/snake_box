import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2568446 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 126454038577176) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218610196615) (lf 1745101) (lf 925799)) (node (node (lf 43432789811215) (lf 16643981347) (lf 43432789811215) (lf 43432789811215)) (lf 1433647) (lf 5302214727) (lf 16711884985)) (node (node (lf 30238650327047) (lf 16241279043) (lf 30238650327047) (lf 30238650327047)) (lf 1482805) (lf 119311441649815) (lf 3162419)) (node (lf 121508719730829) (lf 1414163272303001642) (lf 53332555800609) (lf 3211625))) (node (node (node (lf 4764917767) (lf 10469769244) (lf 4764917767) (lf 4764917767)) (lf 3825606697) (lf 5436416071) (lf 16175177937)) (node (node (lf 97316511015049) (lf 133052584837166) (lf 97316511015049) (lf 97316511015049)) (lf 1450033) (lf 131955422757064) (lf 1139544861982818492)) (node (node (lf 84122774184073) (lf 15369683030) (lf 84122774184073) (lf 84122774184073)) (lf 16443154581) (lf 66526426865689) (lf 3375425)) (node (lf 35736342749213) (lf 35738222026797) (lf 1876195) (lf 3309941))) (node (node (node (lf 110512261243017) (lf 14630469662) (lf 110512261243017) (lf 110512261243017)) (lf 10994466657705893576714) (lf 8560262142083443769480) (lf 133605831098546)) (node (node (lf 1812127763) (lf 138550679928886) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 120410953375891) (lf 3547567)) (node (node (lf 1269787) (lf 15435874400) (lf 1269787) (lf 1269787)) (lf 100617260679318) (lf 1558296054712647706) (lf 3162443)) (node (lf 53330676293649) (lf 139100906021021) (lf 127558852821158) (lf 3539325))) (node (node (node (lf 11476885643) (lf 1335363) (lf 11476885643) (lf 11476885643)) (lf 7315234859) (lf 7315628109) (lf 134706483601589)) (node (node (lf 7748434236364146507923) (lf 117660629778496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 92487031319405306755432466) (lf 14832804051) (lf 3440927)) (node (node (lf 120409073868939) (lf 133056342933606) (lf 120409073868939) (lf 120409073868939)) (lf 136901614297269) (lf 53332555816989) (lf 3440987)) (node (lf 434221) (lf 12953559225) (lf 15235375275) (lf 131951059927056)))) (node (node (node (node (lf 1204363) (lf 138548666662936) (lf 1204363) (lf 1204363)) (lf 127004935774343) (lf 47834058006599) (lf 843823)) (node (node (lf 25840603750407) (lf 100067235512366) (lf 25840603750407) (lf 25840603750407)) (lf 3154468903) (lf 1712209) (lf 68727329235005)) (node (node (lf 118207768879251) (lf 14630469710) (lf 118207768879251) (lf 118207768879251)) (lf 3825639445) (lf 118761685827734) (lf 3359031)) (node (lf 8117414157133615939724) (lf 1414162721943142426) (lf 1585320401323098144) (lf 3244397))) (node (node (node (lf 13355786375) (lf 131951865233436) (lf 13355786375) (lf 13355786375)) (lf 11879653543) (lf 5436416009) (lf 16174948529)) (node (node (lf 114910844559497) (lf 105565330604086) (lf 114910844559497) (lf 114910844559497)) (lf 62126769446959) (lf 63228026216531) (lf 2040049)) (node (node (lf 119307280507017) (lf 136353804124246) (lf 119307280507017) (lf 119307280507017)) (lf 1396146674501828630) (lf 66526426767385) (lf 3506497)) (node (lf 53328528793625) (lf 68723570860061) (lf 1892455) (lf 3408249))) (node (node (node (lf 1812062219) (lf 16107044894) (lf 1812062219) (lf 1812062219)) (lf 102815948431499) (lf 12175202411205714526218) (lf 66528306159669)) (node (node (lf 5570256915) (lf 117660227125306) (lf 5570256915) (lf 5570256915)) (lf 106114751766673) (lf 1089988771796639890) (lf 3457297)) (node (node (lf 32437673615379) (lf 16912449632) (lf 32437673615379) (lf 32437673615379)) (lf 35737953558569) (lf 121510733439131) (lf 3244369)) (node (lf 106113677861009) (lf 139100905971869) (lf 66528037642343) (lf 9663922192))) (node (node (node (lf 9887797121271134789642) (lf 14362632278) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7315365933) (lf 14832738507) (lf 9298262528114529304756)) (node (node (lf 99516339658901) (lf 15369502784) (lf 99516339658901) (lf 99516339658901)) (lf 102816485367955) (lf 16443449557) (lf 3178789)) (node (node (lf 981886983818403978) (lf 136355548954736) (lf 981886983818403978) (lf 981886983818403978)) (lf 101717107875993) (lf 68725987057693) (lf 3318163)) (node (lf 1482915) (lf 12953460897) (lf 15839346858) (lf 85772107743256)))) (node (node (node (node (lf 1105927) (lf 95667980976156) (lf 1105927) (lf 1105927)) (lf 127005875298439) (lf 98531217785703672605851654) (lf 7584194665)) (node (node (lf 96216999387275) (lf 11677581358) (lf 96216999387275) (lf 96216999387275)) (lf 97318524477583) (lf 53331750412305) (lf 1711436585126035516)) (node (node (lf 118209782145171) (lf 15435874382) (lf 118209782145171) (lf 118209782145171)) (lf 12685058227) (lf 66526426882133) (lf 3522871)) (node (lf 17044242358287) (lf 846779546229620890) (lf 13060754226330580041762) (lf 3285391))) (node (node (node (lf 11208417415) (lf 1335326) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 14027399367) (lf 1666395641519816786)) (node (node (lf 7674638247921714299016) (lf 119858981978166) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446953) (lf 102158438002440724053245970) (lf 3162371)) (node (node (lf 119309428007061) (lf 15369715802) (lf 119309428007061) (lf 119309428007061)) (lf 101717107957911) (lf 119311441666201) (lf 3195205)) (node (lf 35736342732825) (lf 68723839311901) (lf 57731273252903) (lf 3539321))) (node (node (node (lf 5033517067) (lf 11677319203) (lf 5033517067) (lf 5033517067)) (lf 12550791339) (lf 14698504331) (lf 112434528969722038816768052)) (node (node (lf 12013707411) (lf 15369453626) (lf 12013707411) (lf 12013707411)) (lf 132504104607889) (lf 6241820755) (lf 3490073)) (node (node (lf 50031738740763) (lf 16108003440) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136281) (lf 120960977617050) (lf 3342675)) (node (lf 352291) (lf 9298023808193998979228) (lf 132506789404841) (lf 102264245534736))) (node (node (node (lf 95118293082253) (lf 1335392) (lf 95118293082253) (lf 95118293082253)) (lf 15906218155) (lf 15906513101) (lf 1693419988130267224)) (node (node (lf 1237015) (lf 136352327729216) (lf 1237015) (lf 1237015)) (lf 133603213631667) (lf 16443416725) (lf 3326245)) (node (node (lf 85837127663781805736280076) (lf 138555109113976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115288604825) (lf 139103053766861) (lf 3490145)) (node (lf 1482925) (lf 680003) (lf 13429734148748914294828) (lf 100065759117336)))) (node (node (node (node (lf 1543626759) (lf 10469531676) (lf 1543626759) (lf 1543626759)) (lf 1384489) (lf 127008023044231) (lf 7584161841)) (node (node (lf 1187857) (lf 11677769774) (lf 1187857) (lf 1187857)) (lf 792729753094504590) (lf 62128917192721) (lf 16980484285)) (node (node (lf 963870385950048390) (lf 16912449614) (lf 963870385950048390) (lf 963870385950048390)) (lf 12416622741) (lf 66526426882121) (lf 3473723)) (node (lf 1288046537603203086) (lf 846779546229620890) (lf 827491) (lf 3391859))) (node (node (node (lf 84122371432583) (lf 12885426206) (lf 84122371432583) (lf 84122371432583)) (lf 15637881001) (lf 14564335817) (lf 133605898215603)) (node (node (lf 1204243) (lf 126456051843126) (lf 1204243) (lf 1204243)) (lf 97318524526737) (lf 118211795902611) (lf 3326211)) (node (node (lf 7969822190145161576596) (lf 136354072559706) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101167352135846) (lf 1117012018962530504) (lf 3342661)) (node (lf 53330676293661) (lf 103916399665309) (lf 128108608643239) (lf 3391869))) (node (node (node (lf 13624254603) (lf 12482723875) (lf 13624254603) (lf 13624254603)) (lf 1417261) (lf 6241755211) (lf 136905641320661)) (node (node (lf 14161207443) (lf 136351925076026) (lf 14161207443) (lf 14161207443)) (lf 63225878470707) (lf 5973385237) (lf 3391773)) (node (node (lf 102814874558603) (lf 16644874360) (lf 102814874558603) (lf 102814874558603)) (lf 66524816023593) (lf 1810525) (lf 3490135)) (node (lf 1400995) (lf 1441187618913452080) (lf 9150666052578913616040) (lf 119856431841296))) (node (node (node (lf 1171471) (lf 16107044899) (lf 1171471) (lf 1171471)) (lf 12684992653) (lf 8707854109071898132620) (lf 16712114409)) (node (node (lf 47830836387863) (lf 14630469699) (lf 47830836387863) (lf 47830836387863)) (lf 8929061901273753084066) (lf 1540279456911474710) (lf 3309867)) (node (lf 103914386186381) (lf 9150449853405433495704) (lf 139103053652125) (lf 3228003)) (node (lf 1368103) (lf 11953940565911115726914) (lf 16980484301) (lf 10201186328))))) (node (node (node (node (node (lf 1138823) (lf 131951596797976) (lf 1138823) (lf 1138823)) (lf 127005338443943) (lf 1876173) (lf 925775)) (node (node (lf 43433863553039) (lf 16644333688) (lf 43433863553039) (lf 43433863553039)) (lf 3288719403) (lf 5302214671) (lf 136904835801273)) (node (node (lf 47830836371463) (lf 16643981379) (lf 47830836371463) (lf 47830836371463)) (lf 3825639475) (lf 118211661586583) (lf 3277107)) (node (lf 6936696433977169445004) (lf 1414163272303001626) (lf 53332555735073) (lf 3228009))) (node (node (node (lf 4765048839) (lf 10469810204) (lf 4765048839) (lf 4765048839)) (lf 7046832169) (lf 7047028807) (lf 16175177905)) (node (node (lf 114908697059465) (lf 136351119769646) (lf 114908697059465) (lf 114908697059465)) (lf 35737416622125) (lf 114912656949392) (lf 2072825)) (node (node (lf 101715094462613) (lf 126458199326806) (lf 101715094462613) (lf 101715094462613)) (lf 9002857885867424759956) (lf 66526963769417) (lf 3408193)) (node (lf 53328528793629) (lf 35738222026781) (lf 1908965) (lf 3342709))) (node (node (node (lf 900812294115631238) (lf 786462) (lf 900812294115631238) (lf 900812294115631238)) (lf 102816082665643) (lf 1663051) (lf 2007157)) (node (node (lf 3422740499) (lf 105565599039546) (lf 3422740499) (lf 3422740499)) (lf 106114751783057) (lf 133605092909203) (lf 3383707)) (node (node (lf 32437673631771) (lf 16107044960) (lf 32437673631771) (lf 32437673631771)) (lf 1515577) (lf 1558296054712582170) (lf 3342667)) (node (lf 88521223381137) (lf 106115557138589) (lf 127558852591782) (lf 3383707))) (node (node (node (lf 13624369291) (lf 639011) (lf 13624369291) (lf 13624369291)) (lf 3288702989) (lf 6241755149) (lf 136905641074869)) (node (node (lf 10182981059645553156114) (lf 119859653066816) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 102816619602099) (lf 16443416787) (lf 3473695)) (node (node (lf 837755303000948874) (lf 136354877866086) (lf 837755303000948874) (lf 837755303000948874)) (lf 106115288719529) (lf 68725718605853) (lf 3490139)) (node (lf 10773348927599370633250) (lf 12953559217) (lf 15839543498) (lf 133050571571216)))) (node (node (node (node (lf 1335435) (lf 10469228572) (lf 1335435) (lf 1335435)) (lf 100617059360903) (lf 43435608825863) (lf 647215)) (node (node (lf 43432789794823) (lf 102266258800686) (lf 43432789794823) (lf 43432789794823)) (lf 3154468879) (lf 53331750412365) (lf 1711436585663037532)) (node (node (lf 100615582834823) (lf 786510) (lf 100615582834823) (lf 100615582834823)) (lf 7852204085) (lf 118211594469526) (lf 3408183)) (node (lf 8117414155484147122316) (lf 103916399648923) (lf 1585320401323032608) (lf 3309933))) (node (node (node (lf 10134610055) (lf 133051376877596) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 7047159881) (lf 1085497268139327664)) (node (node (lf 114910844690577) (lf 12214362166) (lf 114910844690577) (lf 114910844690577)) (lf 35737416605713) (lf 63227757748243) (lf 2040001)) (node (node (lf 119309428007063) (lf 138552827412566) (lf 119309428007063) (lf 119309428007063)) (lf 1396146674501730326) (lf 136903762043093) (lf 3522881)) (node (lf 35736342749201) (lf 68723839311925) (lf 7047274595) (lf 3424633))) (node (node (node (lf 5033287691) (lf 16241279006) (lf 5033287691) (lf 5033287691)) (lf 12550774955) (lf 14698520779) (lf 68727329415221)) (node (node (lf 5570453523) (lf 119859250413626) (lf 5570453523) (lf 5570453523)) (lf 132503030833297) (lf 1089990970819895442) (lf 3178773)) (node (node (lf 50029859659795) (lf 15435874405) (lf 50029859659795) (lf 50029859659795)) (lf 35737953558553) (lf 120410684874907) (lf 3162451)) (node (lf 105563922071704) (lf 139100905906333) (lf 108807456308923179341512744) (lf 9663963152))) (node (node (node (lf 86321394720907) (lf 14630469667) (lf 86321394720907) (lf 86321394720907)) (lf 7315234829) (lf 15906480331) (lf 9298276040562678857908)) (node (node (lf 117108525703317) (lf 126456722931776) (lf 117108525703317) (lf 117108525703317)) (lf 133603213615283) (lf 14564368533) (lf 3195173)) (node (node (lf 981886983751221386) (lf 138554572243056) (lf 981886983751221386) (lf 981886983751221386)) (lf 136901614297257) (lf 105180088500219139439820828) (lf 3375457)) (node (lf 1417385) (lf 869298094524989600) (lf 15168258218) (lf 10200793112)))) (node (node (node (node (lf 1006706695) (lf 100066027552796) (lf 1006706695) (lf 1006706695)) (lf 6715398561535624495238) (lf 127008023060679) (lf 7584194641)) (node (node (lf 96216999387271) (lf 117659421818926) (lf 96216999387271) (lf 96216999387271)) (lf 96218744414351) (lf 62127843434513) (lf 16980549853)) (node (node (lf 118209782145159) (lf 16107044942) (lf 118209782145159) (lf 118209782145159)) (lf 12148170901) (lf 53332287348809) (lf 3359035)) (node (lf 1288047087694594070) (lf 103366643826858) (lf 13060808269526108487714) (lf 3309935))) (node (node (node (lf 13355901063) (lf 11677319198) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 14564270279) (lf 1666395641519816754)) (node (node (lf 7674638256168252850316) (lf 12214599734) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446929) (lf 102158438020455122562727954) (lf 3187075)) (node (node (lf 119309428007049) (lf 126458467762266) (lf 119309428007049) (lf 119309428007049)) (lf 101717107859607) (lf 136903762043033) (lf 3227973)) (node (lf 53328528777241) (lf 106115557187765) (lf 6913024071) (lf 3187075))) (node (node (node (lf 9597722763) (lf 11678277678) (lf 9597722763) (lf 9597722763)) (lf 11745452171) (lf 119860459298954) (lf 112434676543674628493180980)) (node (node (lf 14161191059) (lf 126456320278586) (lf 14161191059) (lf 14161191059)) (lf 8855301943827363070096) (lf 7852433491) (lf 3522841)) (node (node (lf 85232590957988797898440714) (lf 16241279077) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 35737953542169) (lf 120960977551514) (lf 3359063)) (node (lf 417827) (lf 1581121) (lf 136904835915977) (lf 105562780467216))) (node (node (node (lf 112710479126669) (lf 1876131) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 14027432077) (lf 1693419988130267192)) (node (node (lf 17044108140563) (lf 138551351017536) (lf 17044108140563) (lf 17044108140563)) (lf 133602945163411) (lf 9003002018649834406036) (lf 3162407)) (node (lf 103914654638235) (lf 136902151184537) (lf 121510733389981) (lf 3514795)) (node (lf 1876141) (lf 811075) (lf 16980517101) (lf 102264782405656)))) (node (node (node (node (lf 2617368583) (lf 10469621788) (lf 2617368583) (lf 2617368583)) (lf 3288670247) (lf 117661167575174) (lf 7583965233)) (node (node (lf 82209907429036952849072140) (lf 15369355310) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 96768768688270) (lf 101553901283135817486237712) (lf 16980353213)) (node (node (lf 1253401) (lf 119861129461846) (lf 1253401) (lf 1253401)) (lf 16443187381) (lf 66526426882073) (lf 3506491)) (node (lf 1318945) (lf 102816283967642) (lf 860261) (lf 3424627))) (node (node (node (lf 92918464454791) (lf 548894) (lf 92918464454791) (lf 92918464454791)) (lf 15637749897) (lf 15638143177) (lf 134156727894226)) (node (node (lf 1543675923) (lf 131953610063926) (lf 1543675923) (lf 1543675923)) (lf 132503030849709) (lf 133605361361107) (lf 3350935)) (node (node (lf 7969822186296669536392) (lf 138553095848026) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101167352135830) (lf 1117012018828214424) (lf 3162439)) (node (lf 35736342700049) (lf 139100906021045) (lf 128108608413863) (lf 3416479))) (node (node (node (lf 10403045515) (lf 12483584058) (lf 10403045515) (lf 10403045515)) (lf 3288703019) (lf 6241787981) (lf 136905641320629)) (node (node (lf 12013756563) (lf 138550948364346) (lf 12013756563) (lf 12013756563)) (lf 63225610002451) (lf 6241820693) (lf 3490077)) (node (node (lf 120407060603019) (lf 16912449637) (lf 120407060603019) (lf 120407060603019)) (lf 66524816023577) (lf 53332555817045) (lf 3539287)) (node (lf 1466531) (lf 1441187618913452064) (lf 15906660555) (lf 9664462864))) (node (node (node (lf 17043571204107) (lf 16107462768) (lf 17043571204107) (lf 17043571204107)) (lf 15906349229) (lf 5436465227) (lf 16712114393)) (node (node (lf 47832447000599) (lf 786499) (lf 47832447000599) (lf 47832447000599)) (lf 8929043885775664726162) (lf 1540279456911376406) (lf 3326251)) (node (lf 121508719763613) (lf 9150449853405299277976) (lf 1135028616763703500) (lf 3309923)) (node (lf 30239724216359) (lf 1679561) (lf 16980484269) (lf 117657945423896))))) (node (node (node (node (node (lf 1204359) (lf 133051108442136) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 125358554317000) (lf 925743)) (node (node (lf 25840603750411) (lf 16912449571) (lf 25840603750411) (lf 25840603750411)) (lf 26941189316623) (lf 5302181903) (lf 1121530463204868280)) (node (node (lf 47832447049751) (lf 16912449603) (lf 47832447049751) (lf 47832447049751)) (lf 7852171315) (lf 118761685926086) (lf 3309875)) (node (lf 8117288054694580748428) (lf 1414163272302936090) (lf 53332287299617) (lf 3309929))) (node (node (node (lf 9597689991) (lf 15369207836) (lf 9597689991) (lf 9597689991)) (lf 3825541129) (lf 5973352521) (lf 16175145169)) (node (node (lf 97316510998665) (lf 138550143057966) (lf 97316510998665) (lf 97316510998665)) (lf 35737416622121) (lf 1728595) (lf 2072817)) (node (node (lf 119307280507029) (lf 131955757547606) (lf 119307280507029) (lf 119307280507029)) (lf 1499191) (lf 53332287234073) (lf 3440961)) (node (lf 18144022437905) (lf 68723839311931) (lf 1941733) (lf 3252619))) (node (node (node (lf 1138699) (lf 1875998) (lf 1138699) (lf 1138699)) (lf 96218878664843) (lf 50033081294923) (lf 68727597867123)) (node (node (lf 5570224147) (lf 12482797626) (lf 5570224147) (lf 5570224147)) (lf 132504104607919) (lf 133605361344659) (lf 3178765)) (node (node (lf 50029859676187) (lf 16241279072) (lf 50029859676187) (lf 50029859676187)) (lf 35737953558581) (lf 1558295504352788506) (lf 3359055)) (node (lf 106113677893785) (lf 106115557073053) (lf 127008761233574) (lf 83572547584016))) (node (node (node (lf 13624500363) (lf 1335374) (lf 13624500363) (lf 13624500363)) (lf 7315267629) (lf 7315496973) (lf 9298276040563618513108)) (node (node (lf 86321931657363) (lf 12885688384) (lf 86321931657363) (lf 86321931657363)) (lf 100617462112403) (lf 14295916693) (lf 3490079)) (node (node (lf 981870491076804746) (lf 138553901154406) (lf 981870491076804746) (lf 981870491076804746)) (lf 106115288719513) (lf 68725987057749) (lf 3539291)) (node (lf 1384611) (lf 12953559201) (lf 15839543466) (lf 136349106503696)))) (node (node (node (node (lf 1335443) (lf 10469269532) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 56630687899719) (lf 1648379043114500142)) (node (node (lf 43433863667727) (lf 105564793733166) (lf 43433863667727) (lf 43433863667727)) (lf 3154436111) (lf 53331750412361) (lf 1711436585663037500)) (node (node (lf 118207768879239) (lf 827470) (lf 118207768879239) (lf 118207768879239)) (lf 7852236853) (lf 1777753) (lf 3424567)) (node (lf 8117414157133615890572) (lf 103916399583387) (lf 1585320401054597152) (lf 3342701))) (node (node (node (lf 11208351879) (lf 136349911810076) (lf 11208351879) (lf 11208351879)) (lf 11342766217) (lf 5973286921) (lf 1990771)) (node (node (lf 6493974569610265067656) (lf 12214452278) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446957) (lf 63228026183699) (lf 1974465)) (node (node (lf 101715094446217) (lf 14630518874) (lf 101715094446217) (lf 101715094446217)) (lf 1396146124410372118) (lf 119311441764505) (lf 3547567)) (node (lf 53328528793617) (lf 35738221912093) (lf 7047274567) (lf 3449251))) (node (node (node (lf 2885902347) (lf 16643981342) (lf 2885902347) (lf 2885902347)) (lf 11611234443) (lf 120410282221707) (lf 68727597867093)) (node (node (lf 10134659219) (lf 12483035194) (lf 10134659219) (lf 10134659219)) (lf 106114751733905) (lf 1744981) (lf 3277077)) (node (node (lf 32437673615371) (lf 15436914790) (lf 32437673615371) (lf 32437673615371)) (lf 66524816023607) (lf 120960977617098) (lf 3277139)) (node (lf 1335331) (lf 9298023808194401697964) (lf 136905372803303) (lf 95667175669776))) (node (node (node (lf 95118293049483) (lf 14631067738) (lf 95118293049483) (lf 95118293049483)) (lf 11879686315) (lf 13758980237) (lf 2039929)) (node (node (lf 117110136348821) (lf 131954281152576) (lf 117110136348821) (lf 117110136348821)) (lf 133602810945683) (lf 16443482325) (lf 3227941)) (node (node (lf 1286173) (lf 136355683172466) (lf 1286173) (lf 1286173)) (lf 136901614297241) (lf 139103053766869) (lf 3408225)) (node (lf 1482921) (lf 581699) (lf 1941613) (lf 10939990040)))) (node (node (node (node (lf 1543577607) (lf 102265050841116) (lf 1543577607) (lf 1543577607)) (lf 8486285992611741450374) (lf 118210990497927) (lf 7584194609)) (node (node (lf 79174434898054) (lf 119858445107246) (lf 79174434898054) (lf 79174434898054)) (lf 792729753094504590) (lf 53331750395921) (lf 16980549821)) (node (node (lf 819738705199775878) (lf 16241279054) (lf 819738705199775878) (lf 819738705199775878)) (lf 16443154611) (lf 66526963769431) (lf 3391803)) (node (lf 1288047087694594062) (lf 103366643826842) (lf 16309346531) (lf 3482023))) (node (node (node (lf 13356032135) (lf 12214255646) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 15638012103) (lf 1666395641519685682)) (node (node (lf 7674638256168252850312) (lf 12214640694) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91882494582086001678942224) (lf 120410953392339) (lf 3227907)) (node (node (lf 6789122479188201341064) (lf 131956025983066) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 100617327796375) (lf 136903762026649) (lf 3260741)) (node (lf 35736342732817) (lf 106115557187757) (lf 6912794663) (lf 3219847))) (node (node (node (lf 10403029131) (lf 12214255651) (lf 10403029131) (lf 10403029131)) (lf 12550758539) (lf 1679437) (lf 112434676557187076642734132)) (node (node (lf 10403111059) (lf 131953878499386) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 6241853525) (lf 3244315)) (node (node (lf 102814874558611) (lf 16242221170) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023605) (lf 990912328639266970) (lf 3408215)) (node (lf 811043) (lf 35738222010417) (lf 136904835915945) (lf 9664225296))) (node (node (node (lf 112711552966797) (lf 15435874339) (lf 112711552966797) (lf 112711552966797)) (lf 11879686285) (lf 15906611405) (lf 1693419988130136120)) (node (node (lf 17044108140551) (lf 639043) (lf 17044108140551) (lf 17044108140551)) (lf 133603213598867) (lf 1761367) (lf 3309863)) (node (lf 86322065875085) (lf 9150449853405433594024) (lf 139103053766813) (lf 3539297)) (node (lf 1876149) (lf 630857) (lf 16175177933) (lf 105563317338136)))) (node (node (node (node (lf 4764852231) (lf 117658213859356) (lf 4764852231) (lf 4764852231)) (lf 3825541159) (lf 126457260597382) (lf 16175177961)) (node (node (lf 82209907429036952849072136) (lf 126455514972206) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 96768768655502) (lf 132505178579089) (lf 139104664527069)) (node (node (lf 84628054252200188107210772) (lf 14362083414) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12685058197) (lf 66526963769429) (lf 3522875)) (node (lf 18144022470681) (lf 1548349) (lf 893029) (lf 3506547))) (node (node (node (lf 92919001391241) (lf 639006) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 14564270217) (lf 134156727894194)) (node (node (lf 1812111379) (lf 133053121708086) (lf 1812111379) (lf 1812111379)) (lf 106114751783081) (lf 120410819158163) (lf 3449251)) (node (node (lf 7969822190145161576584) (lf 827488) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 828762948696850582) (lf 1794139) (lf 3211591)) (node (lf 53328528744465) (lf 103916399599773) (lf 127008828350631) (lf 3441021))) (node (node (node (lf 11476787339) (lf 12885426211) (lf 11476787339) (lf 11476787339)) (lf 4094009387) (lf 7315529805) (lf 139104664576213)) (node (node (lf 14161240211) (lf 12885450816) (lf 14161240211) (lf 14161240211)) (lf 92484965266054652776169490) (lf 7852433429) (lf 3359007)) (node (node (lf 120409073885339) (lf 16913309820) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719541) (lf 53332555817037) (lf 3359067)) (node (lf 1859747) (lf 1441187618913386528) (lf 15906660523) (lf 9664503824))) (node (node (node (lf 17043571204103) (lf 16241279011) (lf 17043571204103) (lf 17043571204103)) (lf 15906218125) (lf 5436465223) (lf 16712016089)) (node (node (lf 30238650327059) (lf 15435874371) (lf 30238650327059) (lf 30238650327059)) (lf 8929061900174174208146) (lf 1540278906820018198) (lf 3359023)) (node (lf 103914386137229) (lf 1531963) (lf 1135028616360984732) (lf 3342691)) (node (lf 88859811084653856798556166) (lf 1745097) (lf 15906480301) (lf 119856968712216))))) (node (node (node (node (node (lf 1335431) (lf 136349643374616) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 1630279) (lf 843855)) (node (node (lf 43432789794827) (lf 16912769148) (lf 43432789794827) (lf 43432789794827)) (lf 3288719375) (lf 12322785372643846045710) (lf 2072701)) (node (node (lf 100615582834835) (lf 14362001486) (lf 100615582834835) (lf 100615582834835)) (lf 4094107701) (lf 118761685926038) (lf 3326259)) (node (lf 8117414157133615939732) (lf 11584825526706189451290) (lf 1585320401323098192) (lf 3342697))) (node (node (node (lf 11208302727) (lf 126454307012636) (lf 11208302727) (lf 11208302727)) (lf 7046897705) (lf 7047094345) (lf 16175145137)) (node (node (lf 114910844559501) (lf 102266795671606) (lf 114910844559501) (lf 114910844559501)) (lf 35737416622097) (lf 63227757764691) (lf 2072769)) (node (node (lf 101715094462601) (lf 133055269191766) (lf 101715094462601) (lf 101715094462601)) (lf 1396146674501828646) (lf 66526963769369) (lf 3473729)) (node (lf 35736342749209) (lf 68723570860077) (lf 2007269) (lf 3375481))) (node (node (node (lf 1006739467) (lf 15435874334) (lf 1006739467) (lf 1006739467)) (lf 11745468587) (lf 50033081278475) (lf 66528306159701)) (node (node (lf 3422773267) (lf 12482887738) (lf 3422773267) (lf 3422773267)) (lf 132503030849681) (lf 981902380739747986) (lf 3244303)) (node (node (lf 50031738724379) (lf 16643981408) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136309) (lf 121510733439179) (lf 3457359)) (node (lf 106113677893777) (lf 139101174472861) (lf 1908841) (lf 85771570872336))) (node (node (node (lf 7453250302387237781643) (lf 14362001443) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094009357) (lf 14027432139) (lf 9150688575524852891828)) (node (node (lf 117108257235091) (lf 12885729344) (lf 117108257235091) (lf 117108257235091)) (lf 133602945179827) (lf 14832836821) (lf 3522847)) (node (node (lf 981886983818403986) (lf 133057014022256) (lf 981886983818403986) (lf 981886983818403986)) (lf 136902151184567) (lf 68725987057741) (lf 3244381)) (node (lf 1417379) (lf 12953526449) (lf 129757540335786) (lf 138548129792016)))) (node (node (node (node (lf 89070240874630) (lf 10940022812) (lf 89070240874630) (lf 89070240874630)) (lf 127005338427527) (lf 56630687948871) (lf 1974385)) (node (node (lf 81605370723237347941498886) (lf 11677491246) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11142049619144025096206) (lf 62128917192783) (lf 1711436585662906428)) (node (node (lf 118209782161559) (lf 1876046) (lf 118209782161559) (lf 118209782161559)) (lf 12416622771) (lf 53332287348821) (lf 3506487)) (node (lf 18144022454295) (lf 102816351084699) (lf 1859683) (lf 3244399))) (node (node (node (lf 13355835527) (lf 138548935098396) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 7047028745) (lf 64329148424243)) (node (node (lf 7674566190327676371080) (lf 117659958689846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416572945) (lf 102157552558725185994768402) (lf 138555110064320)) (node (node (lf 119307280490633) (lf 14630559834) (lf 119307280490633) (lf 119307280490633)) (lf 101717107957927) (lf 136903762043081) (lf 3178821)) (node (lf 53330676293663) (lf 68723839311917) (lf 7047274535) (lf 3506553))) (node (node (node (lf 5033385995) (lf 16912449566) (lf 5033385995) (lf 5033385995)) (lf 102816082649227) (lf 13758980235) (lf 68727597867061)) (node (node (lf 10403094675) (lf 12483076154) (lf 10403094675) (lf 10403094675)) (lf 132503030800529) (lf 5973385299) (lf 3375385)) (node (node (lf 50029859659787) (lf 16107044965) (lf 50029859659787) (lf 50029859659787)) (lf 66524279136297) (lf 990912328639266970) (lf 3293523)) (node (lf 319523) (lf 9298023808194401632412) (lf 132506789404873) (lf 100065222246416))) (node (node (node (lf 112710479093899) (lf 786467) (lf 112710479093899) (lf 112710479093899)) (lf 12684992683) (lf 14832771277) (lf 66528305946681)) (node (node (lf 954862087519248530) (lf 133053792796736) (lf 954862087519248530) (lf 954862087519248530)) (lf 102816619585683) (lf 14832803989) (lf 3309861)) (node (node (lf 85837127663781805736280084) (lf 138554706460786) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288703129) (lf 121510733455517) (lf 3440993)) (node (lf 1876137) (lf 614467) (lf 68726792233005) (lf 95667712540696)))) (node (node (node (node (lf 2617319431) (lf 105563585773596) (lf 2617319431) (lf 2617319431)) (lf 8486322021408760414342) (lf 127007083520135) (lf 7584161873)) (node (node (lf 95667109314694) (lf 11677728814) (lf 95667109314694) (lf 95667109314694)) (lf 96768768688294) (lf 53331750363153) (lf 16980484317)) (node (node (lf 963853893275631750) (lf 16643981390) (lf 963853893275631750) (lf 963853893275631750)) (lf 12685090997) (lf 53332287348761) (lf 3440955)) (node (lf 1288047087694561294) (lf 103366643761306) (lf 1089997568963535010) (lf 3359091))) (node (node (node (lf 7305658333200028598407) (lf 12482723870) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416524425) (lf 13490512009) (lf 1666395090623021106)) (node (node (lf 7674638256168252833928) (lf 15369420854) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783085) (lf 133605092925651) (lf 3293443)) (node (node (lf 7969714099905612644488) (lf 133055537627226) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 828762948696850582) (lf 136903761928345) (lf 3293509)) (node (lf 53328528777233) (lf 106115557187741) (lf 128108608643271) (lf 3375485))) (node (node (node (lf 11476770955) (lf 12215148598) (lf 11476770955) (lf 11476770955)) (lf 6862972516324592599178) (lf 5436448843) (lf 139104933028083)) (node (node (lf 12013723795) (lf 133053390143546) (lf 12013723795) (lf 12013723795)) (lf 63225878454323) (lf 7852466261) (lf 3375389)) (node (node (lf 120407060603027) (lf 16643981413) (lf 120407060603027) (lf 120407060603027)) (lf 35737953443865) (lf 120410617757850) (lf 3424599)) (node (lf 1368227) (lf 11806208974138999439392) (lf 9150634525732254580904) (lf 9664315408))) (node (node (node (lf 918828891648401546) (lf 15436374118) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906250925) (lf 14832738445) (lf 1693419987324829752)) (node (node (lf 30238650343447) (lf 14362001475) (lf 30238650343447) (lf 30238650343447)) (lf 6863008549520194945170) (lf 1540279456911474758) (lf 3244331)) (node (lf 103914386186389) (lf 9150449853405433594008) (lf 139103053717661) (lf 3162467)) (node (lf 1026919682631073954) (lf 696397) (lf 16175177901) (lf 10201096216)))) (node (node (node (node (lf 2617434119) (lf 119857237147676) (lf 2617434119) (lf 2617434119)) (lf 7046766631) (lf 1646665) (lf 132507057856689)) (node (node (lf 79724190736521) (lf 131953073193006) (lf 79724190736521) (lf 79724190736521)) (lf 96218677297294) (lf 132505178546321) (lf 139104664395965)) (node (node (lf 84628054252200188107210760) (lf 14362124374) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16443220149) (lf 53332287332377) (lf 3350935)) (node (lf 18144022470673) (lf 35738222026805) (lf 958565) (lf 3539315))) (node (node (node (lf 110511187435657) (lf 14362001438) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 15638012041) (lf 134156727763122)) (node (node (lf 3422724115) (lf 136351656640566) (lf 3422724115) (lf 3422724115)) (lf 97318524493969) (lf 133605361377491) (lf 3514795)) (node (node (lf 7969822190145161560200) (lf 1876064) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167352037526) (lf 1558296054712647754) (lf 3342663)) (node (lf 53330676293657) (lf 139100906021037) (lf 127558852821190) (lf 3506557))) (node (node (node (lf 13624270987) (lf 12886237248) (lf 13624270987) (lf 13624270987)) (lf 3020251149) (lf 5436448781) (lf 139104664576181)) (node (node (lf 14161436819) (lf 12885540928) (lf 14161436819) (lf 14161436819)) (lf 92487031301390908245950482) (lf 14564368595) (lf 3408159)) (node (node (lf 120409073868947) (lf 131956831289446) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974297) (lf 68725987057755) (lf 3391835)) (node (lf 368675) (lf 1441187618644951072) (lf 15906463915) (lf 126453501706256))) (node (node (node (lf 25840603766799) (lf 16241680498) (lf 25840603766799) (lf 25840603766799)) (lf 8707709976289488486540) (lf 5436465167) (lf 16712016057)) (node (node (lf 47830836371475) (lf 16107044931) (lf 47830836371475) (lf 47830836371475)) (lf 8929061901273685835922) (lf 119311441748167) (lf 3211569)) (node (lf 121508719730837) (lf 32439015923739) (lf 53332555800657) (lf 3178857)) (node (lf 100617059377319) (lf 1876169) (lf 9298240007367613317292) (lf 10201333784))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25ce30086031221 0x22724bac4390809 0x227a4bbc95f0c0a 0x25de4bb86010c12) (w 0x1c844bcc7c30db9 0x20024bec19312f7 0x25ec1ee497f8a4e 0x250c29388029303)) (q (w 0x5440c9498392d2 0x1cae360872a930b 0x25fc4a0498787be 0x1afc394497f92c6) (w 0x1eaa4c4c6e507be 0x2636392898b8f5a 0x10124c7c5950b7d 0x1f0c37e49918a62))) (q (q (w 0x1eac3d6876e8dfb 0x19d44cac58d1327 0x26660d7858c932f 0x65c4cdc9790ed5) (w 0x267e3e187a6933b 0x1c22389c7c30e25 0xd0c19d499f933e 0x268e11785d89343)) (q (w 0x1b9a4d2c9930ce9 0x269e0ca86e78d82 0xa7a4d4c23f0bc9 0xbc419d49ab84a2) (w 0x26be0a08396935b 0x20a24d8c2a907bd 0x20a24d9c9350ac2 0x94441b49b58746)))) (q (q (q (w 0x43428449b79066 0x26ee0a881949373 0x81c2e182390671 0x6bc0d587da937b) (w 0x270610785c2937f 0x270e0ed82f5001d 0x1ba4380c7b30e01 0xc9a16fc1e305be)) (q (w 0x13a431d49c5869a 0x175a4e3c4b70a0e 0xf624e4c4350b76 0xc6c33549cb874a) (w 0x10c421c8508939b 0x2746218841c939f 0x274e14d805f0bd1 0x275612382bb0bee))) (q (q (w 0x275e0d480f7032d 0x1c824ecc30f05ed 0xf6c1c089db8e26 0x1cca4eec1af074a) (w 0x15ac1fc87670f4a 0x1d9e10685c08ad7 0x195c31f49df8b9a 0xf744bd81968caf)) (q (w 0x1ee43dd876c93c3 0x2796434800e93c7 0x1dc24f3c6c30f6d 0x27a639487718ee6) (w 0x1e543a349eb8b16 0x1af635e870c8e8f 0x162a36ec9e70db9 0x1eec391470d9336))))) (q (q (q (q (w 0x27be1ee89ed8f72 0x27c60ab815b001d 0x1dac3aec7c30eb9 0x27d635f871a93e7) (w 0x1b7c4fbc7bb0e29 0x27d64fa876293f3 0x27c642d89f11195 0x564436c86d001d)) (q (w 0x27c64f8815d02aa 0xf724fdc75d0f6d 0x221c00749fd93d6 0x217e42f800e93ff) (w 0x3a438c871001d 0x1aec39c485b90b6 0x2642500c6f107f2 0x12fc28249918a5a))) (q (q (w 0x28164f483dc9407 0x59e0b4800902cd 0x5a62028873001d 0xcaa439c7c30e11) (w 0x263433a4a07933e 0x282e43987209413 0x1c3a506c2d50705 0x1b941958a0f8d7e)) (q (w 0x1d5e3d687569423 0x285627d8a138dc2 0x1e9c3a9c7c30ea5 0x286635e86e0942f) (w 0x286e3728a0f0659 0xa6a42bc857001d 0xd344944a1d848a 0xd0250fc8e1115e)))) (q (q (q (w 0x15c42024a21841a 0x22bc28a88be9447 0x1d4c3b54a259166 0x28a63dd87b8944f) (w 0x1b92515c373027d 0xd344a346bf8d7e 0x7da372c8b311ca 0xfe2434c92110d2)) (q (w 0x221c0fb4a2d8e5e 0x180c41e488792ba 0x180c46f4a2f9092 0x1aec3784a3191da) (w 0xc2439c86bb83c6 0x169c31e430987f2 0xe4a519c5a10de3 0x28de1ca8a3580c2))) (q (q (w 0xd0251cc4c10a0d 0xa5a51dc1d703b6 0x9442f44a3d84a2 0x290606d800e947f) (w 0x1792521c9f70e15 0x1f0c3a24a458b2a 0x291e3dd875e8e8b 0x16543204a498eaa)) (q (w 0x25942e6896a9497 0x293e2548540949b 0xc74277817f01dd 0x5fe50a819681df) (w 0xa7a18ec20d0b85 0x181c41e4a51841a 0xe8c4174a53908e 0x182c46f4a55874a)))))) (q (q (q (q (q (w 0x65a52cc88d14af 0x214c0074a5b9312 0x28ee51d800e94bb 0x297e48386071245) (w 0x24b2432c865001d 0x18ea530c821028a 0x141a531c5a10b4e 0x299e2968a658972)) (q (w 0xcea10ac1d70429 0x17a2534c10705de 0x14544514a6b80c6 0x158c4964a6d9126) (w 0x1102537c8211292 0x9ec2f44a718b9e 0x7b41bb4a7384de 0x1eb43cd437786f2))) (q (q (w 0x2b23cdc71706f3 0x1e5a53ac05700ba 0x29de39087c38f86 0x1c2a53cc9ed07b5) (w 0x1e5a53dc7990f76 0x8e4220479793ce 0xc3c18b839493cf 0x29fe51487a894fb)) (q (w 0x2a061ed89db0705 0x19ca541c7b30d61 0x191c33a4a858b8e 0x2a1e29386748c8f) (w 0x1e62544c6451099 0x1f0c3d347998f76 0x18cc53d832c9517 0x2a3e21e8042951b)))) (q (q (q (w 0x2544ca89109d 0xca2358c6b30d62 0x18d2359c6c30e12 0x267c33b46c38c8a) (w 0x13842be47098656 0xd2c1a68806933f 0x2a4e4ed83849523 0x2a56444834d1119)) (q (w 0x1a42360c6c10e39 0xd44543471d8bda 0x7742d08596950f 0x2a5e38987b68b2f) (w 0x18c2f54a998706 0x1a3a54ec0611537 0x17c2f54a999532 0x17cc2f24a9f80ba))) (q (q (w 0x2a8e01a829c9543 0xc9a552c2510535 0xd3441c4a439486 0x15b62b68a22954f) (w 0xa6a511c15f0aa1 0xe0a554c26f04e6 0x1ecc3a54aab85b2 0x1d02556c72f0e97)) (q (w 0x191448c47418f66 0x2ac62e38676955f 0x155a559c35111e1 0xea440b4ab5897e) (w 0x281e5038672956f 0x2ae601880350a15 0x141c55dc4e70809 0xb4a55ec46f139e))))) (q (q (q (q (w 0x10f42024abf83e2 0xcfc4544ac189d2 0x17a2561c34306a2 0x1eec3aa4ac58bda) (w 0x146c33a47158e2a 0xcec1158214958f 0x3a564c341042b 0x2a0c39747ed8fda)) (q (w 0x19aa397c3f90002 0x60a541c69f063e 0x3a565c06d078a 0xbc41a041e583ca) (w 0x2b3e178839a959b 0x78a568c3b5072d 0x10cc20d4a019402 0x2816502858895a7))) (q (q (w 0x141a56ac4990b19 0x26444dc4ad7897e 0x2b6e276863a95b3 0x141a56ec4bb0aa2) (w 0x280256fc50b0866 0xd6426e846504d6 0x5c4347869106aa 0x1b5c3db83db02de)) (q (w 0x266c2c4426b8e42 0x1542570c1930daf 0x64a571c55708d2 0xbc43204ae581f2) (w 0x2ba62de859695cf 0x652575c7bb0dbd 0xe940d5838313f2 0x1114223872e95db)))) (q (q (q (w 0xec40a2826a888b 0x27e41c2426b8342 0xca450c8196888f 0x2bc61d883da95df) (w 0x1632579ca0907b5 0x1d7a57ac4fb144e 0xc7c1c9475f95d6 0x266c2c64aeb862a)) (q (w 0x124457cc19515ef 0x50c0c94afb8102 0x3e428b8a1495fb 0x12d42294aff95ca) (w 0x157c2a14b01880a 0x15044f985889607 0x18c43b9879c960b 0x1c7c3a14b078ec6))) (q (q (w 0x2c2600084490d72 0x18f2585c5f90bc5 0x17dc2ec4b0d85e2 0x2c3e330865903ee) (w 0x2272588c603113d 0x2c564488b138c0e 0xca2507ca0f0eb1 0x2c660c98b179432)) (q (w 0x2c6e27c8a13032d 0x64a58ecaf70325 0x19a50ac105142a 0x954567406780d6) (w 0x2c862e885c0963f 0x12342c64b23840e 0x2c9e3b68588964b 0x2ca61028369067d))))))) (q (q (q (q (q (q (w 0x4d239cc73907f1 0x10042294b2b8072 0x17fc1048b20965b 0xd42e04b2183ee) (w 0x2c840f58b0f0b7e 0x165431d86610cba 0x43c3f74b2f8802 0x2cce4f686909663)) (q (w 0x270a3acc7730eb1 0x2412b4b3584aa 0x10742824b3785ee 0x1dd43958af09673) (w 0x1c4639687109677 0x2cf628280330a0d 0x162259fc3a51119 0xea41c14b3b9676))) (q (q (w 0x81c19688889683 0x7dc2e885c103f2 0x1c2c301889f0bee 0x157c34587b90f76) (w 0x3c42f6889b10a6 0x190c2838891112e 0x190416a84e90cc2 0x165431d865d114a)) (q (w 0x106c2df47b9962a 0x16540f58b0f1687 0x7dc2e88b42961f 0x22543dc8b0f0bfe) (w 0x214c44d8b2f0802 0x165431d865d0cc2 0x18c52047b9962a 0x13b43dc8add0a9a)))) (q (q (q (w 0x1654597863b0c82 0x1ee644d8853162a 0x652520cb3d1671 0x25da587c58b1336) (w 0x226c3dc84050bea 0x81c59a8b36965f 0x17542df85c1006a 0x17ac18a81f70cd6)) (q (w 0x2cbc2ca863b0c82 0x101423585f90bfa 0x1ee644d88530f72 0x64a597c1af1065) (w 0x1da43d04b37820a 0x194e1fc86530e6e 0x13e259cc231067d 0xcea5a1c76f0eae))) (q (q (w 0x95c2f54b4581b2 0x2d2610385c0968f 0xb9c31e4b4b8baa 0x180c4484b4d8cb6) (w 0x1ccc1fc4b4f913e 0x170401a841a8e67 0x17125a9c5bf16a3 0x2d1a4d1c5bf1346)) (q (w 0x84c2e24b4788a6 0xbac5a380030836 0x2d4c2e881f705ce 0x12dc271863d0b2a) (w 0x17dc2fa84050976 0x1ee444d8853169e 0xcfa3dccb150b2a 0x190c3474b4786ce))))) (q (q (q (q (w 0x2d5e0a8854296ab 0x19aa39bc73707f1 0x2d6631d8641062a 0x1fba5adc9930ce1) (w 0x143429385070212 0x2d7e35288a496bb 0x1d8a556caad07f1 0x5842ab47638ee6)) (q (w 0x2d8e082832896c3 0x17942f1806508a5 0x2a541ad8b3096cb 0x26341ed4b31911a) (w 0x19c25b4c67716cf 0x2d4c5368b6b8b8e 0x1ab459f4b6d9146 0x1eac3d68717070e))) (q (q (w 0x3c4458b3d16da 0x2b740a080db071e 0xb54321823f10a6 0x229432c84e90c82) (w 0x194229863b0cba 0x291444b8401169e 0x2c543dc85950bc6 0x1eae54b868e870f)) (q (w 0x2d3c35286a916b1 0x2c542ca889b070e 0x1eb60408194870f 0x84a17ec1db05f9) (w 0x169c332421383ae 0x199e2d386668ccb 0xbea334c5a70cd1 0x76412b42fb83b6)))) (q (q (q (w 0x85e0eb821684af 0x272217fc1db05fd 0x76c17c48538b46 0xbde0ed82f685f3) (w 0x19aa4e4c5a71399 0x168c2ec466b8b4e 0x17fe2d285fe8bb3 0x27622ebc5a30bad)) (q (w 0x169c56049cd83b6 0x2a0e2768a8293b3 0x172a120c1d10481 0xfbc22445cb8b36) (w 0x19562cf86548893 0xb82328c59f0ca1 0x74c16e42e183a6 0x17c62ce85f085bb))) (q (q (w 0x12ba259c3f10965 0xfc425844af87e2 0x7f60e781fc8963 0x1642208c3ed0821) (w 0x7542c9459183aa 0x164e0848a6683ab 0xb7a533c10b1651 0xd6c56142df83a6)) (q (w 0x2b0e1f78b089583 0x2c82222c3ef0889 0x1adc0004b09800e 0x1ae635c80008d6f) (w 0x78a000c6b50001 0x1bac0f146b58dd2 0x1bae37681e28dd3 0xfe20f1c6ef03c5)))))) (q (q (q (q (q (w 0x1cd41fc46ed8e62 0x1bbe3c7860c87f3 0x1b62306c7930c19 0x1e5436446d98f76) (w 0x1b463b986d08d93 0x1b4a36dc7730db5 0x1ecc3bb46d38e5a 0x1cc63d9873a8e5b)) (q (w 0x1ba2379c7b30de5 0x1ed437646e98f6a 0x1cd63d287788ddb 0x239dc7a50f05) (w 0x1e9437540018f4a 0x1cce3d287328dd7 0x1d3a1fcc79107f1 0x1da435b474f8ed2))) (q (q (w 0x1cde3b487368d6f 0x1c1a37dc71f0df5 0x1c7c35c47078e3e 0x75e0eb800e8d73) (w 0x3a0f4c1e9001d 0x73400741dd83ba 0x7660ec800e839b 0x3a0edc1db001d)) (q (w 0x218400741e783ce 0x1da6418800e8e3f 0x3a3b9c877001d 0x21ec007477790fe) (w 0x1e0e407800e8ef3 0x7da007c883001d 0x2c0fb4007800e 0x3600681f68017)))) (q (q (q (w 0x7520fbc3f30b21 0x16640fb41d587e6 0x7562cc81d483ef 0x2a0a2c8c22f10a5) (w 0x18453545998b4e 0x1e460d68afa8f1f 0x2c223c9c1a915fd 0x144439b47958b4a)) (q (w 0x84417b45118a32 0x76c20c84c68a33 0x51c5a047a581be 0x1ed619889cc8f67) (w 0x1eee005800703b5 0x2b22407c3a307b5 0x652418c00501b2 0x1adc38248538ebe))) (q (q (w 0x19d450b84f88e0b 0x21de0a28b3690c3 0x190243dc4e115b5 0x1ae243fc63d09c6) (w 0x220e0cb810301fe 0x150a535c3af0d75 0x158c0a3869113f6 0x37c26341478752)) (q (w 0xf7c4c6867693f7 0x340038a5c931b 0x129431f4a838016 0x2bee1088a5c95b7) (w 0x142a57fc6430c75 0x12b42224b098832 0x13e2222c5410a86 0x146c07c85411492))))) (q (q (q (q (w 0x3ec4304b158952 0x2c863af854090c3 0x1a3a594c2d91631 0x19142b183b113de) (w 0x2cfe13885fe93df 0xb40eb4b418bd6 0x21861a88860969f 0x2dbe2f887370f15)) (q (w 0x1e042e54b7184d2 0x16cc3184b738dd2 0x2cf406a8a5c8b67 0x18c52e4b758a0e) (w 0x2cf42a6855101aa 0x2de625a8b778a0e 0x20c25bdca290d19 0xde43b0483181be))) (q (q (w 0x2c1e583853e96fb 0x2c4a5bfc02f0a15 0x226c5414b818b2a 0x2e0e55684b09507) (w 0x13dc5c2c47d0b0d 0x1d8452387570eda 0x161c51384f6970f 0x2e1c29f847b0902)) (q (w 0x2e2611385ca970f 0x10125c5c4a9170d 0x6522bbc5770af2 0x163c31b4b8d8906) (w 0x178c221853e971f 0x2e461c38595094a 0x20ca5c9c1bf07b5 0x3642654b959332)))) (q (q (q (w 0x17c25cbc5090a0a 0x2e66345868f04d2 0x11160ca80190889 0x16fa5cdc7890be1) (w 0x22325cec4130b9e 0x11144c24b9f965e 0x2e34581444582a2 0xef41b48a82971b)) (q (w 0xb741ca833b0602 0x204435c81011112 0x53c078888b05aa 0x11143198141028a) (w 0x1d743e18195032e 0x2e643e087b70dce 0x7dc58384ad1066 0x1ce43c487030ef6))) (q (q (w 0x122c39983f90e6e 0x22642c2847b08fe 0xb763038851111e 0x129459e8b5d14b9) (w 0xe5c16a82550c6a 0x20ca222c50d072a 0x222c2228141171a 0x28a4347839d074a)) (q (w 0x1db4373875d0f86 0xb742c587750ed6 0x22344528b2f0c8a 0x149c3f786ad0d4a) (w 0x228c53685230a3a 0x2e6216ec603113e 0x1e1c3c685cb07ea 0x9a411383070d76)))))))) (q (q (q (q (q (q (q (w 0x1a2c34786710cea 0x1db43b78a291316 0x7dc31944458b0e 0x1aec19d877d05aa) (w 0x89c1a18a951662 0x19c433a82690756 0x28a44c5868b0d1e 0x1dac3b6876f0f86)) (q (w 0x22943228b2f0b12 0x224c35686a5111a 0x226430382dd1716 0x180c44f88a310a2) (w 0xb742af8b5e85bb 0x16fa16ec603113e 0x16545ce44ad8826 0x1ee4381cb130b0b))) (q (q (w 0x10644dc478d9142 0x178c2278a5d1373 0x1014303889d0b2a 0x226c1c384b70986) (w 0x143429387ef1142 0x2c4445087030f1a 0x2a0e16e88a314da 0x2ba583c6ad173d)) (q (w 0x17143e6802d004e 0x162420c84910336 0x119c3b68a5d0b0e 0x178c523844f08da) (w 0x181c44e85951722 0xe1c25b84c3080a 0x2284541878d1136 0x1c0c301889f05ba)))) (q (q (q (w 0xb74301889f1142 0x1e362ca8b588e07 0x17cc3dc83fd1626 0x227c16e88a11136) (w 0x224c5c384a50c06 0x2d92597ca830e06 0x14f41c383fb1702 0x2cbc5c384a51142)) (q (w 0x2a0c16e87031126 0x1c0e2ca85e285bb 0x2a0e32e84b70c75 0x229430186a5113d) (w 0xb7616e855f165f 0x18f2598c4130b85 0x2e1e1738b818cbe 0x13dc27d80c50965))) (q (q (w 0x1ee42e7898e818b 0x2e3622885529717 0x131452e8b9182b6 0x2e2c1fe841716b2) (w 0x1a942ca889b0f72 0x123455680c48f73 0x12ec1c34aad88fa 0x29725cfc89b080a)) (q (w 0x2d644c784c5082e 0x112c5cf83fd0b9e 0x1ee4522870300ca 0x1a9445285691022) (w 0x1ee62ac889b0b2a 0x2e263388b890ce9 0x5043d889a71065 0x12943c085511712))))) (q (q (q (q (w 0x12342c184f70dda 0x223c44c847d08fe 0x55c57d45838ab2 0x15342a8833f08a2) (w 0x13dc27d84a501e2 0x1bb43c08b88934f 0x2a544d384090f03 0x223c44c86750686)) (q (w 0x1dc45ca49a7913a 0x22342c189a70f5e 0x29b444985590d5a 0x228432285670c1e) (w 0x2d7c2b488111146 0x181c44e88950f72 0x12345ca458385ba 0x1e9c356888d0f02))) (q (q (w 0x160c3ab87530ede 0x22845af85670c8a 0x228c44788990f72 0x181c44e860f14da) (w 0x2d7a2c1c2dd112a 0x160e58885830aca 0x18cc31880cb095d 0x1e043d387c30f73)) (q (w 0x269e516874b0c8a 0x2a5625f8585070d 0x1cdc4d3877b03ed 0x112c4c88b74934f) (w 0x226c2a6855108a2 0x17d422585e295f7 0x1dc4583858c96eb 0x2ae42e14b958f5e)))) (q (q (q (w 0x11440ab8a5d0832 0x18aa5d0c54d0aa2 0x1e4413687cd093a 0x5040ae883304ae) (w 0x112c2f4855300c2 0x2e8425a84050bea 0x12345ca86710b8e 0x191440889a7083e)) (q (w 0x226444d85690ace 0x228427a8559111e 0x2274301889f152a 0x22942b288950c0e) (w 0x228c301889f0d4a 0x29724d3c58305ba 0x15342a984c102b6 0x2e861e1800a972b))) (q (q (w 0x2c225d1c46d015d 0x104c56c4b098226 0x112c228840514ba 0x26e45ca4ba59136) (w 0x2bec5bc84c1174a 0x15a44088607113a 0x1fbc2868559112a 0xb742c18b2f0a4e)) (q (w 0x2dda2c1c8a3134e 0x28a45cc49a7897e 0x1ccc3c087890f52 0x1cec3c447a98c8a) (w 0x1e9c39dcb991712 0x13dc3aa87531452 0x123424587a9094e 0x1114322860708fa)))))) (q (q (q (q (q (w 0x22645af86070c8a 0x227c4518851111e 0x11162c186031126 0x181c3c08a171559) (w 0x1e1a3d4c48b091a 0x9a418382270d76 0x1a3c33886751712 0x1d4c51487a70d16)) (q (w 0x1e3425284f70eaa 0x11f430387a9099a 0x2c1c2c44755891a 0x2ab43ab876f0f53) (w 0x226c24587550c9a 0x228c428888f1132 0x227c35288a51126 0x111445085830c06))) (q (q (w 0x1d5616e8607113a 0xc1c113841f16e5 0x19c433a8b6d04d2 0x214444c868b0d1e) (w 0x2e7a50bc89d1146 0x2e2c2e787030896 0x129457f4aad931e 0x28a44c584f7142e)) (q (w 0x1dac3b6876f0ea6 0x1a943aa88a50b0e 0x2ab420385951126 0x11144508607113a) (w 0x22542c18603113e 0x262c39d444585ba 0x19143b6876f1452 0x227c246848b0f52)))) (q (q (q (w 0x2e641fb87b88e77 0x1d3c396878903ee 0xc1c0f186b50dd6 0x19c433a8269044e) (w 0x28a44c5868f0d16 0x1dac3b6876f0f86 0x2264322873b0b0e 0x2a5445084f510a2)) (q (w 0x225444f8607113a 0x89e44f88a316be 0x9a655a815b0af9 0x11142c18603044d) (w 0x278c2c4422785ba 0x16221fbc68f060f 0x2a62222c3db13d2 0x204444583a905b2))) (q (q (w 0x155c0a0815b02c2 0x297408784511112 0x14345ae8507167a 0x1cee32285270fde) (w 0x7dc5cc87970f71 0x28b43bd878b0e96 0x6b43e6474f8e6e 0x11042c58833093e)) (q (w 0x84c3ce80410ee2 0x14242e18631021e 0x104c2e7858f15b2 0x11542458405173a) (w 0x1cec25284b50e9e 0x143444788991136 0x225428e85150a46 0x191430785270fde))))) (q (q (q (q (w 0x10658988a10b52 0x11441fd83fd04d1 0x2cf452e84bf070e 0x10425f89a716ba) (w 0x29b428685830d0e 0x228c11382dd112a 0x8f2020cb1116be 0x1bd40fe4227807a)) (q (w 0x171421a85c0847b 0xb765a1858884d3 0x1654381846916c9 0x160e20c8508870f) (w 0xe6c1cb831105f5 0x1d3e38681928e77 0x18f23aac065072d 0xe5a3c4c65f05d6))) (q (q (w 0x3823d4c25502b2 0x37426447cd81ca 0x50450647ef8aa6 0x131a428c5510c7e) (w 0x9aa445c4530012 0x92c1cb426b8ac6 0x104c5cb4899876a 0xbc419c489b87fa)) (q (w 0x1060208896913b 0x101244bc34307b5 0x2cfa44fc5730ade 0x228e2f185eb08ea) (w 0x1bde37586f70481 0x22962c589e30d21 0x17042df80350425 0xcfc18782fc934f)))) (q (q (q (w 0x14bc2844a178682 0x3fc27e4a5d8826 0x14ac20244ab8956 0x18412b452b8a5e) (w 0x29b62f185eb0bfa 0x160a256c5d30959 0x1aa45884a958226 0x10cc5a940418082)) (q (w 0x14d42024a998b7e 0x11bc4ba45358a6e 0x1fbc2a6497589ce 0x2ab62fc84048fdf) (w 0x154257dc3a507b5 0xe941ee4aff82ae 0xcf616a833c960f 0xbea585c44b1615))) (q (q (w 0x2c461c9839701b6 0x4f2589c31f0cd1 0xe945024b2f807a 0x29e653c868e967f) (w 0x2d0e178824b0725 0x64a5aec4c50c81 0x11ac2a64b5f81ee 0x11bc2024b6d88ea)) (q (w 0x2de6178839496ef 0x18f25c5c0710159 0x1ad24fdc63b13f6 0x10420eac1d50e5a) (w 0x1ae4561873f07ea 0x1504010804f0182 0xfd627c84f70a7e 0x1bfa39fc27104ad))))))) (q (q (q (q (q (q (w 0x112215ac2b50dd2 0x60a37fca2d0e82 0xd0c342474180e2 0x2e5e18f8394972b) (w 0x10425ccc89f0aa5 0x8627c84f70042 0x191433886110d15 0xfd625483f4973f)) (q (w 0x1dbc514898b173d 0xf7a5cfc5870eda 0xcea30cc6770c32 0x3825d2c63305aa) (w 0x191434740e781ce 0x2ea64c98588974f 0x1aea5d5c9f10aa1 0x19c25d6c2ad0562))) (q (q (w 0x184c30b868b14fe 0x65253fc645173e 0x4140cb4b9f8282 0x1cdc3d08650975f) (w 0x2ece2348aba9763 0x2ed618684d71761 0x2ede26181110a0d 0x2ed63488bb50d15)) (q (w 0x14e24c3c9870ee9 0x18aa5dcc3fb0802 0xbda5ddc6910bda 0x1d741fa4bbd8622) (w 0xfd62c4876b0ea6 0x1e025dfc5150b19 0x1e9c2c68671084e 0x131457f4bc18ed6)))) (q (q (q (w 0x2f1626f84ca9787 0x13e25adcb5b0b19 0x12a427b4bc78952 0x2f2e3228af29793) (w 0x22424fac9f50709 0x3dc57740418082 0x2f3e2b483f6979b 0x17625e8c3070d15)) (q (w 0x1da5e9c43b046a 0x16544d1407788da 0xc406c81d69347 0x23041e0881297ab) (w 0xe74502855f0ac2 0x188c14d4bd7872e 0xe944534bd98bd2 0x157c0318a0517ae))) (q (q (w 0xa8431188c10bd2 0x22ec129829b0d4a 0x2f6e30586031112 0x17a259fc55f167d) (w 0x261c2c64bdd84a6 0x2f86127839697bf 0x98c22f84d90611 0x98e0b8816f0442)) (q (w 0x22c2184c1af1069 0x13662ac855f0aa6 0x22f259dc5691675 0x15a45024be38c7e) (w 0xd6c45f4be58762 0x2fa6128839a97cf 0xa725f5c5950bd5 0x2ccc5834bed8586))))) (q (q (q (q (w 0x190c3228be29667 0x204c3d488a697c7 0x2fbe1ce83b1074a 0x2445f8c2530535) (w 0x22242f68bdc97e7 0x28a45f7860b0d22 0x22b4184858b0eda 0x2441638bf097bb)) (q (w 0x123c3e788bb17eb 0x2f765ee88ad0922 0x1116293835b0889 0x13645ee860b1111) (w 0x182c4564bf7915a 0xef41dc800a97f3 0x54440988a7072e 0x11444588b03028a))) (q (q (w 0x8a41ee87210eba 0x222414d829f0542 0x110c02f806517f2 0xc2441a88b717ee) (w 0x56c4584bef97de 0x2fde2b4855f1026 0x2fdc5ee8bf91111 0x1ae25eecbef00c6)) (q (w 0xf6a5f7c149029a 0x1a3a5fbc3550756 0x2fee1d583db0616 0x2ff615182a50d69) (w 0x2ffe1d28a93160d 0x22f435880111385 0x88432282650d6a 0xe741ed868f0d22)))) (q (q (q (w 0x215445583970736 0x1db45148bfb116a 0xa7a600c7750e56 0x300e10785c50bc2) (w 0x30160a5814f0d6d 0xd4e1cf835307b5 0x301e15182a503c5 0x30261cb83110735)) (q (w 0x302e45c86071159 0x22dc006800b10ad 0x303e3228630981b 0x1a94460855f1165) (w 0x1aea608c6031176 0x19d41d7878706b2 0x262c5fb868f1712 0x1db43b7872b1452))) (q (q (w 0x22a40d785890eea 0x215432286ad106a 0x22f420f850d116a 0x10cc30388b9131e) (w 0x180c45d86a51182 0xe5a609c8b30876 0x1aa445f4c1582ba 0x304e30188bb1826)) (q (w 0x305e30186a91175 0x70424889950f01 0x180c30385670aca 0xb1c45487cf1166) (w 0x143445a88ab058a 0x304c3058889083e 0x230460b88bf0c8a 0x22f430188bb0d4a)))))) (q (q (q (q (q (w 0x10cc30388b9131e 0x55c0f447818876 0x1364606881300b6 0x176c10185690536) (w 0x16fc2e188b30bba 0x1e0431589c10bee 0x23046098c111162 0x22e445d88890d4a)) (q (w 0x10ec30386030c16 0x136645684390866 0x18ea3c0c0071819 0x10144cac4e909be) (w 0x22b2608c59516ea 0x2f6a609c8bb0c06 0xc2430588890122 0x22ec35688a91166))) (q (q (w 0x30045eb4bdb8c06 0x5040a5814f04a2 0x20d44dd8195114e 0x1aa445f860b1112) (w 0x157c2c487750dce 0x22a418486a51182 0x180c45d88b30d5a 0x2d5c12888a68297)) (q (w 0x52c03c84830536 0x16243b5875d17b6 0x1a9446088350abe 0x1ab445488b30612) (w 0x22ec3058889058e 0xd0c53c4b578c06 0xf3c52a83230ad2 0x36c60688a71026)))) (q (q (q (w 0x91c128820302ae 0x300c14d829d10ae 0x114445483091182 0x2f042b3858897af) (w 0x1e40ca89790ed6 0x22f40a0864517ae 0x22c4608854d0aa2 0x22ac45b82c716ae)) (q (w 0x20d426c850d116a 0x13a427584e7099a 0x222430388b909be 0x230435488bf0c16) (w 0x22a445983090d4a 0x22b430188bb0d5a 0x22c45ee814a9783 0x2043c881410aa2))) (q (q (w 0x22a44598bc10f9e 0x22ec35286ad1182 0x139c26f88ad0c06 0x215a5e0c8350a1a) (w 0x2f5e084810d17ba 0x95445680810295 0x54422188a70bd2 0x142c2528b050a7e)) (q (w 0x14e429d88a917ae 0x101435486ad0bea 0x1d7445b84d91782 0x6b42af85890ed6) (w 0x303a5edc50d106a 0x30445ba88bd0b1e 0x1dac3e18bdb1162 0x14340d684910b1a))))) (q (q (q (q (w 0x22fc30388b9106a 0x22a45eb850b094a 0x1a94460853b0d5a 0x180c45d86a90a72) (w 0x136445b8405115a 0x24c14e4bdb9782 0x16e45ee88571803 0x18ac4588b750982)) (q (w 0x2f6c3e782c716ae 0x14e429d8bd70a16 0x222430388b90a1a 0x23042fa86a90c16) (w 0x22ec35688a90d4a 0x2f0420288ad0c06 0x2f0645988b709b2 0x52c28584c11161))) (q (q (w 0x94c0408bd710ae 0x14ec46088a91382 0x18942f488350a72 0x143435486a50d5a) (w 0x222430388b909b2 0x119c23884010c16 0x22ec459849d0f9e 0x20d25ebcbc10c06)) (q (w 0x1e425edc1410f22 0x22c441a8bdd82a2 0x30661d28ba69823 0x15342518b571161) (w 0x137c5e089750a1a 0x22dc26c8bd7080a 0x154403c8b9e9837 0x1dd4458829b0dce)))) (q (q (q (w 0x6bc4cc8b570bc2 0x22cc25188a90b7e 0x18a43568625106a 0x2f044ba84890a1a) (w 0x180c45d86071172 0x101426f860b1112 0x306c45b84d917ae 0x2dae3228b6a973f)) (q (w 0x26525e0c251072d 0x2e7c4564bd78b2a 0x306e3228670973f 0x266260ec55f0b0d) (w 0x18b45744c1f944e 0x308e18b81349843 0x30962a980dd0a99 0x22b20bfc0f902fd))) (q (q (w 0x2f6c1cb4c17982e 0x2c1c1ce88a704a2 0x16343ba872b07ba 0x22a43e784910382) (w 0x2f6e15082c5058e 0x28a4458855f0d15 0x16340a0876d0aa2 0xc8a613c4910f22)) (q (w 0x55c0af80db079e 0x80c42b8c0d06ee 0x2d4c2e084191322 0x15342a884510bb6) (w 0x309c3e78b571162 0x22a445e81af0c8a 0x17b42fb8bd7106a 0x23045ed862b0d5a))))))))) (q (q (q (q (q (q (q (q (w 0x22e45cf850d0d4a 0x222430188bb0c0e 0x305c45f88ad0c16 0x137c27484eb09ce) (w 0xdde45b84d9080a 0x264420d802f1545 0x191433a835b0fe2 0x2e7c2868bd7117a)) (q (w 0x305c45f86071172 0xb1c45b84d9080a 0x180c45d860b1112 0x14344cc8993115a) (w 0x180c45d86a51182 0x13642518489115a 0xf3c35688a8879f 0x22b430188bb06ee))) (q (q (w 0xf3e10185c086ef 0x2f2a1bbc3771069 0x22f40d484eb874a 0x271c41a88a91582) (w 0x264428087f10d5a 0xbc1288ad3114e 0x16ec2db829d052e 0x1a94460837717b6)) (q (w 0x136428688b7080a 0x22ec30388b9173e 0x22b430588890c06 0x52a1bbcc17117e) (w 0xa74458825300f2 0x16ec2db8b750bca 0x222430388b90c56 0x180c45d85f50c16)))) (q (q (q (w 0x136635288c08297 0x182c444814b17b6 0x30420a5c6031176 0x28fc3e788a70a9a) (w 0x52c4ba8467093a 0xddc2fa8bb909fe 0x22ec5cf850d116e 0x22b430588890c06)) (q (w 0x14fa0a5c8b3182e 0x114a1bbc58913e6 0x176e2f585e508d6 0x22ca3c0c8b70f01) (w 0xe524f9c8350352 0xf0c3c04b5785ea 0x17244c64b9f878a 0x33c0c645c98552))) (q (q (w 0x16545a040cf8312 0x10ec2024b418e06 0x2a662ca8bd71532 0x2f6e42b89c316b9) (w 0x3036175865b0c79 0xe4a608c203052d 0x1e0260bc39701b6 0x652613c36f06e2)) (q (w 0x6dc4054c29828a 0x15b62b68550836f 0x1422615c6430d09 0x1c22616c50517aa) (w 0x16fc2e285c703f2 0x2a2e54586308e13 0x1542617c4670945 0xf72618c40509ce))))) (q (q (q (q (w 0xc441e84a939526 0x142261ac2731867 0x35c0ed4bc5978a 0x154c2708b76986f) (w 0xc5417b4b778aae 0x107261cc6410c76 0x30ee28585070866 0x190261ec4bf0c81)) (q (w 0x30fe25f863b062a 0x12fc61f82f70c81 0x310e127873a9883 0xcfa622cae31861) (w 0x75c14f4c47841a 0x8bc1094c4983b2 0x2b2109c5bf0b8a 0x6d41ee4c4b87ce))) (q (q (w 0x290c1c141b58746 0xe6c1d982fa9487 0x1cfc2f14c4d872e 0x10ec2e1473f8bd6) (w 0x31462098404989f 0x18d2629c79b0c69 0x110c5624c5585b2 0x315e16c8326958b)) (q (w 0x316621d84350a11 0x316e3908873064d 0x171234fc69f1625 0x3112589c02d005e) (w 0x311628585070826 0x142262ec4130a11 0xa9c5834c5f8a1a 0x1324270855298c3)))) (q (q (q (w 0x36431f44c996c2 0x31962e685c098c7 0x17aa633c6451275 0x1f22235c5e508d6) (w 0x1f5a041c083011a 0x20e041883d00fe 0x2da634c10509f1 0x6b43e94c6b80e6)) (q (w 0x206a636c8e51072 0x31be463883d0286 0x235442481431051 0x31ce301890a98e3) (w 0x15a42c44c759286 0x31e630188ba98ef 0x84a63dc5f70bc9 0x31f622980030836))) (q (q (w 0x20e263fc10515dd 0xa7a640c8df011a 0x1c3bb4c8384a6 0x1a642c9550016) (w 0x1eea643c2bd056e 0x216a644c2bd056e 0x322e468800b000e 0x1c0ec81d7052d)) (q (w 0x21140054c8d8016 0x32464228006991f 0x323e6488c8f0ed1 0x252648c7710f39) (w 0x16c5a74c9380b6 0x322a5a7c29b052e 0x305c5a74c8b801a 0x32360068c8c992b)))))) (q (q (q (q (q (w 0x90c64acc95072d 0x132a64bc845191a 0x323a64cc54909c2 0x217a647c845001a) (w 0x9dc2f24c9b801a 0x1c0058c9a993b 0x42c1a04c9b91d2 0x21fc4e44c9f8416)) (q (w 0x2ea433a4ca18c7a 0xc3c19783749947 0x9a420d4ca58456 0x32a62ca85c4994f) (w 0xe4a655c5950b81 0x8ac14b4cad862e 0xefc5884caf8462 0x32ce27084c69963))) (q (q (w 0x179265ac247053d 0x2aa41cb4cb78bf6 0xc3c6564cb98486 0x124424c8912995b) (w 0x157c2b0882e9977 0x20b429387e8997b 0x24e429387fc997f 0x330e2618c3a9983)) (q (w 0x1632662c20b0681 0x157c5824cc78922 0x207c2b4893a9993 0x2abc48a4cbd997a) (w 0x333612885da9997 0x2b6a667c2510bd5 0x32f45374cd18c86 0x2c4c107829c94df)))) (q (q (q (w 0x33561008c0099a7 0x210a66bcc5b07b1 0xc414e4cd98382 0x337661b8cdb8056) (w 0x325a66fc5f70bd1 0x9ec13b81eb03e2 0x33861238c7a992f 0x178a671c55f1085)) (q (w 0xe52672c5e500ca 0xc5418f8aeb00c2 0x33a6247858a99cf 0x724675c03f026d) (w 0x30561e08c1499db 0x1012677c60b1065 0x5742a84cf1893e 0x33d621d85d899e7))) (q (q (w 0x210266cccd90f91 0x182c41e4cf78abe 0x10ec219898e99f3 0xbdc004873e99f7) (w 0x170267ec2070406 0x33f42e04cff8baa 0x9c459a8c8f0ba2 0x165438185eb1682)) (q (w 0x9ec0c5880a966b 0x17b42ff814704fa 0x17644d3427d909e 0x28ba67ec1eb048e) (w 0x95c10185c10ba2 0x34060328595191e 0x114c352840116b1 0x10d420d8cfd188a))))) (q (q (q (q (w 0x34040f58247134e 0xbb417980db01ae 0x1654422800501be 0x8e419f4d0180ca) (w 0xbdc35285d91a07 0x1e945ac89fb0cbe 0xd442284530802 0x105c20c8b530066)) (q (w 0x16540328d010ed2 0x323c1238cee8f4b 0x18ec33082f71a06 0x1e9422584050976) (w 0x105c01a803316a6 0x211468087690832 0x1e96032883d0b2a 0x1e941be860b136d))) (q (q (w 0x1426347a5907a 0x130c3b449b78836 0x112c4db4d018832 0x13143b44d05880a) (w 0x34141fd841716ca 0x1e94320887f1a02 0x165442285df00ca 0x131422887688f4b)) (q (w 0x28ba445c88b1a0b 0x222c5ac85f38be6 0x21141fe8413082e 0x16543d2846b0bca) (w 0x35c622841a9117 0x1762683c00501b6 0x1e545a981eb18f6 0x197468387690832)))) (q (q (q (w 0x114425d863b0cc2 0x222c202887f0bca 0x165442287a508d6 0x325c17889a69a0f) (w 0x31ec2ec827d106e 0x21fc43d85e5191e 0x1654422846b080a 0x17041018cee84fb)) (q (w 0x9f40f585ff0ba2 0x2a0c31d866109e2 0xc031841b096e 0x1014683884108a6) (w 0x1e942f2846b1116 0x20f42ca88450886 0x18ec3308b3484fb 0x100443f84b71506))) (q (q (w 0x328419d44f18b2a 0x7b42ec89a705ce 0x81c68185c08f4b 0x19ac647863d05ee) (w 0x17e45ac85030f4a 0x106c27884050bea 0xc004825304aa 0x17ac3818271108a)) (q (w 0x2d623d2c59504fa 0x106468084f1155a 0x9f43818595108a 0x26dc2fc8b5889e3) (w 0x95a445c595080a 0x1e5430f82eb053a 0x17ac38182711682 0x165443f84011626))))))) (q (q (q (q (q (q (w 0x106c2dd888b0be6 0x21143d284f116a6 0x16ee13e87030b2a 0x18ec330865d0f29) (w 0x28ba32ec4010976 0x106c32e840516ea 0x17ac3818271108a 0x19762dd859504fa)) (q (w 0x197455a806109e1 0x165413e85eb0b76 0x20f41298cee89e3 0x16ee2ca827d0bd6) (w 0x2d6406d869d0aa9 0x1976262863b0c82 0x4ec3f5851b10c1 0x19042528bd501a6))) (q (q (w 0x80c41a873f05ea 0x197c647822b040e 0x16542f5870304e2 0xcec41a469d8c86) (w 0x4ec3f5851b10c2 0x129406f8bd501a6 0x190c34e8b591392 0x16ec3b4865d13f6)) (q (w 0x105c21b8269107e 0x13c41fe84330826 0x2114426827d0e06 0x1aa451740d38b2a) (w 0x19fc19f40d381a6 0x17d42e7840484fb 0x17641fd8b4089e3 0x196c2ddc65f09e2)))) (q (q (q (w 0x323c173863d10fe 0x94c12687030426 0x8bc422800300ca 0x34c4c785950b8a) (w 0x37c1078768849b 0x303431d863d04ae 0x83c12b465d8cb6 0x18f406f82eb0ed2)) (q (w 0x19842dd469d8c76 0x177c647865d0d3a 0x1714117884504e2 0x934069898f0b2a) (w 0x177e30288328b77 0x14fa3caccf91065 0x145442147a599c6 0x1e943b0898b0ce2))) (q (q (w 0x34142618841107e 0x12943ca820f0ed2 0x198432f8b59109e 0x197434e884d0c86) (w 0x16542e2884503e2 0x934069898f0b8e 0x16ee2dd87030886 0x37c28cc5190ed1)) (q (w 0x1a7630288488cbb 0x18f443f866b0b9a 0x91c419824d0cba 0x16ec64786870496) (w 0x263c2ca85c5045e 0xbcc109465d81a6 0x14662e28519000a 0x197442786a50d39))))) (q (q (q (q (w 0x92c41985190c82 0x9342dd8c8f048e 0x263c2ca85c5045e 0x17cc2f2424d81a6) (w 0xbda28cc595049a 0x177c0f8820d192e 0xff4335863d0b77 0x263c2e2822f0bb2)) (q (w 0x17fc0f8884901a6 0x9342f2851908d6 0x16ec43f45df8b2a 0x17fc2ef85d3080a) (w 0x17144c788451092 0x93423585e501a6 0x62a2ddc5190b2a 0x83c3b4805900c6))) (q (q (w 0x21040a3880b18fa 0x18ec41b84b70976 0xb9c17583110626 0x323c43d887f0cc2) (w 0x16ec2e78c7b09e2 0x8bc4228519109e 0x11ac069898f0b8a 0x17942f685eb0886)) (q (w 0x21fa0a3c595049a 0x31ec2788c8f05da 0x263c2e2822f108a 0x165412685e501a6) (w 0x19644d14519828e 0x174c20245bb87fa 0x323c2fd85bb16b2 0x211406f82ed0c76)))) (q (q (q (w 0x34c4c785c5045e 0x1654126846b0bca 0x19aa0a3c519028e 0x17fa2ddcc8f0bf6) (w 0x174c2dd81f10cbe 0x51c31e887f080a 0x9342f2846b0a32 0x34c4c785c5045e)) (q (w 0x5aa069c8450b2a 0x146c3ff414780c6 0x145c4a3424d8a2a 0x1fea126c24d100e) (w 0x1faa28cc91d0a4e 0x146449445bb8a4e 0x145c483424d849a 0x1e5c34645198ff2))) (q (q (w 0x141421a8a408bbf 0x17ee02e82968be7 0xcfc19c80d705f9 0xf141e18c8e8cb3) (w 0x1a7612989d28cbb 0x212a2fdc5fb0539 0x8bc14e479581a6 0x6745af47a5846a)) (q (w 0x15642a88a6e9067 0x1d0e37d8742908b 0x2baa430c9bf19b1 0x234456488b84a2) (w 0xb241668780934f 0x26fe0d688b2936f 0x20d24e9c0e9027d 0x6e44fe49bf937e)))))) (q (q (q (q (q (w 0x13b434f49fd8746 0x2ab606e8c988d3f 0x309a03bc05900ed 0x2184636436586ca) (w 0x1eee00687ba90c3 0x331259ac24719bd 0x16942784b418226 0x2d665318b5889e3)) (q (w 0x2ec25afc3f11705 0xfbc37f4b838b3e 0x2ec60dc8be48dff 0x11125f2c0091885) (w 0x30c42294445837e 0x4363808e981b 0x1b1e4688c8a811f 0x309e43f866b0c79))) (q (q (w 0x285a5bfc02b16fd 0x140b14c318416 0x15642a841638006 0x263c2ca8b509887) (w 0x246424887e696a3 0x1f1c248881a98db 0xd8c1ae8c8c98fb 0x325e23384529917)) (q (w 0x100e20185a516c9 0x103c4b24c998b42 0x10742844cc59232 0x337e2c6884299b3) (w 0xbcc64d824503cd 0x9a42ec424585ce 0x91c14b4ce38b82 0x340631c859699df)))) (q (q (q (w 0x17942f1806504ad 0x1f6c249890a84af 0x340e0198c368927 0x17fa682c3a9174d) (w 0x3122683c5e508d6 0x321c0058d09801a 0x3a685c2b7057a 0x2564003800b001a)) (q (w 0x329e65385c49a1b 0x343e49386451255 0x19da688c2511929 0x3540b24ba99752) (w 0x17ec01580949a27 0xecc6464d15853a 0x3541ca4d17876a 0x346e087833a9a33))) (q (q (w 0x322a68ec2f11941 0x19144ae4c8b8b42 0x32124aec95912aa 0x3400789ff0c8a) (w 0x25764ae80070016 0x1c005800d03b9 0xb8c3dd4d1f8b42 0x348e00681d69a43)) (q (w 0x138c3344d258016 0x25ac322896689c7 0x20b42b189389a4f 0x34ae04088ac9a53) (w 0x592696c645117d 0x34be60b839700c6 0x2cf2698c4bf0c75 0x3d435c4d33897e))))) (q (q (q (q (w 0x34de2cb85e49a6b 0xa6a69cc45116c1 0xef46904d3b858e 0xe4269ec39b072e) (w 0xa7a1c8c3b905c6 0xbc41c94d3f8126 0x350e06a839a9a83 0xbc444e80310675)) (q (w 0x351e02d87689a8b 0x141c28584331575 0x352e219853a9a93 0x353616a839d0725) (w 0x353e016802b067d 0x19a617882e30cd1 0x35461cd805b1551 0xe426a9c20b053d))) (q (q (w 0x35441c9439182b2 0x355617783929aa3 0x26aa6a3c02b1a8d 0x32746834d57953e) (w 0x356e088833a9ab3 0x310a6aec20d0671 0x81c6904d5f894a 0x2e9a6b0c33b067e)) (q (w 0x334434747978f2e 0x278c5d34cd18a82 0xaf460849e38b12 0x35960af8b4e9ac7) (w 0xca26b3c2511ac5 0x177c3194d6985b2 0x32b46578d1e8bbf 0xd841b58d1e9ad7)))) (q (q (q (w 0x340e68183389adb 0xe225cbcb971619 0x15340a084a518a6 0x8945004c538aa6) (w 0x35be1218c16844b 0x35c6006800703b1 0xd8c6b9cd1f184d 0x1c432436786ce)) (q (w 0x35d6487800d0016 0x207a6bbc2e50671 0xde43704d798286 0x12742024d7b8c66) (w 0x35e60a88d789afb 0x35fe0fc823f052d 0x360608280f70ff5 0x2c006800710e1))) (q (q (w 0x36160a288149b07 0x36043f880f9115d 0x6940d487da9b03 0x362629385869b0f) (w 0x1dca49fc93f1b05 0x2534005800d000e 0x32160068c849b07 0x12fc5718d490aa1)) (q (w 0x10d421d8a029b17 0x10c421c8a02886b 0x280c2db85f28873 0x10d42028bb310f6) (w 0x12fc2a88ae3156a 0x10ee082832a886b 0x286a2dbc1431065 0x30dc28345f3820a)))))))) (q (q (q (q (q (q (q (w 0x286e0d088429067 0x9542f58d010735 0x32da5b0cb6102c2 0x2d0c1b34cb78496) (w 0x242a1aec3e106ba 0x26aa1b3c843011a 0x2ae625f8b7f1572 0x17a2680c2a907b9)) (q (w 0x69c1ed4d8d8896 0x188c6ac4d8f8696 0x1341204d918bca 0xcea6c9c3810706) (w 0x318a6cac2f318c6 0x4340ec4c63986e 0x182c4854d978212 0x366e27486649b33))) (q (q (w 0x61c0c180730af5 0x31562548c549b3b 0xab43468a971b25 0xa5a6c9c3a50c2a) (w 0x18fa6cfc393065e 0x35c2834da185e2 0x27d42a14da381be 0x369e03f81949b4b)) (q (w 0x24746d4c1af107d 0x36b62d48a5e9b57 0x756322864f03a9 0xe741d28d111191) (w 0x1ab447086a51256 0x36c62b287369b5f 0xcaa5c9c35b1725 0x1c8417088730186)))) (q (q (q (w 0x309a061c3d919ae 0x335c06182d50602 0xf661d58a6a8187 0x23241288d911929) (w 0x29ae343839d074a 0xf7a60ac2511829 0x9ec64a4cd79b52 0x9442f28d071b22)) (q (w 0x190c5868d0e9b67 0x36de17a8b5c9b6b 0x1ce26dccda9160d 0x17aa6ddc5670aca) (w 0x339c5ea4dbd88a2 0x2b9c4d6889d184e 0x339e68e8b0d05e2 0x24946dfc603120d))) (q (q (w 0x2c926e1c6a91b83 0x159c6d84b258a46 0x117432687369b63 0x36c42c586910d1e) (w 0x23dc3778da9164a 0x37161d2891d123e 0x37146e3c60b120d 0x370c49486af0c1e)) (q (w 0x1c8c3948a290ee2 0x1cd43bd868707a6 0x36e46e1cdad03ee 0x30a6dcc8c9123a) (w 0x22bc50f8d0f0c8a 0x17b40fc820d0d1a 0x17946c882971252 0x163c6d982510d52))))) (q (q (q (q (w 0x1c1c34383d31246 0xdf46d681f70efa 0x371c44940c39b72 0x1c8c51480c30e0f) (w 0x11746d4858a8187 0x148c6d887370d16 0x247c47b86750a3a 0x27126e2c929123a)) (q (w 0x18f445782d503f6 0x37143218d0f1b6a 0x2494354892906b2 0x21cc3bd86870c0a) (w 0x262c3918a290e42 0x224c39487710e4a 0x1aec6dc858f14d6 0x7dc3be891f075e))) (q (q (w 0x30c1d588671b5a 0x844085833e8187 0x1fec53489e503f7 0x1ea41a48357115e) (w 0xec41d7881d0d76 0xd0c1ee839d0756 0x36a4433891f19ae 0x248c48e8db90186)) (q (w 0x30e6d681f70efa 0x24946d982a91125 0x1a445928db086af 0x9442f285ed0dde) (w 0x163c48f88f71126 0x36b40fb87350ef6 0x148c2e546ef9252 0x7541aa8af30ce6)))) (q (q (q (w 0x1bbc15282a317fa 0x1cb43bf8867123e 0x1c8c5148dad03ee 0x1ca43b887251316) (w 0x36a435489290c1e 0x1a1c0618357123a 0x7566e188c90b1e 0x36bc1d58bfd1125)) (q (w 0x370c464835703aa 0x1a1c2c78867123e 0xa846d681f70e5a 0xc0c6c941d58186) (w 0x2eb46d483db0616 0x1aa448e89250552 0xe9437d8867123e 0x17142fd8d028617))) (q (q (w 0xd0c50f820d188e 0x224c48e8da907b6 0xa841e989230b1e 0x30c0ea830b074a) (w 0x1bbe6d681f70efa 0x1bbc5fe8dab17ed 0x219c48f830b1252 0x36b40fb872d0efa)) (q (w 0x287a185c1d50186 0x36bc14b83db041a 0x2fdc5fe889304a2 0x1aa448e89291b52) (w 0x75418588c906ae 0x248c2c78867123e 0x7dc396868707a6 0x30e06182a11b5a)))))) (q (q (q (q (q (w 0x7f20eac62d0cb1 0x357450f430b8436 0xf4c6d483db0686 0x336c2fd89e486af) (w 0xf3a377cc47041a 0xba41ca46fb8ba2 0x1a946e0473582aa 0x7f2061c0c31256)) (q (w 0x1e94671477f803e 0x1ab46e048938b82 0x1aea061c0c311c2 0x3542681c34f068e) (w 0xbc61b4d51849e 0x1e942fd8c470672 0x171467182350472 0x27923d2c767041a))) (q (q (w 0x12943184d9382aa 0x36b607881929b57 0x20725f8ca9f17e1 0x157c2b4891b1786) (w 0x36e63488db58ab2 0x28726e0c20f13c9 0x32443194a1d8122 0x370e35c8dba9923)) (q (w 0x1d344838b2507f1 0x157c2b38565095e 0x18c4319868f0196 0x247c47b89271a1e) (w 0x1a94495891d0186 0x1012061c6a91252 0x2dd45898c03082e 0x157c6da891b13ca)))) (q (q (q (w 0x21fc31e86430d1e 0x339411f838105aa 0x24744908a450bc6 0x24ac35688e1074a) (w 0x32e6df89250d4a 0x2fc42e08db51b81 0x17b4311861d0d22 0x23841d2891d0196)) (q (w 0x2494352892b0d5a 0x1c4c52f80cb9b7e 0x2c1c3918a290e42 0x24746d486a51256) (w 0x36fc49286ad11c2 0x24862ca8a5e8c3b 0x28a43b880c30c3a 0x1c8439187290f86))) (q (q (w 0x1a9449583a5160e 0x1ab4470891d1b52 0x2d8230ecdbf124a 0x36e44f24b6188a2) (w 0x17b4391802d1452 0xf5c5f882970536 0x29ac6c885e5143e 0x24ac354892119ce)) (q (w 0x238448e8da90d4a 0x9446df89250d5a 0x2521ebc61d1192 0x26ac2e1805f005e) (w 0x27146a680c29243 0x21cc3e18a290ee2 0x335c39087230e52 0x7e410688af143e))))) (q (q (q (q (w 0x24746d486a91252 0x232412886ad11c2 0x36fc49283d70c3a 0x188c49085e8915f) (w 0x22bc14b8627058e 0x9446df89250b2e 0x22be1eb861d1192 0x17b4490cb7b0e45)) (q (w 0x22bc53585e507ba 0x232412883d71a1e 0x24ac48e8da90c3a 0x24a435688e10d4a) (w 0xf5e6df89250d52 0x1f0c51487710185 0x30e39087230e52 0xa721ebc3d70e0d))) (q (q (w 0x28a4065461d8416 0x165439087230e26 0xd5c1738a1e8197 0x1bec43480cb07b6) (w 0x1aa452f859519c2 0x1a9449588c9074a 0x1ab4470891d1b52 0x1872065cdbf124a)) (q (w 0xe94061461d9a9e 0x1a9449586ad11c2 0x311c06b86ee90d3 0xd0c50f8a5f06ae) (w 0xa84354886907b6 0x1a9449583a507ae 0x1ab4470891d1b52 0x23240658dbf124a)))) (q (q (q (w 0x36dc4f240cb8e0e 0x297c2ca8bf1199a 0x94414b829b005a 0x1c1c06583d70542) (w 0xa843778a5e86af 0xd0c50f8a6907ae 0x30c5c987fb07b6 0x24740658da906ae)) (q (w 0x1aa449486ad11c2 0x30e3838dbf124a 0xa840618daf0e0d 0x30e6df892507ae) (w 0x3252065c2d513b9 0x155a1abc3e507d2 0x53435843d78bc2 0x1c1e1018cfe8ddf))) (q (q (w 0x1bac5cd47fb8b2a 0x12be25786368dd7 0x131a434c5f51b19 0x3342457c64110fe) (w 0xa7248eca29148e 0x36c40f14a1f80f2 0x2dee4fc819894d7 0xa625cdc1010d61)) (q (w 0x10943974cd1847e 0x11c26e80bb0032 0x16242c5868f08be 0x5c40b781950326) (w 0x1b6c35f87710f6e 0x15a41c1871b0e26 0xf7a023c3a90286 0x2a1205dc49913d6))))))) (q (q (q (q (q (q (w 0x9d40c1416f8c86 0x117e03c8cd084eb 0x1ad224cc4d30ca9 0x35fc1c044d38de6) (w 0x1c843898aaa8cab 0x1bbe0a486ee8db7 0x1a3a4f5c0fd1735 0x126431b4a858abe)) (q (w 0x12663d181f70c66 0x78c0fb86490c65 0x152c2f547a38ef6 0x22404286b68a97) (w 0x334606f82f69737 0x20fa24cc77d0931 0x54448e4cd79b02 0x16546534ce78abe))) (q (q (w 0x5445068ce699ff 0x9b413b85e899cf 0x33c624e8cf09a1f 0x33726a6c0710165) (w 0x83462383390bf6 0x35fe304892299bb 0x2d226c6c10713c9 0xfc09d4b498472)) (q (w 0x36be07481869b53 0x36d618883170671 0x274a6dbc1ff0cb1 0x19144174db986be) (w 0xd341ed4dbf9056 0x37161a688129b83 0x24e2382c70505c1 0x19d26e3c9710abe)))) (q (q (q (w 0x1e9c1ed8dc98d12 0xee41de87809b97 0x373e24889169b9b 0x245a6e8c4a90c69) (w 0x182c0204dd38102 0x375e03c89e09bab 0x373a6ecc60b122d 0x373e2c4858b0a2a)) (q (w 0xf426edc1f91355 0x37761ca839b04de 0x600086d502a5 0x206a0a9c6011051) (w 0x377e02086d58c16 0x6526f0c2870329 0x327c0204de392f6 0xfb41f884fc993f))) (q (q (w 0x379e12880409bcb 0xa146f4c29d0081 0xa16150807903f2 0x31e0e980c70e09) (w 0x1020e9cb4f0081 0xabc1ef4705852e 0x37b630480409bd7 0x2c5e0828b17166d)) (q (w 0x1ace39081050d65 0x27826f7c60912c9 0x17f42f44df180fe 0x37ce1d8881a8bfb) (w 0x206c3038595104d 0x37de0698a529beb 0xe6a6fcccb90081 0x30ce12883971866))))) (q (q (q (q (w 0x209a6fdc47f0b19 0x94469f4dfd8b8a 0x37fe1888bc09a7f 0x1024289848d15e9) (w 0x380617183d08813 0x1f926f8c2a71be1 0x373e6e785890a2a 0x380e4168c7d177d)) (q (w 0x15a44b88c6d177d 0x1f826e7cdcf1c06 0x32ee65d87d7091e 0x2442701c595184d) (w 0x104702c60b0c12 0x2b860a28ae09c0f 0x242a704c6031285 0x17542e14e0b8c0e))) (q (q (w 0x157c24889089c1b 0x20d2707c5890b1a 0x181448949a7934e 0x2f9c3f84e118c16) (w 0x2acc3fa4be79522 0x3ec3f54a919522 0x31ea559c4f51b02 0x2340cb4e138496)) (q (w 0x28f60ff8a3c9c2b 0x4ea6b8c00b1ae1 0x158436b4e1781ae 0xb3c3dd4e1990ee) (w 0x15845704e1b8596 0x298e531895495c3 0x321270eca13175d 0x11442f44c8592aa)))) (q (q (q (w 0x38860eb83389c3f 0x1f663f3855f0fb1 0x25aa67bccf7109d 0x592711c8290762) (w 0xa0c1ee4e2580b6 0x25e44fb8721070a 0x38a60ca8e278dbe 0x2ffa715c2070cb1)) (q (w 0x389c4dd82870516 0x19c2713c3a502a2 0x23b2716c59f0b36 0xb5468d4e2f8d4a) (w 0x1a3c22e8b709c63 0x282c21d445d8d16 0x35361658d4c96e3 0x364a5b8cb7107bd))) (q (q (w 0x1c40c44d9382b2 0xc00281649c67 0x38de24480b69c6b 0x38e60b0815f10c9) (w 0x1eea71dc3d91b75 0x16544bb4e3d862a 0x38fe1ce827e92ef 0x612720c151114d)) (q (w 0xf2c7194e4380e6 0x11e406781469c8b 0x15bc0758184828f 0x392607481349c8f) (w 0x392e0ad815710c9 0x36ea710c1db1c41 0xef43dd4e4d97de 0x2cbe1b48b2e9c9f)))))) (q (q (q (q (q (w 0x346a728c4190b85 0x2ba729c35f05ce 0x17dc13f4e5580d6 0x62272bc0710496) (w 0x145433b4147828e 0xbac1ca4e59869a 0x245c28a8c1a9cb7 0x18244234c1b922a)) (q (w 0x323a069c84b01a6 0x20b2647c3bd0772 0xd3448b4dc59b8a 0xd346864e5d915a) (w 0x343c14e5f8f02 0x1de2730c00b000e 0x398e0058007001a 0x21e44a788ff1401))) (q (q (w 0xf3413c81849403 0xdd61ba813c9ccb 0x1bfc561840d0955 0x15042a2855b0aba) (w 0x68c40b440d8952 0x2f1c0c785408957 0x180c47646ff8952 0x9b61368d709587)) (q (w 0x22ba733c1430329 0x1f1a734c7bb001a 0x22ba3e3c1a3035a 0x137c29c4e6b8f76) (w 0x1f1c0db87c89cdb 0x231c0468836836f 0x39be30188d48f8f 0x102738c1a315f9)))) (q (q (q (w 0x180c3bc4e739c22 0x1dcc30087789ceb 0x176c2018d708c03 0x182c6ba44039a3e) (w 0x67e0cf88208bb7 0x23b270cc1a31c31 0x1fd273bc803037e 0x1faa73cc1af0352)) (q (w 0x39aa73dc1af037e 0x21b2735c00d1a3e 0x39f6006800b000e 0x245a731c9511cc5) (w 0x39f273fc7f90a4e 0x149c46c49319262 0x1f9429387c49cfb 0x16242c58e7f0922))) (q (q (w 0x2fac13887029d03 0x3a162af89189d07 0x2026404852712e1 0x246273ece7d0fe5) (w 0x31b2743c81b0ad2 0x3a262c685890abe 0x3a2e4b585691051 0x3a36740855f1011)) (q (w 0x3a3e16482d11cc5 0x1faa746ce8d1d11 0x1f12748c1ad037a 0x3a4674887c90352) (w 0x6ce40181b31051 0x1b5e2af86d71309 0xfaa749c6ad1c21 0x28ba74ac1c70592))))) (q (q (q (q (w 0xf0c4984e978d5a 0x1b5c4844e99878a 0x284c4c246d7918e 0xac5664e9b978e) (w 0x25842af83f49d3b 0x24cc4b2887511fa 0x3a864ca8b589d3f 0x1f6449d8cc11c1d)) (q (w 0x1b5a3ecce811d1a 0x3a5236bc9191cfe 0x100429d4e0f878a 0x44408981dc8a77) (w 0x2e861e28ba09d03 0x3a3648a84910fc5 0x348a715c1ed1c55 0x2422691c00b000e))) (q (q (w 0x64c04687c702a2 0x352c28547c7832e 0x71c0c34d4b8a0e 0xcc2808ad29d2b) (w 0x2b4e0a288ca8a03 0xea44f14ea3902a 0x1dca753c5691d4b 0x261440f4ea98c12)) (q (w 0x5645684eab95fa 0x8d42e04ad18492 0x3982757c2071d5b 0x228c3f74e61904a) (w 0xfaa758c4010896 0x2492759c3b7038a 0x10d275ac8030a2e 0xee439a44358b46)))) (q (q (q (w 0x287615c8a1c8e6b 0x3a3a559c3251565 0x35c68c4e8f859a 0x2e5e1718b969a33) (w 0x395a631c00518c5 0x16745b742cb8596 0x1bae2ce86ea96df 0x11a6f8c1ab1be1)) (q (w 0x165431d40478346 0x351e06a8d469caf 0x2b82165c3bd0595 0x6e459d4ae18346) (w 0x3ac65ba8eb09677 0x2f1260dcc1b1231 0x35c25e2cb7f005e 0x9841c0427184e2))) (q (q (w 0xed41d98d0c9d6f 0x3aee1e1893e9d73 0x341a75ecde511ed 0xbbc0ed4ebf84f6) (w 0x3b0e1068ce29d83 0x232646485151199 0x25cc4af86071225 0xed41288d0692bf)) (q (w 0x382e70589409d8b 0x36fa763c6071231 0x3b26348868d0ad2 0x3b2e04086070fbd) (w 0x6dc3ed819f1085 0x252428a892a833f 0x23645d488cc836f 0x1dc40cb8cde9257)))))))))) (q (q (q (w 0x2ea63d887af0dce 0x24ca66fc0811229 0x32fc4104ecd8abe 0x3b4640489489d9f) (w 0x15326dbc1ed1b6d 0x50c1c14ed3897e 0x337276bc3a91dab 0x1b5a76cc363057a)) (q (w 0x2c72639cc730c06 0x260c49a8cbb02a2 0x28bc63988d51286 0x34162b18d0498e7) (w 0x102763cec712c9 0x14544a14edb9d26 0x236276ec969124a 0xbbc6ad48c99192))) (q (q (w 0x28dc06a81d89dbf 0x6b456a4ee1872a 0xf941f48d1095ab 0x9446ac83ea87cb) (w 0x165c35686a71d8a 0x35c21f2cedb07ca 0xf846884ec58486 0xf9676d83e507ce)) (q (w 0xe5451b80d51c41 0xecc1da8d729dc7 0x22746a281ff1dc6 0xd7435382f1135a) (w 0x3b6c1f286a705e2 0x6bb 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1116972981198831736),(16,846849518089030855946956030024),(32,1425454),(35,2535548817783202240660741470543901),(51,61057026490673648194666635),(59,111611974123661),(65,9664061455),(71,1582191371073917348503010435743750),(93,279803768724115271212572344337),(97,1753174),(98,846853145309220565352855535686),(99,282270278373146871828672757766),(101,443220316574990212290379595807),(103,8117414157133615882380),(105,7650795550),(115,64383048328715367900954771),(119,121508719665298),(163,39216688545572550453213186462837874828),(165,14564114486),(169,131951865159708),(177,102265051635847),(179,119859250954395),(180,7822338331537795268742),(183,1693488165703065656),(191,26599578080260235488075790),(207,10470162465),(217,8855139800492855271457),(218,11806208973588706598929),(219,1135024762164027481),(230,80273610948643),(233,792727003308638254),(234,6863017558368784269427),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(244,99515601338502),(251,23757373539),(253,1040432681274515591),(254,10847144907794660253702),(265,8523413684433464967302),(266,69519986937908557633470598),(267,1035927981128999046),(274,16617053857906804222971016431100248073),(275,70124486732194071539032209),(286,14905428604010761609222),(288,1342097980676988938),(290,4929100957977402469016370397888576),(294,136353804386393),(299,1062973769357050028),(305,212523165492200682788326650029407069528578917757329434),(308,127008761258150),(309,560806112327559904653583697038207839625245),(310,1026919682966642856),(312,1067478468093370536),(314,56826044448500371395133588),(318,1121524412602171542),(322,3288653839),(346,2271877479334687806636249575604240),(357,1085470326144606353),(366,29319845722928921511723030),(367,282280554095039643588122443794),(368,11289920815357093109778),(379,837769598330101906),(380,1089973376620331187),(381,1089971177462849682),(382,1089973376486105234),(383,1089973376620322962),(387,1715924790516842528),(388,819708462857895969),(389,10847144909444330348550),(398,1044962120432017583),(414,828762947891413043),(425,11806208973589042167833),(427,869297544165146785),(430,1117019164378620087),(434,869296444452053046),(435,6442835983),(442,41210449345230768672792641907717226632),(443,29319845736440270149992480),(444,3449203),(451,1094504467327066330),(456,6899906541816393212043),(487,1044962122311000233),(491,1022437526030606490),(492,123617277192009961460531234),(506,156546838408199490898281799097936335093792),(507,37783211944482009621430304),(508,14794739153262386675778),(513,981883686357368970),(516,3579060206902842753046),(518,258939178936375123683495602908291778752929865773694982),(520,12027736546106405347334),(538,1094502817254269082),(540,1094495120404390089),(541,11437373169657520111647),(546,4464548965583463874585),(547,1292566082363932698),(548,1486230763086635018),(558,63140865388219903148654454255768895554),(559,792729752825061391),(565,15168282794),(585,79172421288017),(588,1010270902270517682980363075634),(597,7084252339176946802719),(598,1121523315976626377),(599,7505328435577908255056601729613842),(600,12470512451469814947858),(601,12470512453668838203410),(612,599229175598864247485581377675),(617,10884029392041627942946),(620,132503365976118),(625,1135041812513841332),(629,309521584070535900715809177632),(632,1085497817962438868),(640,14564253847),(648,122408203798455938494070850),(652,963853889651286094),(661,1121521666105204940),(666,1121521666105114777),(669,1117012018358452376),(677,1017933926470336667),(693,2028478672963555933725056765018140),(694,9335079442422691332250),(699,1139536064882999453),(705,1040450275608019079),(706,1094507216106086601),(712,136355079839911),(713,118211795427475),(715,16242229475),(716,136355885326525),(729,13651113095330674655303),(731,10551803352778528759833),(733,684613670324084766),(740,299615645461891771489036132384),(741,13282160193960348811304),(747,1117020816129196200),(748,1117024664621220008),(749,98967590600751),(751,37783212025555599678210098),(760,1639371844329504812),(761,10588822941716789379103),(765,96768768655499),(766,112713499254954),(767,1135039063399170220),(768,1080990364205138054),(774,1819515828954578990),(780,931027628072796158036596424736),(782,828762948562706567),(803,13872496542212319518776),(808,13724918087124272185396),(809,2515308503280075497729613917339700),(810,94907170881825260075106343),(811,1139547611231568050),(812,8929061902373466046630),(814,869298643206905886),(818,1135043461982863572),(819,1117027414004367540),(820,9298262511619103187123),(821,1135043461982617780),(846,129754184671371),(847,134706416558269),(856,14351864145614343323654),(857,11843201539279130345503),(858,14315123789751604543522),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,3449143),(863,3514655),(864,3547451),(865,13651153631026661179442),(867,837768498281513018),(868,3481873),(872,3514649),(873,3547417),(874,10469367836),(875,41875712444604633398020031884451635222),(876,3416349),(877,11843327642267988451354),(878,3121439),(882,1116998272918749241),(883,3547423),(884,14499591230488700059682),(885,33853944681719847509622818),(886,14499591248083033849922),(887,117570471193471488694116358),(888,133606032556210),(889,3186983),(891,247603725590029681966163705866),(893,1085494518957334697),(894,3383599),(895,7018560508610361091499881717309471),(896,3186995),(897,133606502359242),(898,96768433111086),(899,1121523315976298665),(900,571996609764109550677930729494),(902,1292586425543950368),(904,3547447),(905,3383611),(906,2810171),(910,1711498158918041660),(911,80273610948675),(917,3547457),(918,3187043),(919,2028448957264014187361744988487686),(920,3187015),(921,14647165200672710262850),(922,102816485187731),(923,14942313105852063088706),(924,15052993570294320398402),(925,8929066404872709161106),(927,1017924578943811722),(928,56825896815999337094086801),(929,2711851),(930,3383631),(931,3481935),(933,3187027),(935,29319845686869884500394006),(937,3383639),(938,914334090999840907),(939,3449175),(940,3514711),(942,3383643),(943,2842911),(945,3514715),(947,1044962122311065775),(948,80273610948638),(952,3514721),(953,1035908187906162790),(955,1089951383434608754),(956,1080944184179867760),(959,10847144907794660253719),(960,819754099772031030),(961,702641815480746012),(964,1139544311555645621),(966,76171477315283916290687186),(967,15838961803),(968,3579064710499651502097),(969,3579060201952221806617),(970,15503081502),(971,13688047119174080364604),(972,3416435),(973,3039547),(977,67133518578307852587661242631723483170),(978,9150666051479267631279),(980,103366643654795),(981,1418702609883824188),(982,10551893412126692425745),(985,11585118278274758623261),(986,837771247530205330),(988,916177787583101432530488442964),(989,1026919683100868776),(993,3383667),(995,86446239720557494717898774),(998,63475173277808086433841299),(1004,871585959134110364018242494496),(1014,684627416971264024),(1015,8929215044004330766538),(1021,1121529913381609641),(1028,9298275989428407902297),(1031,11806208973589243494429),(1048,1035943925054292115),(1049,7969961829223145488518),(1058,1135022565288525917),(1064,777500098112323837167787278395),(1065,1562766664964194318),(1067,819735405792378934),(1069,837749804301860922),(1071,864771402066083904),(1072,12886081569),(1074,80273610948686),(1076,132505849667754),(1078,981864992377716826),(1080,80273610948704),(1081,3383607),(1083,86441553801710807428620317),(1085,133605831188693),(1087,133605831123122),(1089,8296213655892576140887563882840074),(1091,1135006073687965820),(1093,134702725243055),(1097,74962256293718159898493070),(1099,1441253589946695712),(1100,106115422855322),(1101,8929264583050610270409),(1102,1094477526137757862),(1103,1026942225773822109),(1105,1135039062661112010),(1106,37782916796576829731733536),(1111,8966135553199758000274),(1124,1117010367815032890),(1166,1032515441575152628765896966170),(1168,1445724207648178236),(1173,614074478373497843486298669088),(1176,981883686357368922),(1183,98967590600800),(1198,76171477310752275358351477),(1199,1966310),(1209,1884273),(1210,125359158403281),(1211,133606770761902),(1212,3383583),(1213,2629919),(1214,1445673074652561430),(1215,1117019161626460249),(1216,1292568831210160160),(1217,1117024659184681049),(1218,10551947470165694996502),(1219,1589806406348177440),(1220,1292568830941724704),(1221,3449209),(1222,36573843362462369216593952),(1223,133606233923782),(1224,1026940026482163865),(1225,3088737),(1226,133605831155925),(1227,36574286124865180886564896),(1228,12986944725439260139551),(1229,2892063),(1230,1589788262728384526),(1231,1135028616293875868),(1232,100617260548153),(1233,74962367014717751138255046),(1234,1589837196700614712),(1235,100059182391311),(1236,15839543339),(1237,102816082608270),(1239,103366643761179),(1240,11806425149669892284448),(1241,8855419025868775497821),(1242,8855139778499468304443),(1243,7121262966551994310710),(1244,1040450275608043655),(1245,10551947470165694996494),(1246,1040440377856114857),(1247,100059182276625),(1248,1044962120431952007),(1249,1094477525801844870),(1250,11437526296992653131814),(1251,1094498968695120022),(1252,1135043461982617785),(1253,11806479192865622130736),(1254,837771247731761298),(1255,118211527385238),(1256,126457864577158),(1257,65288783476248604570755208),(1258,132502896615563),(1259,10551974489564368805902),(1260,134704738697353),(1261,2629947),(1262,309514328670813196232205615135),(1263,9187564043226314105007),(1264,19647258394216945615552526),(1265,309521584070576447957808676896),(1266,963850593868234838),(1267,65289669010057027776749704),(1268,2892097),(1269,117570471175457090184601610),(1270,3121473),(1271,309521584070549411513952895005),(1272,707150362641645626),(1273,100059182276633),(1274,1562782060006162458),(1275,3416379),(1276,2580767),(1277,9003105606939157643476),(1278,29319845686888028321480733),(1279,1134987379708313724),(1280,594245071879327059109264850984),(1281,1094495120471548102),(1282,29319845722916825407553568),(1283,36574286156372784414244886),(1284,1445722008624758840),(1285,2629943),(1286,1414228693312036890),(1287,2810167),(1288,1292563883072208918),(1289,2810143),(1290,26599578080272879938953242),(1291,8929061901822569136274),(1292,2547999),(1293,52780920479773),(1294,96218878451851),(1295,96768768655375),(1296,1040432131183337622),(1297,990912328639144083),(1298,1117010367546597430),(1299,2892119),(1300,3416445),(1301,75263602133733207933354120),(1302,14315123807345938333762),(1303,1966110),(1304,16107700288),(1305,16309330098),(1306,846779546229497995),(1307,103366643826827),(1308,986407080079573139),(1309,824241204979908742),(1310,842273747444818089),(1311,129755929600175),(1312,1035946675981140168),(1313,18136064262251954405949466),(1314,133606502359210),(1315,3416411),(1316,2842967),(1317,133606166642866),(1318,9298280537558256320614),(1319,12765664863547799822362),(1320,1040432130981970062),(1321,1884190),(1322,1134992872366907451),(1323,12885426223),(1324,12886327360),(1325,19647110820264355939139598),(1326,1121523315238314134),(1327,15436791894),(1328,981870487116439579),(1329,15369650290),(1330,972895731307430035),(1331,100616656593031),(1332,842274297670213779),(1333,20771215915288153484462606280588328994),(1334,8338851670303486361755),(1335,138553096110173),(1336,72846304000435343800713352),(1337,13557538989),(1338,6494024117452704669832),(1339,3039553),(1340,37783211921949166198521888),(1341,3039543),(1342,102816753819802),(1343,37783396492999085485949016),(1344,19647258443769736931311642),(1345,1139544311555875029),(1346,14020088509750865256508),(1347,13872496542762679066649),(1348,1135043453391888414),(1349,1697920838911410258),(1350,35063091961344202671177750),(1351,977373487780929670),(1352,1116998270905163831),(1353,19647258443765338347929626),(1354,1040450275608289415),(1355,3121467),(1356,8966158076695654613196),(1357,124256223715467),(1358,15167873163),(1359,15167774859),(1360,139104396001450),(1361,896313094615187591),(1362,102816149790862),(1363,864757652734271518),(1364,103915594293390),(1365,11585073225236054728730),(1366,133055739748507),(1367,1134973634403524686),(1368,1693481561116835896),(1369,83568722632727),(1370,1094495120404332698),(1371,7084252354570109820987),(1372,8966104026351287001223),(1373,1026942225639637192),(1374,8412710711340798976150),(1375,8855301946026721869968),(1376,7084297404314104045593),(1377,131954280882240),(1378,11409399883),(1379,13872496542762007986201),(1380,8486326530506415587462),(1381,58337054090517623562469515),(1382,1094477526070509718),(1383,1094477526070542490),(1384,869297544030822539),(1385,8043618117555973234715),(1386,12987016787981636984849),(1387,1094495120471548054),(1388,8412683683694915035271),(1389,134156727500883),(1390,1094498968963555482),(1391,118211594494102),(1392,3579078226246335963158),(1393,120410617782426),(1394,10551929440923711389721),(1395,1094498968359362743),(1396,133056142303399),(1397,134702725243050),(1398,309504657042854804172140847118),(1399,16926990841650492131688462),(1400,11806479192865420607517),(1401,36574286084320138514333728),(1402,29319698144468883111936022),(1403,1292586425275514912),(1404,29319698112917294823981070),(1405,11806479192865622130720),(1406,10551803340134145040406),(1407,990912328638898323),(1408,68916704768357243251392650),(1409,12765709902292852490266),(1410,29319845736440270149648410),(1411,11806479192865622065184),(1412,1040449725516931207),(1413,139103389311181),(1414,1099011914909311159),(1415,29319845686869884500393998),(1416,8929070911221921120426),(1417,127008760782983),(1418,299616249518986732073845473305),(1419,26296202859679909463449626),(1420,16926990841650492131721238),(1421,26599578134303431016497166),(1422,29319698112917294823981078),(1423,1094477526070411403),(1424,1292583676697788442),(1425,1085494518957400233),(1426,12987052816778052313120),(1427,1873550777474809888),(1428,284744042757759830836367278102),(1429,55616491349509745386070151),(1430,119861063278730),(1431,65288746528717261354746001),(1432,1044962121573015718),(1433,309517654212968340240143351840),(1434,132504708571309),(1435,10551929453568162258970),(1436,824256049930616982),(1437,4612122915974116999197),(1438,118761685926023),(1439,309514329630174497402702397472),(1440,968374537145409671),(1441,1094478076094898349),(1442,950360688727310483),(1443,1121502422369616022),(1444,1040455771153162409),(1445,1121523315976364201),(1446,1121529913046130869),(1447,792729753094414482),(1448,1094502268303753416),(1449,1044962122311319752),(1450,1711502556964552764),(1451,1094478076094660755),(1452,9298276039463033012434),(1453,36574286156395326617550880),(1454,1094498968963268755),(1455,282280555275775397087943393298),(1456,126458535567499),(1457,11437373169657520209951),(1458,129757540466892),(1459,1697892797673570336),(1460,36573843362462369485094944),(1461,13873000950870357991512),(1462,130306826453197),(1463,33853944717761840547381292),(1464,215421213946507966182341214239),(1465,2271889873848535090615370251567138),(1466,132506319544525),(1467,8412701700842472407194),(1468,1094478076094898330),(1469,1418650926796947470),(1470,3039579),(1471,118211594018951),(1472,1139544311555596466),(1473,297140974714950986839901093940),(1474,12986944727638820380743),(1475,1139544311555612853),(1476,931039717331005828323848421448),(1477,53199119357155448965939336),(1478,120960977158283),(1479,1666456664415027250),(1480,120960977182859),(1481,11806461196059701379097),(1482,1121530463204868153),(1483,8966135536155247419546),(1484,8412701696994047139994),(1485,122406174417886809864421391),(1486,1085494518957662409),(1487,7121294492848293650486),(1488,8412584596254762442891),(1489,62871706699349633019265160),(1490,111832427540413526741770338),(1491,14020088512500852293692),(1492,13909241392326823297038),(1493,66499000698551131796357178),(1494,123616834470152191827386402),(1495,10551929453568162258958),(1496,4612122915974116933661),(1497,1026942225639629000),(1498,517249969341432039186687935647780430217282),(1499,1094493471136735379),(1500,136354006221005),(1501,940907276197746886020248076348),(1502,851282596369686674),(1503,12987052816778589241376),(1504,103366643802266),(1505,1094495670428213395),(1506,73148055835457595490033799),(1507,12618090910408166268950),(1508,12618090910408166268998),(1509,309521584070535900715876286496),(1510,16926990841650492131713038),(1511,37783211944479808718897181),(1512,37783211994024354570240032),(1513,1117024664621359281),(1514,116009685147786),(1515,133606166700245),(1516,1085478572616138894),(1517,601707171482019217629267410998),(1518,29319808829436374502596625),(1519,29319698112935438443741216),(1520,846779546028163211),(1521,63475320946320323218677814),(1522,8929066404873044705419),(1523,1116992773347090489),(1524,102816284008602),(1525,133606166577322),(1526,869290946491195534),(1527,123615100291544634567647238),(1528,124256626532491),(1529,96768768483467),(1530,132502896386187),(1531,11806479223652350337056),(1532,12214255663),(1533,114859759342597481028821024),(1534,117269494144196338226946082),(1535,37781330205425513064038426),(1536,792729752825897095),(1537,8523310101641565421703),(1538,122407096840658888262115334),(1539,122105197422654854925770786),(1540,102816485294234),(1541,15436529718),(1542,564566249888398855882576969866),(1543,13651153631026661310546),(1544,1040428282691272873),(1545,16107618358),(1546,1139531114798768285),(1547,103366643761299),(1548,114852565094406981989965883),(1549,931007081019916677213024084046),(1550,12987070831177367224400),(1551,12654903332112488210463),(1552,124807925784691),(1553,57128423418805974448898184),(1554,120960977551507),(1555,9298276039463032750258),(1556,10551947455322220896270),(1557,1121523865061097589),(1558,972895730300936330),(1559,114912589840528),(1560,73146875099735434166681735),(1561,76169411027715291604025498),(1562,9298023808193931911324),(1563,98416425255046),(1564,8966135548799832473746),(1565,1035946125889290374),(1566,1094498968963571890),(1567,1094498968963571893),(1568,73450582456316567458594962),(1569,120410617364573),(1570,69823878784448976383066262),(1571,1040432681274695830),(1572,788210208669253766),(1573,58337496812368794716569736),(1574,73147133372170714242826386),(1575,1040450824424702118),(1576,8523422700980582056135),(1577,544759813427198308464242081834),(1578,111829918476942290041921591),(1579,11437499272096421175334),(1580,128107534688406),(1581,1445686270402904102),(1582,1040450275608436886),(1583,118210788769881),(1584,96718677547955175890878481),(1585,1099011909875818634),(1586,1121528813870399654),(1587,9298140864396686942298),(1588,12617969311018801094687),(1589,62871706577752443885592712),(1590,1134986279256858705),(1591,102265051004955),(1592,1080966175620202523),(1593,5111781310923299290498048375128086),(1594,1966176),(1595,12987070831177165439005),(1596,131953609793590),(1597,132506319167658),(1598,702640713217220636),(1599,26296202859679909463449614),(1600,105557411618831),(1601,96218408665227),(1602,1089970077414260850),(1603,8412584591307564245127),(1604,68915892971992665942253714),(1605,68613661539609205741576364),(1606,8412526042313250930856),(1607,851283145185796126),(1608,1589834447854518322),(1609,85221816000646),(1610,846779546095444138),(1611,119860794843274),(1612,1876186),(1613,864790096045736000),(1614,124256693625002),(1615,824256598612434990),(1616,9298276039463032791218),(1617,36574286124867380446691360),(1618,1116998273120755879),(1619,1040455773099180166),(1620,133606166544550),(1621,133606233923750),(1622,102816753819818),(1623,101716571013289),(1624,76473487157030168680571050),(1625,995415378779332754),(1626,96218878623886),(1627,139103389049005),(1628,842269349196808334),(1629,131951059804241),(1630,1135026963334570077),(1631,9150287705671201398812),(1632,9150566928848098377817),(1633,8966153565944704819334),(1634,1135033558256771143),(1635,12986944725439192760337),(1636,37782510941183411468107802),(1637,1135040155125456974),(1638,1017933375103950986),(1639,124258371461295),(1640,950361788171845811),(1641,1040455770549117063),(1642,792729753027223687),(1643,963870386016665623),(1644,8486475169636828758150),(1645,96768768532615),(1646,1040432681274704047),(1647,1089933784066957327),(1648,132506319184045),(1649,9150666051479267508390),(1650,15839543435),(1651,8458542304514273450104985848602655),(1652,12987016787981905813536),(1653,65289410570967669760229521),(1654,65289410719586457463455889),(1655,96768768712870),(1656,1085492868750647441),(1657,990912328639144093),(1658,1117024664621359272),(1659,1135026959375114270),(1660,385054),(1661,133606166700233),(1662,614090803558139179633424572587),(1663,1094501717406695558),(1664,11806425149670160719904),(1665,123617129618052973334986786),(1666,114852565094406981922807837),(1667,1135039062660710570),(1668,564555066033151200969620537478),(1669,8412584591307564245134),(1670,1116991675178483832),(1671,13557440685),(1672,103366643810479),(1673,981870491076845706),(1674,792729752825946256),(1675,68915893012529460567990440),(1676,103366643605651),(1677,968375087236792473),(1678,76171477315281164759933111),(1679,124806650757288),(1680,8412557571359201657000),(1681,1026919682631073959),(1682,8412526040113757872262),(1683,9298249016208954138736),(1684,9150566931049000927325),(1685,819684821075894287),(1686,9150404784419448447030),(1687,8043694750228364476572),(1688,1099011914909573335),(1689,1094495120471548039),(1690,1012654900665982928595003260938),(1691,133056746537130),(1692,120410617634955),(1693,1085463728873414798),(1694,68915671624569631903293594),(1695,842269348726972551),(1696,1094478076094898346),(1697,842270998262898835),(1698,1094477526137757831),(1699,85222285762590),(1700,8412710711340798935190),(1701,9150553451042148909206),(1702,72845455256526777952116878),(1703,101167351849095),(1704,842270998598623371),(1705,824254950485901447),(1706,846779546565165203),(1707,1017916331868340363),(1708,1135039062660751530),(1709,968375087236792467),(1710,1040432681274720431),(1711,120406858768467),(1712,69823878640316744065187990),(1713,1040437628540108969),(1714,8080516174183870578843),(1715,1040437629345456297),(1716,11437499272096421175318),(1717,8375664084311025746090),(1718,1121521114201645228),(1719,846779546028318867),(1720,1026919682631098536),(1722,98967590600782),(1723,828762948898177171),(1724,981870484633411611),(1725,1292596872448065586),(1726,8892357580805304287377),(1727,126458199195695),(1728,963870386016215063),(1729,1035926881885814886),(1730,6862891406993494630427),(1731,79167052046361),(1732,12987052816778924785689),(1733,8966144560948835467414),(1734,64684283546847403920375894),(1735,11806208974138932191257),(1736,138553633153194),(1737,7896048723000072126550),(1738,1099011912090706067),(1739,968367938397724810),(1740,786479),(1741,1135043461982863577),(1742,5111707026057354508643886771110033),(1743,56826413437437686773571754),(1744,1099011913835569335),(1745,118761685672083),(1746,27808651491857247890653210),(1747,10551749296938616569873),(1748,65289410679054060817121425),(1749,1666447868389384290),(1750,1288112508703596570),(1751,66497856869815823421882521),(1752,122408351372412926619615298),(1753,1135039062660833455),(1754,103916131229862),(1755,8929061902373466005673),(1756,65288746582760457151651976),(1757,123315045737123898500644930),(1758,124259512172683),(1759,9298248970029465772060),(1760,11806461178467179749408),(1761,20771215915288153484462596383238602758),(1762,9150404801458388541468),(1763,9298276025712023183453),(1764,113643639274780257918885944),(1765,8357145076113027251948350610014240),(1766,6973711533059362496566),(1767,871585959133831136440144814112),(1768,13651113095329869389874),(1769,1116958680366063631),(1770,1425487),(1771,43221496398194943306489878),(1772,16643981359),(1773,102816082411559),(1774,76169411027718040785748122),(1775,11678220316),(1776,10551758312384275669018),(1777,1445673074652561422),(1778,188022327369750),(1779,12550758446),(1780,96768164479022),(1781,11806208971938969419793),(1782,1425511),(1783,138553901154351),(1784,2398346971400487747601),(1785,702630266581557309),(1786,133605897764892),(1787,1990686),(1788,842268248410013742),(1789,12986944725439192760335),(1790,8338820125312871612444),(1791,842272648134516890),(1792,623979815212884694359401136284),(1793,9298276039463368294578),(1794,1884207),(1795,1884334),(1796,16106913871),(1797,1884256),(1798,1121523314097201318),(1799,869295894763380881),(1800,1966127),(1801,132506319282349),(1802,10551893420373096783894),(1803,65288783467237556421288072),(1804,29319808829440772280672285),(1805,8892357563211104788625),(1806,12654858277971051143182),(1807,129757070311563),(1808,828762946549137542),(1809,9298239962829606625341),(1810,981870491076804751),(1811,37782289463144991374442527),(1812,160950341171321142648986877966),(1813,8929264565456276480169),(1814,206716307021912),(1815,139101106733120),(1816,968375087236587571),(1817,66497856833787026402918545),(1818,119857237680263),(1819,6493974569610130817105),(1820,986391133134307406),(1821,20771215915288153484462613428554760226),(1822,1103507265045233832),(1823,8707655931444491026493),(1824,6863008500583537827867),(1825,66498483964537087903039633),(1826,76472675437228434505547921),(1827,66196547657538609962229900),(1828,55617266144289887205113992),(1829,986374640459890766),(1830,170157800778040553344717702170278820536326),(1831,68915745429565823547408541),(1832,1044962121572728967),(1833,1094492919233421465),(1834,62870046285209169762017416),(1835,134156727935186),(1836,113643491624268673533354039),(1837,1094478076094881946),(1838,1116992768381034553),(1839,74960116241692341310070841),(1840,810742502202245148),(1841,1080962878159519856),(1842,41875144472763757057525538908229812372),(1843,10551803340134145040398),(1844,601707776203323071159241900200),(1845,73450656238788712510881960),(1846,1117012018962522312),(1847,131953878229050),(1848,10551974491763392094230),(1849,1966254),(1850,1080944184179867727),(1851,8855301930079440609313),(1852,864774697848676383),(1853,83569393803297),(1854,9150422813660022513722),(1855,1116976276981882958),(1856,1022435325195247754),(1857,133606166577325),(1858,1134960438653182030),(1859,1134992874514653262),(1860,106394769933672195751084064),(1861,9298239962829606887517),(1862,1089950282312065105),(1863,869293696008462448),(1864,83572548182049),(1865,1581103),(1866,66498041368780108440174737),(1867,1581086),(1868,8043649714780571410522),(1869,284753715345052498618726211606),(1870,8965959893569615552647),(1871,41875590779867241992729129962214899744),(1872,9298276039463033053394),(1873,8043618171433854951451),(1874,2535600816706162261670368614023197),(1875,309521584070576445756839034909),(1876,1035908187906162735),(1877,86446239585456102966550550),(1878,1040455770616176806),(1879,1040455771018895529),(1880,9298249008518950207693),(1881,7121285486749087408281),(1882,8855401009271242760281),(1883,11585046203638290464813),(1884,9150454359204419666040),(1885,7121294487350735511648),(1886,188030850195478),(1887,9298240007367478976682),(1888,842273747645841542),(1889,74962256293718160435437736),(1890,8412557569709665771688),(1891,16913318012),(1892,7707939644313202626611048220467260),(1893,1035907084434268175),(1894,8486484127351483146333),(1895,1116978479696125980),(1896,1135043455740772441),(1897,1094495670428688586),(1898,11584825526706189361181),(1899,11585118260681968443421),(1900,1040437629077020841),(1901,1581230),(1902,1117024663345430617),(1903,968376736571383955),(1904,6936818042713121415302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568446,get4 s2568446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x337417782e31911 0x367a1f2c20d0672 0xf9c1f08c8b0486 0xd743d285a107ca) (w 0x257a1aecedb0d5a 0x17b434e43e58d5a 0x35ce0ff85fa935b 0x31ca6cfc2f31ab5)) (q (w 0x154c18e841b021e 0x17fc1fd84750bb2 0x17c0c185e9033e 0x320c129805300b6) (w 0x3c41ae86a71c42 0xb0c15b83e91db2 0x1684644831307c6 0xce466e8c4701ae))) (q (q (w 0x1ab476d820d0f4a 0x180c693435d87ca 0x180c4b443e396b6 0x262c60d83e307d3) (w 0x32ec2c685c70ede 0x3a4412680c3063a 0xd740fd81130066 0x322417382c30d4e)) (q (w 0x337462380d70b42 0x3b6c10687a50672 0x1ab463a83e50d5a 0xd760ec8d06849b) (w 0x322a1f1c1111471 0x8347618297048e 0xf9c76d86ad07ca 0x1722126c24d06c6)))) (q (q (q (w 0x39ec41c436386b6 0x6f43e945c99cf2 0x28e622884c8837b 0x85617882151599) (w 0x2b2617781111591 0x28ea60dc1af1091 0x34747104c73821e 0xc1c5424c8b83ba)) (q (w 0x37c50b43078abe 0x123c46f4e798682 0xbbc3d481da9cf7 0x2451c4ed9872a) (w 0xe5417781d89db7 0x43c6c64ee3872e 0x3b960ac880a9b1b 0x154c252855905b9))) (q (q (w 0x6f43fa42dd8aae 0x3940e18134837b 0x61c1e4800c9dcf 0xf401f85771c8a) (w 0x12ac41c4e4581ca 0x145428380c28957 0x36343f64ee98a1a 0x94c6de4eeb81aa)) (q (w 0x31ce63987ec9ddb 0xe6a777c1c30305 0x1862778c25105de 0x1dd43b7872b1316) (w 0x186c30b898c8c33 0xdea30cc6190b1a 0x38840f281e90236 0x6bc405498d98e6))))) (q (q (q (q (w 0x1da2255c4ab0372 0x6bc41e4c73835e 0x15d42a84ef391be 0x23ac0d788469deb) (w 0x31ce639885e9def 0x4d277cc3c11dc5 0x2d72547c139151e 0x4c41bd4b5d85e6)) (q (w 0xd0407081ff0632 0xbcc2618d9f176e 0x6bc4264efb8222 0x3bfe20789149dfb) (w 0x132c1fe84df19b1 0xe5c63d8e0089bf 0x93412a8aa10736 0xa6a66ccb1f0b2e))) (q (q (w 0x16940058e070582 0x179454f8c7b0722 0x165c4af8cd904aa 0x181c4844391963e) (w 0x24469d4c7b9266 0x2b26564898c99b3 0xfd477c8561104d 0x248c4b085151d3e)) (q (w 0x1824305887511fa 0xe4412680411592 0x9440ed839a9c03 0xe447008f019de2) (w 0x3c0e1788be89c03 0x190c28a83071bdd 0x1046458c630186 0x3c0c10a8ac90d4a)))) (q (q (q (w 0x38041788395073a 0x8561c8895f049a 0x85449986091129 0x258210ac3911e02) (w 0xe465e384fb1dfe 0x37aa26fc4df1875 0x544206489586b2 0x181c463891510c6)) (q (w 0x3a7c5ee87de881b 0x294c081840d11a6 0x1d744c58e2d0722 0x3a243b5876f0ea6) (w 0xe4602280c30a2a 0x1b5c3738ecb032d 0x10367448a530eea 0x10344bf86071cfd))) (q (q (w 0xe4426f80f1021e 0x381c1298aa119b2 0x2410a895f0b2e 0x234c30388c68723) (w 0xa844d68690881b 0x137e2af8b3f074a 0x259236bc91911be 0x1b5c30388eb09be)) (q (w 0x137e744876d1452 0x2fc236bc2c11ae5 0x1fe24d6c2531b22 0x30c729897f0c0e) (w 0x103426f85150a4e 0x347c1298cd9049a 0x1b5c4ea86a5135a 0x8544af83911c0e)))))) (q (q (q (q (q (w 0x137e1d283068723 0x2fc64b2897f8c8a 0x7a40ed8aa1184d 0x27fa6b9c1dd03b2) (w 0x217c42d877712fe 0x2f242d6867092ff 0x1dac3b787531316 0x236c322855f0b12)) (q (w 0x37ae28a88d311ae 0x246466584df11bd 0x37ac28a84df8c0e 0x380610a824d0186) (w 0x14547008bf111d5 0x85412680c31bd6 0x3806303891497e3 0x1a945f88e8992c2))) (q (q (w 0xd0c5d24bf192be 0x262c33886750b56 0x16243b5876f0f86 0x235c46d855f0c8a) (w 0x30644b24ba591a6 0x1db451484df11d6 0x30660888ba50b12 0x157c26fc4df12c9)) (q (w 0x4441268ba51832 0x257c10a86a51d12 0x2fc41268391131a 0xaec2fb862a974b) (w 0x39f44e8835f0d8e 0x19141d28a789833 0x237c48c8e9f8abe 0x3a7c4b24ecb8686)))) (q (q (q (w 0x934765860711d6 0x28a45dd4e9f8686 0xf6c64287230576 0x27442af83a506be) (w 0x3a7c477896f100a 0x1424293895f049a 0x1a941a181110a1a 0x356c0ff85911832)) (q (w 0x3ba428480df1cf2 0x26340888ba50a1a 0xe4410a824d17e2 0x2b1a2c8c95f1c0e) (w 0x318c3f9864306b6 0x2b6c27b49d1820e 0x24ac33a85ad0c86 0x262c4e8833b0686))) (q (q (w 0x16243b5876f0ea6 0xbcc77d855f0186 0x230c469885b11b6 0x234e4af86a5049a) (w 0x23ac495c60711bd 0x1cac44b8d9493a3 0x162418387750c86 0x246444bc55f074a)) (q (w 0x234c6b989d10c0e 0x164435282150722 0x2b6e1268e0712be 0x274456d889712c9) (w 0x257c352824d1ae6 0xe44703859111a6 0x3bec4c64215842a 0x30c28a8214912f))))) (q (q (q (q (w 0xe447038591112e 0x7fc14b4215849a 0x85463d43918582 0x19400484c8842b) (w 0x16465f08ee28993 0x234e7788a391e01 0x28e65b08f011591 0x132677184c9072d)) (q (w 0xfdc2ac88310aa1 0x18244b048318c8a 0x37bc0208ea91062 0x104264839d1db6) (w 0x93451c821511a6 0x14546bf44c9842a 0x20c45b08ac89063 0x93410a84c90082))) (q (q (w 0x3c041288dbc8993 0x1a9410a85970992 0x11443f644c992be 0x149c7748557021e) (w 0x143428a80c307c6 0x17b42ac8bd09063 0x2d12469c5e30aa6 0x181c4328a3981be)) (q (w 0x7dc5458b8895b7 0x107c6d8877b0f0a 0x25343b984bd080a 0x129456d88fd1296) (w 0xe944f186450c1e 0x2f2c1a18c43081a 0x114420683a513c6 0x3a245ba864511a6)))) (q (q (q (w 0x132476389d10b2e 0x1326126895f042a 0x30c1f18eed1319 0x381c264850d0a2a) (w 0x1a942cb8215049a 0x2c7c64544c992be 0x13142288d7291a7 0x13244af85510aa6)) (q (w 0x16646d04a8b842a 0xbc44698395098a 0x234e1508b068b33 0x2b6e2d684851221) (w 0x2b6c44b84fb14bd 0xcec6fb80f1032e 0x190c27686711392 0x11446b982f30c7e))) (q (q (w 0x1dbc37387531316 0x15642c487750ed6 0x8542ab895f049a 0x1fd2418c2151062) (w 0x17b41af8691074a 0x347c31c85e90676 0x3e44ea89ad04a6 0x13dc2068df7198a)) (q (w 0x1dac3b687531452 0x145416e858901e2 0x151c6b980c30dae 0x20c425284c5097e) (w 0x2a2c2ac85991c0e 0x854264895f049a 0x21b210ac95f0d4a 0x15a440b44c992fe))))))) (q (q (q (q (q (q (w 0x3334564459991e6 0x12a466446d7953a 0x1ddc4ff89e51063 0xfd4491486d90da) (w 0x21d447e893312c2 0x24ea44bc6090c16 0x17b41ce85431d92 0x17ac2f28c170886)) (q (w 0x28a444b804104a2 0x16243b5876d0eba 0x5044368155197a 0x30a2436c597153a) (w 0x94414d897900f2 0x20fc02082a104d6 0x247c40e860913de 0x248c493886711ee))) (q (q (w 0x148c48d8d9311c2 0x1b5c43681b70a2a 0x9ae10a8597049a 0x15a436bc51513c5) (w 0x27fc42f89e50762 0x57c3c1898d0eee 0x93454e826b02ba 0x852135c597042a)) (q (w 0x23ca41fc597153a 0xb7a418c8ef1062 0xe0c1c2835904b6 0x1dd439586c107b6) (w 0x16244f1859f0c9e 0x2cfc1d2855f060e 0x5046f5883109be 0xc9463d80c30172)))) (q (q (q (w 0x934135883f0992 0x37406a8c3b042a 0x934135883f0992 0x3740b544c9842a) (w 0x14542938eeb1dd2 0x9ac10a883f0992 0x1dcc30388648993 0x205c2cc8ea489bf)) (q (w 0x1dce46188ef11e6 0x206a418c3b1179d 0x20c441fc8270c0e 0xb7c12d83849063) (w 0x1dd41ac80470d82 0x240443e884b11ae 0xec463b8bb11676 0x167c6df864f0c8a))) (q (q (w 0x55c3b98ec71062 0x2a740a084df0172 0x7642a542df8b2e 0x30c77583e31dd2) (w 0xb7c28685150a4e 0xc9413584c9153a 0x9ae2cb8215049a 0x9aa16fc2a1169d)) (q (w 0x1902135c95f0d4a 0x2f621acc0db01ba 0x1326031805b00c2 0x18aa26fc4e71481) (w 0xaec2fb89970912 0x7fc1fe8d1f0bae 0x190c1a1831b1392 0x18fc19d83411dd2))))) (q (q (q (q (w 0x36c06a80dd06b2 0x381c35284c91ae6 0x8564af821504d6 0x9ae0e081bf0f89) (w 0x3bda2a5c87b0af5 0x167e12682151256 0x8542cf81af14a5 0x2cc01f8d7c842b)) (q (w 0x1ac0488a751c8e 0x339a2cfc2c719b2 0x35122ebc9f7074a 0x8c476245f79a3a) (w 0x2f123b9c29d053e 0x93c1cd47c5800a 0xbcc26186409063 0x11340b0855290cf))) (q (q (w 0x225e2608a2290db 0x18c248dcb491c55 0x1e6c31b491f94ee 0x2acc66b479b9556) (w 0xd760f3835c9257 0x25fe0eb81e519c5 0x26361d8864514f1 0x280a1aec1dd06b9)) (q (w 0x190c53c49e598a2 0x2a2e0fc8c5694ef 0x1422548ca911151 0x1502559c02f0056) (w 0x2043f34ac982a2 0x1ffc6c3884295b7 0x3bcc4854b1f9d22 0x21040d788e2967f)))) (q (q (q (w 0x1fd40ce8838968b 0x69c3f4419d902e 0x363c07b897c974b 0xfec1fe857a9777) (w 0x1ffc0dd87da978b 0x2d1449641bb84d6 0x165423a854a84d7 0x283431f454b870e)) (q (w 0x1f0427084ed0d82 0x17b423a86910af6 0x1c343d64a0d8ab2 0x27d45644b458922) (w 0x11a42f449f582a2 0x27d42bd8a0d047e 0x274425284e1074a 0x37dc0a8854b1482))) (q (q (w 0x24ca4facbc50ab2 0x27d448486070a96 0x181c4b249338d5a 0x24cc4fac9190a96) (w 0x24cc2a5895e9267 0x24d430189089267 0x1ed606b87b4941b 0x339a520c36d1a35)) (q (w 0x180c4b54bcf93ee 0x2e925ecc91917a3 0x175c5934ba58342 0x237c41e8b3f0baf) (w 0x175a593c5591216 0x181c7058a531dee 0x14342ac8b2713a2 0x175e2a5893318f6)))))) (q (q (q (q (q (w 0x24ce484848f1269 0x27d42eb854b07c9 0x175e20a8ad887cb 0x12ac4728a1b1041) (w 0x30e406b864093eb 0xb1c14e4a1b8a0e 0x28465088192964f 0x2f860728109026d)) (q (w 0xe1a5f8c6a512bd 0x1a5e1f283878d2e 0xf9260cc3550d69 0x31ca1f2c69717e2) (w 0x6f447246978122 0x27344e941bb8376 0x26d447641bd85ee 0x2fc6623895e936b))) (q (q (w 0x310e487860312a1 0x202a628c48f1ced 0x6745d287eb0362 0x6c66f98918833b) (w 0x2e9617582430f75 0xe52662ccdb0b05 0x30025d2c397174a 0x7645a74c01841e)) (q (w 0x2b3266bc15902aa 0x762673c2110226 0x35045bc806102aa 0x23340d788369ab7) (w 0x5540ee4d7d9186 0x361e20c89c09aff 0x17126c7c2031c19 0x35fa6c9c419041e)))) (q (q (q (w 0x5544324d7f82b2 0xdc47594dbd82b2 0xf942a5840c9bd7 0xa841ce8c9487cb) (w 0x11a451f4df387b6 0x138426f4e0d88ea 0x2f142a58e0d0af6 0xf962a58e0707ca)) (q (w 0xf7a26fc2531d01 0x6e44a1454b9be6 0x3bf44a341b99052 0xc2618488b29be7) (w 0x1a944af838707c9 0x296c41e438787ca 0x1846a043e591be 0x332c48b4e0d96f2))) (q (q (w 0x341454b87b29997 0xe0c54b8ba68f67 0x120c23d8b0e952f 0x65423f858a961f) (w 0x1d943ae86e70ed6 0x762587cb0f0a86 0x34161a08b410222 0xd041a182d51501)) (q (w 0xa7a540c20d188e 0xbbc19a81db0056 0x354e0158d529cef 0x20d2748c29b0081) (w 0x102495cd811256 0x196c7344d81858a 0x284c27e465b93f6 0x22b463f883c93f7))))) (q (q (q (q (w 0xb410b4e69920e 0x64c4c28d84842f 0x3a7e04081969b0b 0x3a961288d2f0bd5) (w 0x6123e2c02b0f89 0x25ec57d4ea980d6 0x33740204ec59376 0xf6c1a182a11d93)) (q (w 0x33ba765c3dd1a02 0x378c0da4edb8572 0x44453241b58286 0x122c2ae858a94cb) (w 0x141c18a84e29bc7 0x34f218ac6a30676 0x8c46db44e382ba 0x3bce0d7884a9dd7))) (q (q (w 0x45e0018009022d 0x32626880c90e5d 0x134626d80bd0e5d 0x81c2e88369044d) (w 0x47405e8192844f 0xc5434240bd81e6 0x3ac67880ae862b 0x180c48a44db8242)) (q (w 0x25d409f472f92ce 0x1ab43974efb830a 0x4dc4ba80b69dfb 0x3bcc77e88ee9dff) (w 0x3bf6053818c9de7 0x17a2781c1410331 0x4bc05b4f0588e2 0x3bcc4a24f07830a)))) (q (q (q (w 0x3c261af8c849de7 0xf7c1ed821b07b1 0x3c362af853e9e17 0x350a5e3cbc711c5) (w 0x165c54d4d4385de 0x3c3e2cb8ccc9537 0x26aa788c11310bd 0x8544784f138056)) (q (w 0x82c17781d69e2b 0x239278bc33f0676 0xdac19d4f198a2e 0x3c7610685c49e37) (w 0x2a8278fc9fb0331 0x283c27d4f218b2e 0x3c9616080409e47 0x34223afc75f0a89))) (q (q (w 0x35a2684c00b000e 0x32b45884a199432 0x3ca616c88d49e4f 0x21de0a2875f10ed) (w 0x290a548cbe71521 0x35442f4a4385b2 0x3cae4d5804097cf 0x3cb62e481a711c9)) (q (w 0x36167558d851195 0x2d962f1846716c9 0x16fa5ddc1a71775 0x35c25a9cb530862) (w 0x397446f4eab848e 0x11243a182409e5f 0x151412e805108b2 0x1d8c1c483831592)))))))) (q (q (q (q (q (q (q (w 0x18dc3cf879d0d82 0x16544af405182a2 0x11262b1891c84bb 0x2d222cc1a715c9) (w 0x16223a1c0930072 0x3940c247638abe 0xed415b8c948f3b 0xbc20d4ae58486)) (q (w 0x3cc613d8a44992b 0x3042799c2771489 0xa5a756c2031d5a 0xbea10bc29b042e) (w 0xe5c1888f3581be 0x152e128854a9e6f 0x2dca79cc2511541 0x10c464a4b738446))) (q (q (w 0x152406e84c6992b 0x3444020454989c2 0xef41dc8c8c9e77 0x35a43378c549e7b) (w 0x1d94388810518d2 0x12a43b083790eae 0x143c28987388cdf 0xaac1578c189e7f)) (q (w 0x28b260cc3dd07b6 0x203a24ac495092e 0x2a6c3bc44978342 0x16441068c171a82) (w 0x398a407c2510416 0x7fc40783bb077e 0x398c18b833a901f 0x2a6e0ff89511a42)))) (q (q (q (w 0x25e40ca80791551 0xcec1a18af10e42 0x5041c588490342 0xed4476880f12d6) (w 0xed654d83bd1052 0x9bc1da8acf1a6d 0xed61068a9b04f6 0x203e1da820b0b21)) (q (w 0x1de40b081591d49 0x165c105880f01b6 0x2a6e1da8d41041a 0x34de0aa81590ef1) (w 0x90c1c982431535 0x9446aa4a9b876a 0x2a6c6908a350ef2 0x203c1da81ff12a2))) (q (q (w 0x165c6ab43b58416 0xed45668c47101f 0x32bc1398e62946b 0xed454dc317052e) (w 0x164251aca35049e 0x28d4001829f00b6 0x93251ac3b5049e 0x1eb25a3c3b5168e)) (q (w 0xf7c3908979135e 0xd0c14b8a9b0542 0x1f8442481ab1226 0xb8c1da87730126) (w 0xbbc3bc895117e2 0x9445a388ed146a 0x398a1dac3b50682 0xb4a3b9c35f06d2))))) (q (q (q (q (w 0x1eb62fd829f0122 0x16c3bc49af849e 0x28d61da829f1aa6 0x23b40d0897d07b9) (w 0x2d3c68482a10766 0x21241ce89511552 0x34dc02d88290282 0x28d40ff820b0ef2)) (q (w 0xed46a180f10736 0x21240d589e092fb 0xa8464487e111da 0xa5c73b80790122) (w 0x25f41718335053e 0x350c0788951073a 0x16c73b4951876a 0xe5c4bec335053e))) (q (q (w 0x9441da89510726 0x4440898778876b 0x28d61d28da492a3 0x2a6e46c834d1185) (w 0x2d1e47881a11059 0x22f44258ef3175d 0x24d40a888d497e3 0x936355824c9913)) (q (w 0x3b5a69bc4610dd5 0xb642db8d5393f2 0x35561608c108b6f 0x3ec27d8a0f1ad1) (w 0x50c5bd4d578a36 0x282c57d4b7b9dae 0x133c2594da59ad2 0x2e62259c4fb09fa)))) (q (q (q (w 0x54441589370896 0x39de24284fa899f 0xd34752c6a912d9 0x2e8e2338ba29e83) (w 0x1282675c1c319d5 0x146c1b14f438d4a 0xa6c11489aa86c7 0x42c6c64f4584a2)) (q (w 0x2446088f0e9b1b 0x3c3e7a28251057e 0x2f32712c0db1c49 0x2aea7a3c34b034e) (w 0x10f609a8139087a 0x60a55dc05f192d 0xd7c4984f4982aa 0x2ac77e4f4b86d2))) (q (q (w 0x3bf6075813a8157 0x3d361af82e30675 0x3d3e08289fb175d 0x267e2a9899f0aad) (w 0x203e19a82f1101d 0x17a433484010bfd 0x363c2ea85010d0a 0xcc40f58391101e)) (q (w 0x26ba280c05f049e 0xcd42c885fb04e6 0x16c01585010d52 0xaec3dd4501849a) (w 0xb8c1c882970b23 0x353c19a89aa8cd3 0x210a198c3311d82 0x1ffe2e487ff1e5a)))))) (q (q (q (q (q (w 0x2242407c3311ba9 0xcc440788919c0a 0xf744f68a84901f 0x170c2e68e72935f) (w 0xcc19a8331101e 0x2f1c47043319d82 0x119c78245cd91de 0x27b61278668901f)) (q (w 0xf72542ceb51285 0x17a25e3c8ed1c46 0x33dc4214ec1889e 0x93c280829e99ef) (w 0x93e3518331066a 0x93e12786a91ce5 0xcc665d84931285 0x124e0cd80ad10c1))) (q (q (w 0x14060b0815914dd 0x23ac4238df10fbd 0x32ee12885e491d7 0x3c1646a8603118d) (w 0x3d464b48603122d 0xd627a9c6050081 0x3c6c32d4f558b2a 0x169c06c8a391392)) (q (w 0x2c3457388af10fe 0x29f46b8465b85e2 0x3ec27d4f1b8456 0x354c57e4f578a2e) (w 0x93e127833e9aa7 0x309c2fb8e39172d 0x165410a4b9785e2 0x1aa45cb89171216)))) (q (q (q (w 0xef45a14f598d4a 0xd7c59d8d1f1036 0x299c6a28f5b8686 0x93446f8b971eb2) (w 0x241c28a86a51232 0x2e5e35489171216 0x299c6a28f5b0bed 0x299e48c824d11be)) (q (w 0x347c40d83bd1ab5 0x237c1a183691676 0xbc47014f59849a 0x7c42ca865a9c07) (w 0x2e5c53382151c06 0x242c48385150d4a 0x13da32dc6a9122e 0x1d4c6d08407094a))) (q (q (w 0x35d43908643137a 0xef41dc8b9315e6 0xbc410a8d5b073a 0xd6c59d881b037e) (w 0x241c28a865b0ff2 0x246435489171216 0x299e12688df0d4a 0xcc02085c31c09)) (q (w 0x8c411c8acd19b6 0x24225cbcd45040a 0x5040ae84a51992 0xdec18d8a7d1b42) (w 0x206c5338d45172e 0x1fe40df835b1676 0x242c48385150cb6 0x1a9448c824d11be))))) (q (q (q (q (w 0x22420dfc6a9122e 0x6fc1788ce71682 0x242425f8cf28cb7 0xe7422285590abe) (w 0xd6c59d881b1ab6 0x224612688df0a4e 0xd047ac85bd18bd 0x394c68d810f184e)) (q (w 0x196c10a88910ff2 0x242c48c8917037e 0x6fe35486a505e2 0x318c6ca8f1b0681) (w 0x2de4567826f05e2 0x2b3232dcda101ba 0x3a72448c0350066 0xd8c48b4a67805a))) (q (q (w 0x35d44de836b1222 0x2b3c5bc8a7d04de 0x1c844bc84590282 0x69c4d580411362) (w 0x44c3fc8907107a 0x22441788acd0216 0x244c5338d450686 0x257a1b1c24d11be)) (q (w 0xd8e0df83630422 0x2c32448c1bf12bd 0x92479849ab8b2a 0x3cc45a149b19c1a) (w 0x26ac18d8d250496 0x243c1b1822b1122 0x350c1378d189123 0x26f44d88864937b)))) (q (q (q (w 0xbc4448833b06c6 0xc7c7708aea9363 0xcec1b189b11aea 0x26ac10382f11122) (w 0xf7416f80409123 0x64c4bc87211a02 0x36f440d883d0342 0xbc46a1839b0282)) (q (w 0xb7e078824d11be 0x22460df889112bd 0x26ae51b8d1910c9 0x241c0d3851b15e5) (w 0x196c088883d0c86 0x93446f890f10ca 0x245c17889ab073a 0xda41b587f904aa))) (q (q (w 0xc5c16f826f1aea 0x22741a189ab073a 0xbc44898891159a 0x1bc20dfc363037e) (w 0x2b3c1378f1b1a3e 0x8ae18b822b05e2 0x21044058449109d 0x1c843918979032a)) (q (w 0x65422486de85bf 0x20e440b88e311e6 0x76216fc2df07b6 0x2de21b1cd411a32) (w 0xbc419d83410456 0xe361c68d648457 0x9a232dc1f11961 0x14542c446f1841e))))))) (q (q (q (q (q (q (w 0x93e12783389123 0x9c24d5c20506d6 0x3bd44fa42718b4a 0x1d6c37381989363) (w 0xb341b883ea8333 0x2bae0d78948937b 0x26f2586c11b1e59 0xb3c11349bd8392)) (q (w 0xb3e7068362844f 0x3ac21b1c3fb0bad 0x6b45a245d79616 0x1bde0e886f69677) (w 0x2dca0d0c1a10369 0xd446ab41b58b36 0xe3e1c7897c968b 0x167a064c3f10191))) (q (q (w 0x70c26d459f8386 0x25f60e78f0a89b7 0xd8a10ac66d0429 0x56c2cf436387fe) (w 0x167e4c0819487ff 0x34ca03fc07f054e 0xdbc00349818a66 0x2340204b7386e2)) (q (w 0x2e5e28a8ca296f3 0xeee1df83bb1a3d 0x20d2418c1611061 0x27a44484aa7954e) (w 0x20e442183db18bf 0x282e50589c498c7 0x287a658c2850875 0x32640054a1f8542)))) (q (q (q (w 0x35e456944038806 0x2b6e56d884e95a7 0x15a42a989f11029 0x2c3a4f8c53d0ab2) (w 0x1bec2014c99828a 0x214c2a0440399c2 0x66c0c3819c90a7 0x59c02a818c833b)) (q (w 0x39940c34cc982d6 0x4e40e4804299cf 0x5444634cf38276 0x1902680c83d1212) (w 0x2ce268cc4c305ea 0x16c0b54b398452 0x1400480949a37 0xc0e18180c69a4b))) (q (q (w 0x355e0cd818913e9 0x21326adcdf311e1 0x2a6c4534d95954e 0x23b41a689689537) (w 0x13a43354df39176 0x380e1a68afa89d3 0x2f82732c1091dcd 0x8c444e4e9d9322)) (q (w 0x38244ec1ff147a 0xec446d40e18212 0x61a51eca55102a 0x3a144844cc99992) (w 0x164616085909d0b 0x3ac648b860712c5 0x17aa599c3a51665 0x13f2138c5e304e2))))) (q (q (q (q (w 0x2882507c32d141e 0xb644b74ee185aa 0x3c2e1c28389074a 0x211e45c8105108d) (w 0x31462c48c510b0d 0x141a73dce7b11d9 0x7743204f1b8a66 0x141c2a88c3701aa)) (q (w 0x3b4c25f8b3d08a2 0x1eb612987ac9e5b 0x16242c6848d1b75 0x13412d86f69e63) (w 0x213237bc3830702 0x98a3f5c7eb06b6 0x34cc0614263884a 0x3d6e28685151eb3))) (q (q (w 0x3d222b5c4610ad5 0xe45c54f4981ca 0x1ece16c87b29ebb 0xc6609e8319026d) (w 0x38961cb8e250725 0x64a6bccd791d45 0xe8c46f4b219642 0x17c23c4ea39036)) (q (w 0x36c06881849ebf 0x39044584f6185fa 0x204c12688169c83 0x7ea7b1c35106b6) (w 0x11f44cc4f6586da 0x1dac370875709f6 0x98c2c4499992f2 0x1dac1ee83db0b16)))) (q (q (q (w 0x1b7c4bc86d90e42 0x2ad41c342638746 0x330e0028cc29ecf 0x9a27b1cf630fd1) (w 0x16542098cfb185a 0x21fc4ca88329ed3 0x376c4614833896e 0x2614195899580f2)) (q (w 0x376e373871113ae 0x1ec42c686170ced 0x22a45488ddb0eea 0x181402087f511e2) (w 0x3dac71788f29ed7 0x149c6ed87750ec6 0x3dc5868a9111e2 0x26edc7f51152))) (q (q (w 0xcac6b4801b0092 0x1c444eb8193017a 0x19d43d886e70da6 0x1a94479864518ee) (w 0x2c34293885d11ba 0x35a44ca40bd81ee 0x1b9c38889d70656 0x2f473d499581ee)) (q (w 0x376c4ca87750b1a 0x2a4445488f10a4e 0x39ea05ec7f5161a 0x2a1c32288f30d4a) (w 0x10a426849958f62 0xcac00d808518ef 0x275c0c9811f023a 0x265437386d30e22)))))) (q (q (q (q (q (w 0x239c2c6858908b6 0x2c34293885d11ba 0xa34195408581ee 0x1dd4373871113ae) (w 0x3dc05e8041010a 0x2a4445488f10fea 0x217c1298868810b 0x12d42608413080a)) (q (w 0x23a428385090b06 0x424086885e817b 0x1eae3d58384932b 0x2fa2548c4bf16fd) (w 0xee47274b7f9386 0x2f045f482511aaa 0x376e47489d114b2 0x3152717c3b31cb5))) (q (q (w 0x33ec2024e4f8c8a 0x11bc2a64e5b97ae 0x10e425f84a3185e 0x82c1068f148947) (w 0x2cdc03c88a9053a 0x16343ba86e715f2 0x237a617c8f10a2a 0x83445481051d3e)) (q (w 0x16343ba86e7053a 0x325418e4e7b8a2a 0x39ec03c8baf1152 0x16343ba86e709ea) (w 0x21844e884890a2a 0x239431286291072 0x32563e986a911e2 0x2a3273dcc0113a1)))) (q (q (q (w 0x23bc461864505b2 0x22a40828595154a 0x27445a9820d0b1e 0x20e4312829d03f2) (w 0x18a435288f311e2 0x2bfa546c4f50d52 0x17a25a9c4bd113e 0x2aec4e885c30526)) (q (w 0x18943108a8d16a6 0x33c44fa8e7b0836 0x127c27a862911d2 0x1a7442f4a8d992a) (w 0x18a473d8a8d1577 0x230a546cc950c42 0x2d4c47181511bb6 0x385a6edc14111d2))) (q (q (w 0xa5c4778085194a 0x3bc45f484ef0146 0x1544552825116fe 0x230c4cf84bd181a) (w 0x205c0a2814311c6 0x33c424f885f1bb6 0x30bc0a0849d11d2 0x3254546869d1072)) (q (w 0x18a431088e50d52 0x325473d84890d4a 0x21447740a38c52 0x30dc08888391496) (w 0x28840424a8d90be 0x396c06d883911de 0x23a454680bd188a 0x2f642f86a911ca))))) (q (q (q (q (w 0x19142de8ac1132d 0x1c0c54688ef0a16 0x274405e8c970bc6 0x217c2c984b90fea) (w 0x18a4244869d1cf6 0x1aa447888e50c42 0x28c47086a511e6 0x2f624e88e919e2)) (q (w 0x2aec0498aa315b1 0x149c3fa8aa38b26 0x23a4678849d017a 0x23c447286210c52) (w 0x2f605188e10d52 0x2aee31086290d39 0x2b062ac8aff0b31 0x55c62289951519))) (q (q (w 0x344446183a9102e 0x1db4514868f073a 0x217c2608ac10b16 0x23bc32289d11b0e) (w 0x23c447988e90946 0x28821d4c48911ca 0xb5416c88a90222 0x217c47786450c66)) (q (w 0x27443e18d870e06 0x163c2c588c30ed6 0x325c5b2855f147e 0x23c447983a911c6) (w 0x2f455d848911ca 0x189431086290d52 0x2f605188e10d4a 0x33c424e8aa30ffd)))) (q (q (q (w 0x28c47080bd10c2 0x2964310862911d2 0xec441340a3849a 0x12a463340bd92ca) (w 0x13da1d4c6370c66 0x2efc4a0449d8a2a 0x3482251c92312c6 0x168c19f83410472)) (q (w 0x21240d789428c43 0x2bec4bd89848c4b 0x248e0028c308c53 0xf7c1ed82a11c7d) (w 0x2a361af8e4892cb 0x1d413f84750311 0x37406c822a80eb 0x8ae1788ae7115e))) (q (q (w 0x2eda13fc6031035 0x20a2340cd9f0d02 0x2aee3548aa384fe 0x202a560cbe90081) (w 0x32f256cc141166e 0x3a42573c5590aa6 0x2afa154c2a10552 0xf4c4fa4abf83da)) (q (w 0xe747068a3c95ff 0x18c0308bea981b 0x2aec4168821042a 0x32f45c68c2f8006) (w 0x20a435288210ab2 0x11d43814b8d84fe 0x30bc2288553133e 0x20a441082150d4a))))))))) (q (q (q (q (q (q (q (q (w 0xc55d882d04fe 0xb9c72988ae985f 0x16547418b231cc2 0x85400484450fd2) (w 0xc55d882d1042 0x1a943568817181a 0x30bc5c6827f1052 0x35446da83d08fd3)) (q (w 0x1a9410689ed146e 0x208410a8ddf0d5a 0x20a40018abb105a 0x377a412c82504fe) (w 0x2b9c02d89ed94a2 0x2aec4168821042a 0x9fc41486a50006 0x141c5748e789647))) (q (q (w 0x30c2f5810f0a12 0x278c2868515197e 0x208455d882d1646 0x28f43f4882b105e) (w 0x1a943568817104a 0xe02591c27f1052 0xd0c36080c31c62 0x29e43e08515197e)) (q (w 0x184573868f13c6 0x205451e8b23047e 0x1fa44158dbf104a 0x20bc4108abb105a) (w 0x20a435688170d4a 0x17c4f647e984fe 0x208410a87e900ca 0x1fa60018abb105a)))) (q (q (q (w 0x20961ce83971479 0x2cdc4158ed30185 0x58440a880b1556 0x1c4c2288ae70282) (w 0x204c1ed872112f2 0x205c55d87e91b8a 0x208465e85590d5a 0x27b613f88290d4a)) (q (w 0x21b42808755133d 0x32f44f6839d147a 0x205c41086a50ab2 0x140613f88290d5a) (w 0x1ab440b82551479 0x1d5613f88290d4a 0x3b9440f8b0f1035 0x1d541cb814102c2))) (q (q (w 0x2084352839d147a 0x9fc41486ad102e 0x2fd463e47558a02 0x1dc42c586d51022) (w 0x37143aa83db0e52 0x2aec35688170fd2 0x9fc41488210a02 0x9fc41486ad13ea)) (q (w 0x1b5659e80c28a03 0x162444884a50a1a 0x24743b885411386 0x1c8439187290eba) (w 0x20b44108aff07b6 0x59c0a085011576 0x18244134167903e 0x18f45bf85950082))))) (q (q (q (q (w 0x270c5ab8ddd063e 0x14fa18fc5010f06 0x2cf4252881b08f6 0x22442c5850d0186) (w 0x1ca43ae87710b12 0xc7c4fa83db0e42 0xf4c55d882d1042 0x1c8c5e7880a863f)) (q (w 0xf4c41089f507b6 0x20bc0b3831f102a 0x27d453c4167903e 0xf4c55d882d1b7e) (w 0x29dc31f431f905e 0xf4c26280db13ea 0x22442868f588eab 0xf6c39487710b12))) (q (q (w 0x155a3f4c3d313ea 0x1fa43c184c50eaa 0x140455d882d1042 0x59e18f882f02ce) (w 0xc7e26282ed0c81 0xa743aac6270b81 0x2d623f4c20f1626 0x2b7431d85510d26)) (q (w 0x3712349c359098a 0x2b22408c3431472 0x20544058c691492 0x29bc4108e2f0a2a) (w 0x9343538813184e 0x1a4c40f8359105a 0x130c40e84a51576 0x2aec408486d81be)))) (q (q (q (w 0x20844fa8b969023 0x2aec261881d105a 0x204406f863d0c86 0x20a248ec86d102e) (w 0x29bc28a86a50c32 0x20b448e882113ea 0x2aec261881d0d26 0x21b643688171022)) (q (w 0xc1a48ec6a51545 0x27d440b8515147a 0x207455186ad1042 0x2474417866b1066) (w 0x190432182f505da 0x1a4c40f886d0c76 0x140455d882d000a 0x10844be8dba860f))) (q (q (w 0x129416a84f7138a 0x20644118845072a 0x20b44108515105e 0x1c443a98ad91576) (w 0x1e9c1ce872b0dce 0x19d457989970f62 0x17dc4098dc5172e 0x1e0c40b89f50d4a)) (q (w 0x14543568501060e 0x207655d882d1042 0xcfc413820b1bd9 0x3714436c10b03f6) (w 0x28f457983431ec6 0x205c4fa86a5103a 0x1ab428083070f06 0x2aec41688210a2a)))))) (q (q (q (q (q (w 0xd0c4368f62903b 0x370a436cabb105a 0x163402684210182 0xe0427b84f91122) (w 0x1c4c3a987710706 0x247628a87210e52 0x2bec436c86d1b89 0x208c40a8a3d123a)) (q (w 0x20bc0088819101a 0x205c41089f50d4a 0x1ab428083070f06 0x18f416a8abb105a) (w 0x2074321863b094a 0x16c42038dfc923b 0x271427b8e5903f2 0x1c9443987531316))) (q (q (w 0x145435688170e42 0x25f655d882d1042 0x39642d884230369 0x1d4c4c589c509ee) (w 0x1dd43b5876f0e22 0xf7c1d786890b12 0x204c6e2897d07b6 0xb54252891d0bee)) (q (w 0x190c327863d0c76 0x20b44068515103a 0x1a94417860f1576 0x1e0c40b882113ea) (w 0x16c63568501060e 0xddc060804f0d61 0x12fc40f8a6f160a 0x3c435a89c716b2)))) (q (q (q (w 0x208c4e283290436 0x444168819101a 0x16c4061882113ea 0x204c41783af0756) (w 0x1a9451e85f71b8a 0x2aec28083070f06 0x1622344c6ad102e 0x21cc3b887a71b92)) (q (w 0x20bc41686890e1e 0x17dc6e2882113ea 0xc1c3c186a5147a 0x1ab440b8abb0a02) (w 0x20362c1883e8d13 0x2aec2868ecf021a 0x208e7508b3c903b 0x20bc34489870ec5))) (q (q (w 0x207c252882113ea 0x16c40618823097e 0x1a9451e85f71b8a 0x2aec28083070f06) (w 0x31a2fbc6ad102e 0x2c141bb85f7009e 0x206452a83ab103a 0x20844fa80110c5a)) (q (w 0x29bc25286ad102e 0x1e0c41184bf103e 0x30c55d8501060e 0x13e352882f0b62) (w 0x1d7429f844302cd 0x13c25283db0e42 0x12fc40f89f514de 0x140418387831046))))) (q (q (q (q (w 0x1ab440b85b10186 0x205c4368abb0d4a 0xc1c3c18abb0d5a 0x54e0a9804f8a02) (w 0x59e4148b1312e5 0x209c2d8c20f1125 0xc1c3c1816702a6 0x54e55d804f0a02)) (q (w 0x3d4a0b3cb130b61 0x13e027882902a6 0x54e2e0823919c5 0xc1e21f823b0bb1) (w 0x2eba027cdf5009d 0x1b9c38883df1962 0x42c3c1443f8e56 0x143428a86d48b63))) (q (q (w 0x1d4c3958dca8bef 0x4343c146898eb6 0xe5451e46d58212 0x205c4088a79073a) (w 0x1ab44178dbf14de 0x37455d882d0d4a 0x368c551804f0982 0x3ba440685010f06)) (q (w 0x145465f80c30daa 0x143455d882d0a02 0x1b561e989f51042 0x205c406c6ad1545) (w 0x186441046d58daa 0x204636a8abb105a 0x28f43d8872b0a95 0x20bc6df8bcb0cea)))) (q (q (q (w 0x20ac40888290d4a 0x1b5455d882d009e 0x16c478b46d5902e 0x248a2d8c50114d2) (w 0x85441048118216 0x20443c18107188e 0xd0c7b18dc50b62 0x140455d882d0daa)) (q (w 0x27d46ef8817009e 0x7dc3dc404f901a 0x16c675f85e48a03 0x185630a861b1149) (w 0x395a30dc9e915f5 0x347c632467b8cf6 0xf1400646d59a46 0x1f437747838786))) (q (q (w 0x350203ec1970326 0x182c45047b98782 0x70c783480d922a 0x20761ee88ee9033) (w 0x3c4a410c2c712cd 0xd4419548238062 0x21142228804904f 0x25145a98593074a)) (q (w 0x1014477896d0982 0x2e7435686a90eee 0x25bc4aa89611b26 0x20b65ba880d1dda) (w 0x21b649388d71c02 0x288407881971095 0x25e4389838105aa 0x1e411f83db0e42))))))) (q (q (q (q (q (q (w 0x337414e82970686 0x224e4068597041a 0x228676b89f91ccd 0x207615082c51039) (w 0xd0c66e8f411179 0x1c844b3896107b6 0xe1438986030c0e 0x20345ff83a50542)) (q (w 0x180c3568966914b 0x229648a88a511de 0x25ba40ec81d1019 0x13ca452c8a50d4a) (w 0xda478444f38cc6 0x235c6ff8be88cc7 0x30441888c84923b 0x2586406825117d2))) (q (q (w 0x201445e8663188d 0x203407880f9020a 0x25ce45288d68cc7 0x29424bec5151d49) (w 0xc3c5104987848e 0x152c57d88d6933f 0x8524e3cef3101a 0xd3445e8cdd0c3a)) (q (w 0x1ab447789c70686 0x83410a461d901a 0x123c41049e98416 0x2bd2247c80d1d1a) (w 0x121423f896712fa 0x4145f889150c06 0x208645e884b1de6 0x2ba40a8882d126d)))) (q (q (q (w 0x2a945f98c2d11ae 0x3a7c03c87e3053a 0x212c77981970326 0x180c4b386a50b52) (w 0x25ca416c80d122a 0x25ce14d8aa5047e 0x3bcc40680790322 0x2e443bb497d9096)) (q (w 0x20ac49b889f0982 0x1dde4aa814302a2 0x235c1288f3717d1 0x104c4be81950eee) (w 0x20b407885090a0e 0x331448a860312ce 0x249c4258ef3101a 0x18ac35747779042))) (q (q (w 0x2b9432d827b0b72 0x258414b846b101e 0x20ae4068d1104a2 0x20ac46b8143099d) (w 0x20144c885310a66 0x3bcc4aa819513ae 0x208449388bd1096 0x1cac30e44cf8eee)) (q (w 0x1634352877512de 0x3bcc301847f12ce 0x245430189671d4a 0x133e3bb850d099e) (w 0x25bc354861d12d9 0x180c4b3861d8d4a 0x133c4bc8721122a 0x21b43318196899f))))) (q (q (q (q (w 0x24dc390889312f2 0x25bc0a889c7074a 0x212c77986a5114a 0x33741a1824d11de) (w 0x91c11f829d00f2 0x83414b825111ae 0x3a24397880d099e 0x198e23e8a14899f)) (q (w 0x6544bc87210c39 0x3bcc4b9880c8c3b 0x1ddc03c861c8eef 0x50448a860312ce) (w 0x133e4258ef3099e 0x118c133842d0449 0x1e4404d809d09aa 0x21f448a8e8d1676))) (q (q (w 0xb1c3f189531202 0xaec1608c850602 0xf7c40e86e30d92 0x212c0ca89790e42) (w 0x3bcc40682c511de 0x212c66f84cf0542 0x133c40682c70fc6 0x5472642258e5e)) (q (w 0x2742c6858b085a 0x1ca44f086c90ee2 0x25bc58383a50e4e 0x254c480887d0d4a) (w 0x123c11282a11de6 0x1f8c04082c511de 0x20343018967058e 0x247448a884b099e)))) (q (q (q (w 0x259c16082bb190a 0x8940a089150c06 0x170a00ac4cf101a 0x34fa04ec2350452) (w 0x9cc6b54225841e 0x5600a894484cf 0xaec6ae8cad1935 0x93447486691aaa)) (q (w 0xe4a216c20d052e 0x83414b8d5d04ce 0x9442168a3084cf 0x16c5f3442d849a) (w 0x343c31182d2891f 0x83414b824d0bd2 0x17c0488d5d195e 0x133e126885f14a2))) (q (q (w 0x238c2e681510331 0x18761638ac28333 0x133c00488df012a 0x9341068a51052e) (w 0x1ffc4ce8890899f 0x23c42aa855911ca 0x35746538d6d0bc2 0x3414470824701e2)) (q (w 0x41c06a80d9041a 0x133c129883910be 0x23822aac24d1442 0x662371c24d1e32) (w 0x230c2aa86e31496 0x83468280f1085a 0x41c3fa883901b2 0x2884267825310be)))))) (q (q (q (q (q (w 0x26120ccc079049a 0x2c543738559033a 0x238c2e681510eb6 0x23843fa851b1072) (w 0x18743e9419d802a 0x6742aa88df0102 0xc6c6da88f11cae 0xa741188d7106c2)) (q (w 0x41c06688390332 0x341442f80d901aa 0x23a4267824704a6 0x93421688c3041a) (w 0x3366ae8a2101e2 0x12143e981a5032d 0x1d4c47684fb058e 0x1ec43d386030dce))) (q (q (w 0x237c478851b0cee 0x1fd447085c71ada 0x32d42e185c51072 0xcc015810b1682) (w 0x3c41a180cd19b6 0x8341268a211aba 0x19c423e8ba8819b 0x2040d2864502fe)) (q (w 0xb1c35287d311e6 0x2b0c2e380f9049a 0x336c01988df0b86 0x541068a1710be) (w 0x66612688e1085a 0x1e42038b0d02fd 0x2ce411c829d063a 0xb9406b865906f6)))) (q (q (q (w 0x334216820d049a 0x45c0cc417f8236 0x10b4106817f142e 0x19b408d824d11c2) (w 0x28c208bc24d1072 0x1aa4518417f8b22 0x3c64126811711e2 0x5fa08bc24d11c2)) (q (w 0x223406688e905ca 0x66c74f417f849a 0x205c3cf81830dce 0x163c3228b7b0c66) (w 0x14c3e988f111e6 0x237c6538079091e 0x294416386a90d4a 0x3c412987ad1072))) (q (q (w 0x76c0f883110626 0x3bac0bf82fd142e 0x33416a88c3041a 0x45c3fa8811002a) (w 0x5fe126888d085a 0xa5c18783691d55 0x45c3fa817f19ba 0x2234066820d11d2)) (q (w 0x8e41224117849a 0x93466e829719a6 0x3ccc64d417f841a 0xb9c0bf823504da) (w 0x9344748cab0b2a 0x179a0bfc0cd041a 0x7a43d6805f0c3e 0x364c64e87bb05ca))))) (q (q (q (q (w 0x83412688e90ece 0x10b40bf8eeb019a 0x19146bd419994a2 0x69447888f3032e) (w 0x1fd435486a50fa6 0x30dc08787ad0122 0x285c6a7883901e2 0x23a43dd82e5061e)) (q (w 0x5406682d5041a 0x1e4126842d02fe 0xae469282fc833b 0x6642c7819d03e2) (w 0x5fc77580cd14a2 0x3c4450b4199885a 0x664129826d05ca 0x83412688e91dd6))) (q (q (w 0x6660bf80cd085a 0x180c47680a30c55 0x2d2411c88df0bba 0xa5c18782470f76) (w 0x5fc08b819919ba 0x223410688e9019a 0xb9c2c840a3849a 0x200a066cd5d19ba)) (q (w 0x5fe3fc81178c06 0x5432184bf10a1 0x67616a8d5c8333 0x2a620d2c34319b9) (w 0x315a11ac59516ea 0xb6438886c10caa 0xbf66548014848b 0x28b218dc55f1469)))) (q (q (q (w 0x52216c55b0aba 0x396c796448f987a 0x146e5e78014899f 0x1f922aacd2b0f9d) (w 0x2be448545cd9ba6 0x26942c345dd907a 0x200c07d88ba8bcf 0x169e2d38e3c8c3b)) (q (w 0x30a30fc6410029 0x195c00a4641820a 0x195e25488768cab 0x18aa32cca9d1781) (w 0x1a7465d8c970b72 0xa5c301896914e6 0x245c1cb827304f6 0x3d1465c8d0c8dc7))) (q (q (w 0x2eba397c2511812 0x31145a389290be6 0x30dc45f8f35109a 0x29140fc802d041a) (w 0xef4371805f052e 0x3ae4539827304f6 0xe5c75889591a1a 0x9441cd82d51812)) (q (w 0xfa2371c72f00f2 0x245c75886e31aaa 0x19a41f446e384a2 0x251a397c91712b2) (w 0x201c09d850d0f22 0x25a435688f11e8e 0x2c4479383130c06 0x245c654872f117e)))))))) (q (q (q (q (q (q (q (w 0x213441182d504a2 0xbc0128eb10fca 0x344400782910126 0x50403c838b01b6) (w 0x167a007c6e300b6 0x251a09dc8f10356 0x1ab46948b47161e 0x335c49c86a512e2)) (q (w 0x50404982c71aca 0x1b8c4268251122e 0xb1409d42919ea2 0x1f946928b4f0542) (w 0x50403c8f510522 0x9440078393073a 0x52007c6e3109a 0x3ba42c4413b9986))) (q (q (w 0x176411c813e8523 0x39dc5d74307860e 0x1dd43b586e70ea6 0x28c4e8438b820a) (w 0x1cbe0788c468b3f 0x24644848e27118d 0x16dc40d47778c16 0x24643fc88ad118e)) (q (w 0xe941c147d3907a 0xee468f47e382a2 0x1e343308e568feb 0x11ac0ae8452900b) (w 0x165c05e8ccf0cb2 0x2f042c882eb0d4a 0x25341ce8d110726 0x21841ee40bd84a2)))) (q (q (q (w 0x19661e982a1058e 0xb5445c88470659 0x225c5f48ef114be 0x7e422981d7071a) (w 0x2a9414b802d153e 0x1a442ac86591a22 0x333c2358ec70bda 0x1ca42cb8f211976)) (q (w 0x2f412887bf0e1e 0x181c305804112be 0x114c1c68b7e8cb3 0x3444667846b153e) (w 0x94414b8aa5005a 0x20363548eb088a7 0x2b3c16a88b9138a 0xa5c0fc895f17d2))) (q (q (w 0x182c020860704a2 0x222c6d08216903b 0x37435283d103da 0x257c40e8cd7169e) (w 0x2a940168d1107a6 0x182c0208251052e 0x270c6a189a0903b 0x85c4fa896503ba)) (q (w 0x9ec1de827913aa 0xb4229881d03d6 0x257c6888aa5052e 0x9441e9870f0e52) (w 0xb632c860b0082 0xb1c1ee81ab0fbd 0x10405e802d0542 0x1ca4303895f0c16))))) (q (q (q (q (w 0x2f63528ec6805b 0xb1c3ef81ab160e 0x257c30580410542 0x2f20d5c40d0c0e) (w 0x1bda05ec95f074a 0x9e611082d9068a 0x65c242847f15e9 0x3e428b84539332)) (q (w 0x82c10a880c8cb3 0x2036305804112be 0x6aa40ec2bb19dd 0xcdc3ba82e30e56) (w 0x360c248835f0946 0x207416382c10fbe 0x1aa44b182150216 0x20044af860b0082))) (q (q (w 0x181c52f8e0b0cb2 0x1dd43958c188357 0x12443c884a30dde 0x24c20687df017a) (w 0x6ac14b829d04a2 0x258c10a85150022 0x23f443a895f0d52 0x182c0208a5f1296)) (q (w 0x382c40686071c16 0x12443868e9e817b 0x19e04880668357 0x328a160ca450029) (w 0x2132251cccb1d0a 0x12fc00a45bb8b76 0xb9e1738014897f 0x52175c2eb0029)))) (q (q (q (w 0x198400a42ed85da 0x197e32f80148cc3 0x5231ec63d0029 0x18fc00a463b8c76) (w 0x16562ca80148c7f 0x199a332c62d0cc9 0x270c00a46678c5a 0x18e631c80148e1b)) (q (w 0x132a17dc62d05f5 0x12dc00a44cb8c5a 0x12ee25d8014896f 0x52262c4c50029) (w 0x18b417f44c38986 0xbc6178801485ff 0x5217cc62d05f1 0xbcc00a42f585ea))) (q (q (w 0x1f7e55a801485e7 0x522cbc62d0b2d 0x2d6400a480195ba 0x20865668014901b) (w 0x523c6c78d0029 0x161400a482b9506 0x20b64c780148b0b 0x52423c87b0029)) (q (w 0x1c0c00a484b90fe 0x2146316889a8e07 0x1fba436ca030029 0x2edc00a47ef8c5a) (w 0x21ee4d1801490ef 0x5243ecbd70029 0x310400a487f9786 0x223661f80149117)))))) (q (q (q (q (q (w 0x3132449c62d142d 0x18b45f248978c5a 0x22965ed80149137 0x2ab234fc62d0d3d) (w 0x33ec00a48bd8c5a 0x2386650801491af 0x52474cd1d0029 0x2d4400a48ef984e)) (q (w 0x245669980149203 0x349a48ecd310029 0x351400a49278c5a 0x2516316895c926f) (w 0x524a9cd410029 0x2e0400a49559686 0x25766d0801492b3 0x524b0cc390029))) (q (q (w 0x10d400a49639572 0x10e621c8014886b 0x524b2cd8b0029 0x2e1c00a47898f12) (w 0x25b65a6801492cf 0x52457c8af0029 0x1fec00a496f97d6 0x25ce6fb80148ff7)) (q (w 0x2c424bbc9770029 0x395c00a497d8c5a 0x175e31685d6931f 0x36da4cec62d1c55) (w 0x219c00a49a18c5a 0x268e5ae801490cf 0x39e23e2c62d0f89 0x35cc00a49a58c5a)))) (q (q (q (w 0x271e64580149387 0x5248dc62d1235 0xe1c00a435986b2 0x275650d8014870f) (w 0x524f6cba50029 0x18b466549e593ca 0x285e56780149407 0x5218ac62d0629)) (q (w 0x18b47934a1b9cd6 0x28e63168f0e946b 0x52522ccab0029 0x18b46cd41bf837e) (w 0x112622480149493 0x1cea167c2cf0029 0x260400a473b8c5a 0xb7e16f80149303))) (q (q (w 0x5252aca670029 0x18b432d4a339466 0x297e7b380148cb7 0x52533c62d1e15) (w 0x18b47b04a779eb6 0x2a6668c80149507 0x5244ec89d0029 0x3da400a47b98f72)) (q (w 0xc7e18f8014955b 0x5255acf550029 0x18b44914ab99cb6 0x204631688109247) (w 0x5255dcb7f0029 0x2b5c00a48339066 0x2b363168f349593 0x52340c6810029))))) (q (q (q (q (w 0x1a4c00a422b8456 0x19ee33d80148d27 0x52548ca910029 0x33fc00a40cd819a) (w 0x292e5258014959f 0x5211ac2350029 0x97400a44cf899e 0x56402801484bb)) (q (w 0x2352251c62d0945 0x14dc6d4462d936a 0x20163138bd28a6f 0x24e24c6c34d1319) (w 0x2f2256bc92d0a2a 0x5ac0c44ad9944e 0xfec29d416b819e 0x2e9c2b5868c8a77))) (q (q (w 0x4bc057456b8c8a 0x6bc35588a895bb 0x1a3413286ba95cf 0x1fc64f987f08d77) (w 0x27ce41a81a31165 0x2ba618486a71151 0x1f3a4f9c9f31025 0x13bc21e49bf937e)) (q (w 0x181444444ef8802 0xb4616882c31176 0x22a2444c3091152 0x2bfe4db8af58612) (w 0x222405a4b0d81d2 0xfac57a48898336 0x2c464f9819b02fa 0x2c4458ac14b027d)))) (q (q (q (w 0x26da053c0a70336 0x25d40558af50786 0x27cc0cd88b7027e 0x222405380ad161a) (w 0x304a055c9f30336 0x27cc075888999e2 0xac42b4b0d916e 0x4d4015c05b01aa)) (q (w 0x22dc0538b0d1df6 0x29e05589f30336 0x2da055c19b1629 0x2ac053819b1622) (w 0x27cc05580e915fe 0x2e7c77f818c814f 0x22dc1b78371136e 0x4c409589f30336))) (q (q (w 0x27cc57a836500e2 0xd9457a40ab814e 0x2bfe05389f300e2 0x60a1e6c2730799) (w 0x26dc5cf80ad0056 0x27cc0cd836f06e2 0x29c57f8af50246 0x26dc44480b68057)) (q (w 0xc6407583091152 0x2ac57f802b026e 0xae4f9819b116e 0x101442b805d00e9) (w 0x22dc0c180eb01ca 0x2bd203ac9f30336 0x27cc03a80a7973e 0x3bbc1e18af480eb))))))) (q (q (q (w 0x27cc03a878101d2 0x18fc276866a80eb 0x1e9c3a9875d0dfe 0x2f8c0618a250cea) (w 0x4cc1b785590a0e 0xfac0c688b10686 0x3740ab80db173e 0x215c45480e501aa)) (q (w 0x1d402d88350612 0x2ba4460819b117e 0xf401c803f13e6 0x1d6015809f0142) (w 0x1d603a86ab15e9 0xac01e80a713e5 0x49c16883ea8143 0x2840cd83091152))) (q (q (w 0x28942f340a78056 0xb2405985070912 0x34b409c834306ca 0x2ba4460814b117a) (w 0x22fc18488a900ea 0x1564459883515ce 0x2844f98183014e 0x36c4e640ab8336)) (w 0x13b4423863f1afe 0xb24059846f080a 0x27cc0cd88b706ca 0x5a3))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1116995523670302840),(10,76171477261239070286585970),(16,846849518089030855946956030024),(21,6715303973296984735777),(22,15791448857819310727199),(32,1425454),(35,2535548817783202240660741470543901),(39,1277980),(40,2332719768173730046861926101008415),(51,61057211016662830317445259),(58,6715303973297454497825),(59,111611974123661),(62,7890565457472423925014783756255249),(63,19647258389713345988214801),(65,9664061455),(66,614076294640189571752417296415),(71,1582191371073917348503010435743750),(78,127006882013353),(80,6973688999116762693665),(81,127005874454574),(83,6715303976596123598881),(85,4482863178828192531716709275844641),(93,279803768724115271212572344337),(94,69521130658506892114133023),(97,1753174),(98,846853145309220565352855535686),(99,282270278373146871828672757766),(100,2028471242300489109506482273075206),(101,443220316574990212290379595807),(102,72846304054465343981478002),(103,8117414157133615882380),(105,7650795550),(112,64987511238522682488291475),(115,64383048328715367900954771),(119,121508719665298),(139,131951596527640),(157,1035946121862733938),(163,39216688545572550453213186462837874828),(165,14564114486),(169,9150666051479267647654),(177,102265051635847),(179,9150666051479267565703),(180,7822338331537795268742),(181,544759510679549847462585925770),(183,1693488165703065656),(191,16107372568),(204,777492843671939859775008243771),(206,1040432681274695731),(207,10470162465),(208,19647221500728248306376718),(210,1040432131049119801),(213,29319845682366284872990737),(216,1134992873239355453),(217,8855139800492855271457),(218,277330306866150144393750085666),(219,1135024762164027481),(220,1080949679992610849),(221,105563317993505),(222,4381461043096104420541146531512456),(223,102816619053134),(230,80273610948643),(233,792727003308638254),(234,6863017558368784269427),(235,91819019944070),(236,94018043199622),(237,98416089710726),(238,124804368777350),(241,14905419600110310195234),(242,92918531571846),(243,95117554827398),(244,99515601338502),(251,23757373539),(253,1040432681274515591),(254,10847144907794660253702),(265,8523413684433464967302),(266,1035928528602734689),(267,8486322025807343861928),(274,1040434330005020807),(275,8892371075658583056529),(277,8338910223695779127410),(282,72846304054484587716984946),(286,14905428604010761609222),(288,1342097980676988938),(290,1072109273214080734491128037431),(294,1581239),(295,1121499123901980838),(299,1062973769357050028),(302,16107987058),(305,390660774542806199975480254115423709274138),(307,69823841746828046554751146),(308,127008761258150),(309,119859653066785),(310,1026919682966642856),(312,124258371403944),(314,56826044448500371395133588),(316,52174531559270023069093006316749070382),(318,1121524412602171542),(319,10469908508),(322,3288653839),(328,106393220434204796455190560),(340,765690009562390577),(346,2271877479334687806636249575604240),(352,129757875617906),(357,1085470326144606353),(359,6936818045460558168178),(360,1354883217052414309857683317424217424672567213398602203169),(366,542278793642921171429886263318),(367,343040851213854507836037642675461038489614),(368,11289920815357093109778),(371,100617462112370),(373,102816485367922),(374,99517816004722),(376,102816619585650),(377,100617327632498),(378,102816350888050),(379,837769598330101906),(380,837769598330101875),(381,819754100241612915),(382,127006881923186),(383,837769598262722675),(385,282270278373169389826809610246),(387,614090803631881119930512515220),(388,100059920646177),(389,10847144909444330348550),(394,616564265231618840321659682931),(396,7969808679346279465096),(397,309514329630111447007919161370),(398,1044962120432017583),(399,1017933924456882290),(408,16107307089),(414,828762947891413043),(425,11806208973589042167833),(427,869297544165146785),(428,124255217016946),(430,1135039057291722886),(433,118210990121095),(434,869296444452053046),(435,6442835983),(442,41210449345230768672792641907717226632),(443,29319845736440270149992480),(444,3449203),(451,121510666362994),(453,106690950599804599530684447),(454,8080525187430506422427),(455,6899906540717217112215),(456,1085468127255675049),(468,916151799441142539984130727986),(474,1080966727188471920),(477,1139535512979595432),(486,9298023808194401697969),(487,1044962122311000233),(491,1022437526030606490),(492,123617277192009961460531234),(497,986407080079843475),(498,58031317285805668635426830),(500,136355548954703),(506,156546838408199490898281799097936335093792),(507,37783211944482009621430304),(508,14794739153262386675778),(511,596756015787733446905841197195),(513,8892371099301371609263),(516,3579060206902842753046),(518,15436562490),(520,12027736546106405347334),(534,117269494288334069109948482),(538,1049459124130234482),(540,986406529921523826),(541,11437373169657520111647),(542,564567458592767445992035500180),(543,130869429999517199419834399),(546,4464548965583463874585),(547,1292566082363932698),(548,1032495794575179479080858001434),(553,240186967199484584104573526038),(556,10551929459065653248025),(558,63140865388219903148654454255768895554),(559,792729752825061391),(565,15168282794),(583,1017933926738837618),(585,7084342435913606955041),(586,117269494288329120636485649),(587,11806208973589243486237),(588,1010270902270517682980363075634),(590,12618117935304398225478),(593,41875712444584986988392238206501191712),(597,105563586043937),(598,1121523315976626377),(599,7505328435577908255056601729613842),(600,12470512451469814947858),(601,846853145309220564801958363154),(603,118211795902578),(605,120410819158130),(607,120410953375858),(609,118211661160562),(610,120410684416114),(612,132502896468107),(613,981901281160478835),(615,69823878788954775369646194),(616,16617236399593237087901235419493253126),(617,10884029392041627942946),(620,132503365976118),(621,4888625262593950509262858871750796),(623,8375790184001080483991),(625,68916852234211894783967389),(628,1135043461982658740),(629,309521584070535900715809177632),(631,68916926138282329018409110),(632,1085497817962438868),(633,75263749811297729922900116),(640,7505368117057444026126415715549268),(648,122408203798455938494070850),(652,963853889651286094),(653,1032479775902164654429017956383),(661,1121521666105204940),(666,1121521666105114777),(667,75263048690874751508447377),(669,136354006147224),(676,121510397894811),(677,11806758476516061282336),(682,819734300642762767),(693,4237311749011185027091816076414821594164592668),(694,9335079442422691332250),(699,1139536064882999453),(705,1040450275608019079),(706,1085494518219350130),(712,8892357563211104788655),(713,118211795427475),(714,15504007282),(715,15436898419),(716,9298023790046486437952),(719,105565397712942),(723,134702188298408),(728,1135039062660849834),(729,13651113095330674655303),(731,37783174879836731571675161),(733,1116976276981882910),(740,105563317608481),(741,13282160193960348811304),(742,1116971880478400527),(747,1017933926671949939),(748,1117024664621220008),(749,98967590600751),(750,3246987287826171904014),(751,37783212025555599678210098),(760,1639371844329504812),(761,10588822941716789379103),(763,945830146903646297),(765,96768768655499),(766,112713499254954),(767,1135039063399170220),(768,1080990364205138054),(774,1819515828954578990),(778,37783101264017565484982304),(780,36574175444400737622622240),(781,13023964301730452537376),(782,8855256894083166822423),(783,124258908258418),(784,8597025012095827361942),(786,131948912058401),(788,309512515282083774287235506198),(790,8855301948774091194429),(796,124808731189362),(797,134155586912370),(798,134155586650226),(799,134154512908402),(800,117651435413527),(803,13872496542212319518776),(808,13724918087124272185396),(809,2515308503280075497729613917339700),(810,1139547609016713330),(811,284753715308100461477128036381),(812,29319661214943689786515481),(813,9334894774494520754291),(814,869298643206905886),(815,139104664068210),(816,134704470073458),(817,217903744039531901117022855194),(818,1135043461982617715),(819,1117027411990839411),(820,596756014607177867081553363110),(821,1135043461982617780),(823,859166961513258265664530341919),(829,1121523315372605554),(832,1121514516997365874),(836,849264650346164774728439889952),(841,1117016967099867250),(843,475421870977296535680889659425),(846,129754184671371),(847,134705007009907),(856,14351864145614343323654),(857,11843201539279130345503),(858,14315123789751604543522),(859,14942159955973048975366),(860,15089733908562725388294),(861,67964488909673283996701188193312374818),(862,3449143),(863,3514655),(864,3547451),(865,13651153631026661179442),(867,837768498281513018),(868,3481873),(872,3514649),(873,3547417),(874,75264524642111064458494120),(875,309521584070576447957741568032),(876,3416349),(877,11843327642267988451354),(878,3121439),(881,1116995523670392952),(882,1116998272918749241),(883,3547423),(884,14499591230488700059682),(885,33853944681719847509622818),(886,14499591248083033849922),(887,117570471193471488694116358),(888,1040455772226838663),(889,3186983),(891,6368924221690545833409223779008552),(893,1085494518957334697),(894,3383599),(896,3186995),(897,129757875880050),(898,96768433111086),(899,1121523315976298665),(900,571996609764109550677930729494),(902,842271545871089778),(904,3547447),(905,3383611),(906,2810171),(910,1711498158918041660),(911,80273610948675),(917,3547457),(918,3187043),(919,1040432681274695703),(920,3187015),(921,14647165200672710262850),(922,102816485187731),(923,14942313105852063088706),(924,15052993570294320398402),(925,6899902032168378056819),(927,1017924578943811722),(928,56825896815999337094086801),(929,62870636662092568835793031),(930,3383631),(931,3481935),(933,3187027),(935,29319845686869884500394006),(937,3383639),(938,1085494518957351078),(939,3449175),(940,3514711),(942,3383643),(943,1292583126337929242),(945,12987070831177367224352),(947,1044962122311065775),(948,80273610948638),(952,3514721),(953,8855270421928506237040),(955,76170370253843043344187423),(956,1080944184179867760),(959,10847144907794660253719),(961,8412584596254762442899),(964,1139534963089514610),(966,76171477261239070421041266),(967,15838961803),(968,3579064710499651502097),(969,3579060201952221806617),(970,15503081502),(971,13688047119174080364604),(972,3416435),(973,284755830743754298146871984154),(974,66496823744058005826723980),(977,67133518578307852587661242631723483170),(978,9150666051479267631279),(980,103366643654795),(981,37783211921946417352228890),(982,72542633514826559015665803),(985,37783396492986988307603485),(986,102266997989527),(988,9334894775044075135090),(989,1026919683100868776),(993,3383667),(994,981902925864427635),(995,86446239720557494717898774),(998,63475173277808086433841299),(1001,76169189644257962249576526),(1004,871585959134110364018242494496),(1007,986406529451376754),(1009,94905288935630121780789279),(1012,1085494518957334663),(1013,1116976274834137118),(1014,684627416971264024),(1015,8117553798412569755763),(1016,100065759117345),(1018,8375673092609590755485),(1021,1121523312553697394),(1023,12886147105),(1024,1017933926604423282),(1026,136355079987377),(1028,9298275989428407902297),(1030,9298276030116244635762),(1031,14027432106),(1032,6863013050369298194547),(1036,4462667441651053929332178511077516),(1038,132502896615590),(1040,842273746773524594),(1041,102816082485383),(1042,9297924710858509262909),(1043,11437526291493953937430),(1045,1139534964968824946),(1046,127558852591730),(1048,986391134678147211),(1049,8338896712343852466290),(1055,15436316700),(1058,1135022565288525917),(1059,124259646742642),(1061,124259109585010),(1064,8523377665534265466995),(1065,27808651527870649867649038),(1067,819735405792378934),(1069,837749804301860922),(1071,864771402066083904),(1072,12886081569),(1074,80273610948686),(1075,1017931725567844466),(1076,132505849667754),(1078,986407080079966322),(1080,80273610948704),(1081,3383607),(1083,972895729294139506),(1085,74962256293719261088104562),(1086,127008157376626),(1087,990912325082046578),(1089,8296213655892576140887563882840074),(1091,1135006073687965820),(1093,68312389450507019835555954),(1094,1017933926738862194),(1096,12987052816778924843040),(1097,6863013045421294633075),(1098,11806461178465904492561),(1099,58337570698438026057629811),(1100,106115422855322),(1101,6899902034917157068915),(1102,842273747377660018),(1103,1026942225773822109),(1104,37781108803955435071840270),(1105,1135039062661112010),(1106,559615093345517799776568885302),(1111,8338910223695174844530),(1124,1117010367815032890),(1129,11806713413031996907552),(1131,127008157278322),(1136,9298276030114432434290),(1140,76171477238698530483658866),(1141,69520318826139907474710550),(1143,9298276030114096889970),(1152,1044962121505898610),(1162,986407080079450226),(1165,8523413677836462268531),(1166,1099002568590942322),(1167,1445719259778662482),(1168,1445724207648178236),(1169,6863013050369096867955),(1171,9298239943588489093232),(1173,117659959230487),(1176,981883686357368922),(1177,1080983763846643793),(1179,842274297670066290),(1183,98967590600800),(1186,76171477031524700146016371),(1192,8855405529915917942896),(1193,846779546565165170),(1194,846779546565189746),(1196,1139534962686836850),(1198,1098993770350174322),(1199,1966310),(1200,8338874179505261527154),(1201,8080642281020750618738),(1202,8412701704137785655410),(1203,1139534962821079154),(1206,1121520564311597170),(1207,127007150391410),(1209,933918),(1210,125359158403281),(1211,131956630470770),(1212,3383583),(1213,2629919),(1214,6936818044912748806259),(1215,74962256293718157952106630),(1216,9187464955233519591538),(1217,1117024659184681049),(1218,10551947470165694996502),(1219,1040432130981994638),(1220,1292568830941724704),(1221,3449209),(1222,309521584070553915114050027549),(1223,134155922456690),(1224,1026940026482163865),(1225,3088737),(1226,7932964726946336424000),(1227,36574286124865180886564896),(1228,710606902247952746125117874198),(1229,2892063),(1230,8523233532751855820915),(1231,8523229028602338467990),(1232,6863017558368448749683),(1233,1017933924591100018),(1234,7785363769252576936051),(1235,100059182391311),(1236,15839543339),(1237,1121499123834757255),(1238,138553633136779),(1239,309520072249192106574746091552),(1240,9335038905077034336289),(1241,8855419025868775497821),(1242,8855301932278463569979),(1243,7121262966551994310710),(1244,1040450275608043655),(1245,10551947470165694996494),(1246,869298093518168209),(1247,100065222246433),(1248,1044962120431952007),(1249,9150670508343744839794),(1250,11437526296992653131814),(1251,623996740100554288130782445682),(1252,1135043461982617785),(1253,11806479192865622130736),(1254,837771247731761298),(1255,118211527385238),(1256,15436611648),(1257,65288783476248604570755208),(1258,68312278770055771986509938),(1259,10551974489564368805902),(1260,134704738697353),(1261,2629947),(1262,309514328670813196232205615135),(1263,9187564043226314105007),(1264,19647258394216945615552526),(1265,309521584070576447957808676896),(1266,571997215002210520882378014834),(1267,65289669010057027776749704),(1268,824254950284402785),(1269,117570471175457090184601610),(1270,68915708536074926610923634),(1271,309521584070549411513952895005),(1272,542278794823679445675146977338),(1273,100066027552801),(1274,12886179873),(1275,3416379),(1276,2580767),(1277,1292580927314640918),(1278,29319845686888028321480733),(1279,1134987379708313724),(1280,594245071879327059109264850984),(1281,1135043453391888462),(1282,29319845722916825407553568),(1283,36574286156372784414244886),(1284,1445722008624758840),(1285,11843354666614263267366),(1286,16107913306),(1287,26297162157928486757777430),(1288,16926990787607296603275286),(1289,2810143),(1290,26599578080272879938953242),(1291,842273747041992818),(1292,10588949044705781800982),(1293,68916815462319288170643570),(1294,96218878451851),(1295,96218407903247),(1296,1040432131183337622),(1297,990912328639144083),(1298,1117010367546597430),(1299,2892119),(1300,3416445),(1301,75263602133733207933354120),(1302,14315123807345938333762),(1303,1966110),(1304,16107700288),(1305,15369388146),(1306,6936818046562150465651),(1307,103366643826827),(1308,8043622685486292803699),(1309,824241204979908742),(1310,1135009371148263485),(1311,129755929600175),(1312,1121514516997619865),(1313,34758831188952601950732314),(1314,127558852329586),(1315,3416411),(1316,1135043461982658675),(1317,127007687327858),(1318,9298280537558256320614),(1319,12765664863547799822362),(1320,1040432130981970062),(1321,1884190),(1322,842273745229897842),(1323,12885426223),(1324,12886327360),(1325,19647110820264355939139598),(1326,1121523315238314134),(1327,995413728706117746),(1328,981870487116439579),(1329,15369650290),(1330,972895731307700371),(1331,777502511240898437642916806682),(1332,842274297670213779),(1333,20771215915288153484462606280588328994),(1334,8338851670303486361755),(1335,138553096110173),(1336,72846304000435343800713352),(1337,13557538989),(1338,6494024117452704669832),(1339,8080281956762583310425),(1340,37783211921949166198521888),(1341,3039543),(1342,102816753819802),(1343,37783396492999085485949016),(1344,4685689757393953241241532473016346),(1345,544749838977813500052443857011),(1346,1080981568514555993),(1347,13872496542762679066649),(1348,1135043453391888414),(1349,11437733490063571353655),(1350,55315034689386229911437448),(1351,455612715245090992391564951686),(1352,986406525491798130),(1353,19647258443765338347929626),(1354,1040450275608289415),(1355,309521584070553912365539541018),(1356,1017931725836279922),(1357,9150449853955188408377),(1358,15167873163),(1359,15167774859),(1360,139104396001450),(1361,16107405340),(1362,102816149790862),(1363,864791192133902366),(1364,103915594293390),(1365,11585073225236054728730),(1366,1040449724912582770),(1367,1134973634403524686),(1368,1693481561116835896),(1369,118761685377159),(1370,127003996086386),(1371,7084252354570109820987),(1372,1040456872812445810),(1373,6899870498173819601010),(1374,8412710711340798976150),(1375,1080969475833340048),(1376,102816283836462),(1377,131954280882240),(1378,11409399883),(1379,13872496542762007986201),(1380,986407080079573106),(1381,58337054090517623562469515),(1382,950359589014364275),(1383,1040449172807925874),(1384,869297544030822539),(1385,8043618171432042995739),(1386,12987016787981636984849),(1387,1117012560395837527),(1388,13023919280029776404550),(1389,1134986279256711183),(1390,537328847096122236276697055372),(1391,118211594494102),(1392,3579078226246335963158),(1393,120410617782426),(1394,106115422871725),(1395,9187298257169476231199),(1397,1134975280180633631),(1398,309504657042854804172140847118),(1399,16926990841650492131688462),(1400,11806479192865420607517),(1401,36574286084320138514333728),(1403,1292586425275514912),(1404,29319698112917294823981070),(1405,11806479192865622130720),(1406,10551803340134145040406),(1408,68916704768357243251392650),(1409,12765709902292852490266),(1410,29319845736440270149648410),(1411,11806479192865622065184),(1412,1040449725516931207),(1413,139103389311181),(1415,29319845736435318991872026),(1417,127008760782983),(1419,26296202859679909463449626),(1420,16926990841650492131721238),(1421,26599578134303431016497166),(1422,29319698112917294823981078),(1423,10201727009),(1424,27808651527870649867649046),(1426,12987052816778052313120),(1427,1085463728604979342),(1428,284744042757759830836367278102),(1429,55616491349509745386070151),(1430,119861063278730),(1431,65288746528717261354746001),(1432,1044962121573015718),(1433,37782916774043986778521632),(1434,132504708571309),(1435,10551929453568162258970),(1436,100617193595030),(1437,3579082724898160984081),(1438,118761685926023),(1439,12885540897),(1440,968374537145409671),(1442,36574249186331140179812377),(1445,1121523315976364201),(1449,8412701703041361092755),(1450,1711502556964552764),(1453,36574286156395326617550880),(1455,282280555275775397087943393298),(1456,126458535567499),(1457,11437373169657520209951),(1458,129757540466897),(1459,1697892797673570336),(1460,36573843362462369485094944),(1461,13873000950870357991512),(1462,130306826453197),(1463,33853944717761840547381292),(1464,215421213946507966182341214239),(1465,8412584594056007590023),(1466,132506319544525),(1467,8412701700842472407194),(1468,95662813470735),(1470,3039579),(1473,297140974714950986839901093940),(1474,12986944727638820380743),(1476,931039717331005828323848421448),(1477,53199119357155448965939336),(1479,1666456664415027250),(1480,120960977182859),(1481,11806461196059701379097),(1482,1121530463204868153),(1483,36574286124867380379582496),(1484,8412701696994047139994),(1485,122406174417886809864421391),(1486,1085494518957662409),(1488,8412584596254762442891),(1489,7564079388915934544008),(1491,14020088512500852293692),(1493,66499000698551131796357178),(1494,123616834470152191827386402),(1495,10551929453568162258958),(1496,4612122915974116933661),(1497,1026942225639629000),(1498,517249969341432039186687935647780430217282),(1500,136354006221005),(1501,2398346975798534291481),(1502,851282596369686674),(1503,12987052816778589241376),(1504,103366643802266),(1506,138553297944777),(1507,792357796324581029851909455904),(1508,12618090910408166268998),(1509,309521584070535900715876286496),(1510,16926990841650492131713038),(1512,138554572243023),(1514,116009685147786),(1516,16913399932),(1518,29319808829436374502596625),(1519,29319698112935438443741216),(1520,65289927079803932852248712),(1524,102816284008602),(1526,869290946491195534),(1527,123615100291544634567647238),(1529,96768768483467),(1531,11806479223652350337056),(1532,12214255663),(1533,114859759342597481028821024),(1534,117269494144196338226946082),(1536,1040428282691068039),(1537,8523310101641565421703),(1538,122407096840658888262115334),(1539,122105197422654854925770786),(1540,102816485294234),(1541,15436529718),(1543,13651153631026661310546),(1544,1040428282691272873),(1545,16107618358),(1546,1139531114798768285),(1547,103366643761299),(1548,7870367244415686452791706793541649),(1549,1080925489730166817),(1550,12987070831177367224400),(1551,12654903332112488210463),(1552,124807925784691),(1553,57128423418805974448898184),(1554,120960977551507),(1556,10551947455322220896270),(1557,1121523865061097589),(1561,76169411027715291604025498),(1562,9298023808193931911324),(1563,98416425255046),(1565,1035946125889290374),(1569,1966309),(1570,69823878784448976383066262),(1571,1040432681274695830),(1572,788210208669253766),(1573,58337496812368794716569736),(1575,1040450824424702118),(1576,871582330290318916059782643791),(1577,544759813427198308464242081834),(1578,111829918476942290041921591),(1579,11437499272096421175334),(1580,128107534688406),(1581,1445686270402904102),(1582,1040450275608436886),(1583,11843354684208932642848),(1584,96718677547955175890878481),(1585,475405548486222123813044486174),(1588,12617969311018801094687),(1589,62871706577752443885592712),(1590,1134986279256858705),(1591,102265051004955),(1592,1080966175620202523),(1593,7084207325725359611937),(1594,1966176),(1595,136128400686889749762659555718424179056646),(1596,131953609793590),(1597,15436824666),(1599,26296202859679909463449614),(1600,105557411618831),(1601,96218408665227),(1603,8412584591307564245127),(1604,8855419042361449373723),(1606,8412526042313250930856),(1607,851283145185796126),(1608,1589834447854518322),(1609,85221816000646),(1612,29319845736435318991872029),(1613,864790096045736000),(1615,824256598612434990),(1617,36574286124867380446691360),(1619,1040455773099180166),(1622,102816753819818),(1623,101716571013289),(1625,995415378779332754),(1627,139103389049005),(1628,842269349196808334),(1629,129757540212911),(1632,9150566928848098377817),(1635,12986944725439192760337),(1636,544759510679549847462585991314),(1638,1017933375103950986),(1640,950361788171845811),(1641,1040455770549117063),(1642,792729753027223687),(1644,1085463728873414795),(1645,96768768532615),(1646,1040432681274704047),(1648,132506319184045),(1649,9150666051479267508390),(1650,15839543435),(1651,5111711971772808855189187672096916),(1652,12987016787981905813536),(1653,65289410557456870878118033),(1654,65289410719586457463455889),(1656,1085492868750647441),(1657,4381495708741934918596408827347078),(1658,1117024664621359272),(1659,138553095594014),(1660,385054),(1662,614090803558139179633424572587),(1664,119859250315291),(1665,123617129618052973334986786),(1666,64986515114354248252702858),(1667,1135039062660710570),(1668,8412526041763293757582),(1669,8412584591307564245134),(1670,1116991675178483832),(1671,13557440685),(1673,981870491076845706),(1674,792729752825946256),(1675,68915893012529460567990440),(1677,981886983751221391),(1679,124806650757288),(1680,8412557571359201657000),(1681,1026919682631073959),(1682,9866182799),(1686,9150404784419448447030),(1687,8043694750228364476572),(1690,1012654900665982928595003260938),(1691,33853944758281041174921250),(1692,120410617634955),(1693,1085463728873414798),(1694,68915671624569631903293594),(1697,842273747041968275),(1699,85222285762590),(1700,8412710711340798935190),(1701,9150553451042148909206),(1702,72845455256526777952116878),(1703,101167351849095),(1705,37781108803955435071840278),(1706,1085494515534741673),(1707,8117432186925086769185),(1708,1135039062660751530),(1709,136352327729185),(1710,1040432681274720431),(1711,120406858768467),(1712,69823878640316744065187990),(1713,1040437628540108969),(1714,8080516174183870578843),(1715,1040437629345456297),(1716,11437499272096421175318),(1717,8375664084311025746090),(1719,846779546028318867),(1720,1026919682631098536),(1722,98967590600782),(1723,828762948898177171),(1724,981886983817388059),(1726,105565598990369),(1727,1022419930287661190),(1728,132504104607790),(1729,1035926881885814886),(1730,86446239720617418101612566),(1732,12987052816778924785689),(1734,824242854582894678),(1735,1121523314097250473),(1736,138553633153194),(1737,1040455773166362759),(1738,1116998272918429726),(1739,968367938397724810),(1740,786479),(1742,5111707026057354508643886771110033),(1745,118761685672083),(1746,309519768837001462063827255318),(1747,10551749296938616569873),(1749,1666447868389384290),(1750,1288112508703596570),(1751,66497856869815823421882521),(1752,122408351372412926619615298),(1753,1135039062660833455),(1756,65288746582760457151651976),(1757,123315045737123898500644930),(1758,842259452384034894),(1760,11806461178467179749408),(1763,9298276025712023183453),(1766,6973711533059362496566),(1767,871585959133831136440144814112),(1768,13651113095329869389874),(1770,1425487),(1771,43221496398194943306489878),(1772,16643981359),(1776,10551758312384275669018),(1777,12986944727088460570656),(1778,188022327369750),(1779,12550758446),(1780,96768164479022),(1781,7121285482350571135129),(1783,138553901154351),(1784,2398346971400487747601),(1785,9150666030035837517881),(1788,842268248410013742),(1789,12986944725439192760335),(1793,96718677800160054364004384),(1794,1884207),(1795,1884334),(1796,16106913871),(1797,1884256),(1799,869295894763380881),(1800,1966127),(1801,132506319282349),(1802,10551893420373096783894),(1804,29319808829440772280672285),(1805,8892357563211104788625),(1806,12654858277971051143182),(1807,129757070311563),(1808,828762946549137542),(1809,9298239962829606625341),(1810,8043627195683057139855),(1811,37782289463144991374442527),(1812,160950341171321142648986877966),(1814,206716307021912),(1817,66497856833787026402918545),(1818,119857237680263),(1819,6493974569610130817105),(1820,986391133134307406),(1821,20771215915288153484462613428554760226),(1824,8043618185727237677083),(1825,66498483964537087903039633),(1826,5132014178744612506526785484234889),(1827,66196547657538609962229900),(1829,986374640459890766),(1831,916113412467674390415538610231),(1832,1044962121572728967),(1834,62870046285209169762017416),(1838,1116992768381034553),(1839,74960116241692341310070841),(1841,1080962878159519856),(1842,64986551913254707258335368),(1843,10551803340134145040398),(1844,64684246315537051739750414),(1846,1117012018962522312),(1847,131953878229050),(1848,10551974491763392094230),(1849,1966254),(1850,1080944184179867727),(1854,9150422813660022513722),(1855,1116976276981882958),(1856,1022435325195247754),(1858,1135026959375114318),(1859,1134992874514653262),(1861,9298239962829606887517),(1863,869293696008462448),(1864,96768432914478),(1865,1581103),(1866,66498041368780108440174737),(1867,1581086),(1868,8043649714780571410522),(1869,284753715345052498618726211606),(1870,564565645203929936007949082760),(1871,10551893412126692392977),(1873,864776895597092923),(1875,309521584070576445756839034909),(1876,66496823744058005491163275),(1878,1040455770481967273),(1879,1040455771018895529),(1880,16644882552),(1881,7121285486749087408281),(1882,8855401009271242760281),(1883,11585046203638290464813),(1885,7121294487350735511648),(1886,188030850195478),(1888,129756130787467),(1889,74962256293718160435437736),(1890,309512515282083774287235506190),(1891,16913318012),(1892,1040432681274703918),(1893,96722588789153246367678496),(1894,8486484127351483146333),(1896,1135043455740772441),(1898,11584825526706189361181),(1900,6936818045460960985222),(1901,96218878623889),(1902,1117024663345430617),(1903,968376736571383955),(1904,1040432130981806131),(1905,6936818045460759527558),(1907,55616380669045303061651592),(1908,945838393240854617),(1910,124259512213643),(1911,56825306493165181198278796),(1914,1139531116342124698),(1915,1035933474257379361),(1916,76471457997153916479946886),(1918,65289853400914029070958728),(1919,37887480728195765903539943364824760456),(1920,6899906538516784431238),(1921,1288114707659669518),(1922,16107651130),(1926,12765709902292852555850),(1933,1121514518809354390),(1934,1040455772025577647),(1935,26297162157915291007500302),(1937,1400667868462891030),(1938,132503030800430),(1940,8855274888140710928435),(1941,102815478431790),(1943,1116998272918601785),(1944,8276094665860160089353458796740640),(1948,1139543212044017839),(1949,103366643810350),(1950,68915745429563624255717533),(1951,123314123386405015691821122),(1953,139102248337608),(1954,102816082632846),(1956,56826413324833400894414988),(1957,8043613682685285965914),(1958,842273747780182166),(1959,26297162157928485549760526),(1960,16644964472),(1961,1425521),(1963,12618009843414642122777),(1966,435807185773817442327222927495),(1967,71334740861516985543000203),(1970,1121523313090437255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4467984ef0a71 0x27cc0c188b70a92 0xe405583870336 0x20d45738075007a) (w 0xc2445480a11166 0xfc45b89f3113e 0x10f203ac0a70056 0x1d4039807106ca)) (q (w 0x22a44f9819b116e 0xfaa03ac0a70612 0x66c074812d136e 0xd941f540a793e6) (w 0x1d40c68071014a 0x28418488a9014e 0x26fc4f9819b0056 0xd0c52d402b8fe2))) (q (q (w 0x2862ca8db280eb 0x29e0f58243042d 0x237c055cb670ce5 0x2aa10bcf2f122e) (w 0x17bc34840ab869a 0x1cf437686e9074e 0x87c21180230822 0xca43bf8326843f)) (q (w 0xdbc1b8800a8487 0xc262198c4e85a3 0x25921b2c6a51825 0x222c247835901ae) (w 0x245469c88568823 0xbd425f8ae30a56 0x10ce45b8411091e 0x2bc05889b70395)))) (q (q (q (w 0x1e428580290aaa 0xac0c9819501e2 0x16243b58979106a 0x11dc48a89810a1a) (w 0x5842be88a508de 0x2034219814102ba 0x104444684bf0056 0x2c64238559116e)) (q (w 0x1dd46a486e71b59 0x22cc05885890ae2 0x229441a89150a1a 0x104425f802b02c2) (w 0x2032058c559116e 0x12fc423843306ca 0x72c0a080b08397 0x22940a589148163))) (q (q (w 0x1044058855102c2 0x1172058c4bf116e 0x162c2c48ce90a3e 0x22e20e5c76b0f6e) (w 0x165460543658c0e 0x284c0ca40b18162 0x1ae43a58087018a 0x40c39c8a2d17de)) (q (w 0x159426c40ff81fe 0x2c942c6845b01fe 0x22ac42a88b51122 0x2c4061853d0056) (w 0x171c1fe890081ff 0x190c3528671101a 0x262c27b84a5131e 0x3fc3b5876f0ea6))))) (q (q (q (q (w 0x165435488bf144a 0x22ec1b280b10186 0x3fe45988a70c06 0x169c0028ce10425) (w 0x12ec425898f12c2 0x31e45ba85cf080a 0x165417e882d045e 0x3fc203840f1172)) (q (w 0x3fe05880c3116e 0x36c469687851711 0x8be45f88ab116a 0x39ba207c31105f1) (w 0xb6454d88c70d52 0x2f22219c32d0656 0x1d743ab876b170a 0x2b6460e44778ec2))) (q (q (w 0x11dc29f847b0902 0x1e5c72744778952 0x11de2af847688f7 0x122611281dd1999) (w 0x31d226ccdc7128d 0x13be39487710b12 0x14e61268a3507d5 0x14fe51e8ab711e5)) (q (w 0x243a2a4cc5f1b81 0x179e65d85719baa 0xe022f7c607121d 0x32ec02046e99352) (w 0x1bfe1638dd48ddb 0x179e2d285a10bcd 0x7d45198cd114c5 0x1c2c4fb86e88e7b)))) (q (q (q (w 0x397c39e82d918ae 0x7e42b88767116e 0x1aa42f7894d0b82 0xe942d285a30b42) (w 0x221c64d85e711a2 0x1a940fa81f303de 0xd3428a861883df 0x7d6089892283e7)) (q (w 0xc520f7c1ef1885 0xc56087836d0a66 0x7be0f786ad1885 0x1e40788f031a8d) (w 0x168663988708ae3 0x168e4c281510ebd 0x16602c80630309 0x25c22d2c1c31d51))) (q (q (w 0x28f446145e7836e 0x307c27c453f8a7e 0x1ba60e281848bdf 0x1660cd805913e9) (w 0x3b0219cc3430671 0x320a39ec06108ea 0x347c70880410406 0xf0c1e383c50b62)) (q (w 0x16c4af873d1992 0x7140ac806102b6 0x1a722d8c1ef1322 0x1ba423a8e73057a) (w 0x60c1e183c50016 0x7bc4c8806f038a 0x45408c81250b62 0x102037c24d0006)))))) (q (q (q (q (q (w 0x8b41198e110bf6 0x16c60f78ba0824b 0xbfc2ba86650645 0x132c1c3469d90da) (w 0x93444b869c8dd3 0x1a743538bc48d3b 0x10dc03b86ab14be 0x61c0c1804307fa)) (q (w 0x15c005806b038a 0x4942d8818300da 0x4540e28119024e 0x7bc037824d0006) (w 0x4fc56582d080af 0xc08a81c500ae 0x15e0f7806f049a 0x7141f582b71ce5))) (q (q (w 0x1de15e8e7280db 0x7141f5806d0016 0x45402b80e90246 0x15e0f7824d0006) (w 0xaf42fd820312bd 0x15e02b85b11ce6 0x8b411982951ce5 0x16c40bb82d1027e)) (q (w 0x18402d81c5078a 0x1dc1f5406d83de 0x10a03bc1c506e2 0x342c1b789d310a2) (w 0x38444b780410536 0x1dc0f781c512be 0x184036811900c6 0x1bc02b805b02b6)))) (q (q (q (w 0x10e1268003022a 0xbfc19184ed0cc9 0x4840058cc9070e 0x2cc05782c907ce) (w 0x1dc02a805b038a 0x15c0ad815900da 0xc08c811500de 0x7bc35386ab049a)) (q (w 0x2a44e9800a80c7 0x7bc0e283eb1c1e 0x2a40938c4a8153 0x15402d81c500c6) (w 0x1bc02b806d00ee 0x10c1268003022a 0x1562ca88ee8087 0x179a021c6ad0085))) (q (q (w 0x15e33986770c8a 0x18e200844b0fdd 0x2642036c1ef0809 0x7bc55e406f83de) (w 0x2a60f78b0080ef 0x3208ac1ef0f19 0x7bc005400d83de 0x1e0f780068017)) (q (w 0x25d2092c1ef0a55 0x7bc44f412783de 0xade0f785348467 0x15da1f3c1ef10f5) (w 0x7bc5bb440583de 0x14ae0f787ba886f 0x311229ac1ef0ad9 0x7bc643456d83de))))) (q (q (q (q (w 0x179e0f78bb28aef 0x3482332c1ef1919 0x7bc69e469d83de 0x1d7e0f78d168e7b) (w 0x35823b0c1ef1a91 0x7bc4b2477f83de 0x1e360f78d708f03 0xffa3cbc1ef1731)) (q (w 0x7bc4f643ff83de 0x1fbe0f78e1a8f77 0x33c23f8c1ef13c9 0x7bc77f484783de) (w 0x21b60f78d089097 0x136a43dc1ef1435 0x7bc27144db83de 0x22260f78f3c89c7))) (q (q (w 0x10f2136c1ef04d9 0x7bc691443d83de 0x19a60f786689117 0x1642446c1ef16e5) (w 0x7bc55c459183de 0x1b560f786d4912f 0x2d4a3c1c1ef0f05 0x7bc267489f83de)) (q (w 0x560f78014899f 0x8d2066c1ef0199 0x7bc722423583de 0x22de0f78e9c914b) (w 0x1042168c1ef05a1 0xc3c47041ef83de 0x3ee07d88268823 0x116c08e8c77023d)))) (q (q (q (w 0xb161628a2e904f 0x22f61f883f3181d 0x61a468c6a51209 0x169a487c23302ae) (w 0x263c5258ce10df6 0x23122d3c4bf0b2a 0x23e237dc54b15f6 0x1f0c45e85a71e1a)) (q (w 0xd3437d87210eba 0x1a9446e8903120a 0xfc41f786ad0d52 0x2bec13c8b0687df) (w 0xfbc47d45a7874a 0x6bc35688dc87df 0x380c3548902917b 0x1a94356890511ba))) (q (q (w 0x1f541638aa5118a 0x1d6c03c80810e56 0x23dc0828de51e9e 0xfb447d88bd07de) (w 0x23d21f7c8f507e2 0x231644788bd8c16 0x13b426743ef87de 0x16145ba891d00da)) (q (w 0xfbc41d44cf8b2a 0x23f430388f487df 0x23f21f7c3ef0b0b 0xfb424e48f98c0e) (w 0x180c47f449d87e2 0xfbe47a83ef11fb 0x32dc756888b19c5 0x28412886a30f12))))))) (q (q (q (q (q (q (w 0x180c47a40a18b2a 0x133c2c2478991fe 0x289c44849058f12 0xe4468f4915893a) (w 0x277a2f5cb350bd6 0x231447a88f90b2a 0x23e63c483ef1156 0x93446e868911a1)) (q (w 0x245428a83ef1156 0x3342c24915893a 0x6bc3c489150686 0x23ec41d890511ee) (w 0xfbc455824d11ba 0x23e44814789918a 0x259c47047898f12 0x165420180cd05ce))) (q (q (w 0xfbc455860b111e 0x100e35488f50f12 0x161a3c4cd6b11d1 0x100c2c245878ab2) (w 0x23fa201c8f511fa 0x311c354888f0c0a 0x145c48187f706da 0x3af427b849d01e2)) (q (w 0x22ac1f883ed11ee 0xe8c76a43ed87de 0x112c05485508747 0xb1c74f87d4893b) (w 0x6bc6238cdd01e2 0x22ac12688dd1076 0x13de2c288fb07de 0x13dc1a186fb11a1)))) (q (q (q (w 0x20ec0d7860311fe 0xfbc455824d11ba 0x23d445e888f11f6 0x18dc3cf872b0dce) (w 0x100c1f883f305aa 0xf7c50f819687e3 0x296a1f9c72b0dce 0x17ec52882a100f2)) (q (w 0x2d04088871f04a6 0xd0c1f9875b07da 0xfc45108d5d01e2 0x93446e883b035e) (w 0xfbc455820d11f6 0xfb62c288bd111e 0x75a1f7c0f11dc1 0x82c7768f0102be))) (q (q (w 0x7ac2ec890087e3 0x53c0ca44038bfe 0x3cc69a44f7810e 0x1fd43dd40f387da) (w 0x16164d580068a2f 0x23aa1afc35f0f19 0x208405680f10c12 0x8c411b80410b2a)) (q (w 0x1c3c488e9040a 0x93452a89370b0a 0xf6a102c953073a 0x3c411bc19312f6) (w 0x75c51d81a70672 0x271c4578a410fda 0x5046bf876910be 0x9340ac815d02aa))))) (q (q (q (q (w 0xee41de820505e2 0x1ee41ce817302f2 0x26240ca417392a6 0x19d432481b482f3) (w 0x173c2e141d78cee 0x10642c18bd50152 0x112c03640a9967a 0x84418484b50f2e)) (q (w 0x1b2102ca951612 0x30244364339896a 0x16161288f451972 0x762304c36300d9) (w 0x12e407346498986 0x15ec270876081cf 0x111e22381928973 0xcb421d80490605))) (q (q (w 0x1b9c3888b37175e 0x70405d430387da 0x15742ad86528177 0x5bc31e457b87da) (w 0xb540fc8595148a 0x1af44c583290656 0x2b24585889682df 0x225c62e46538b2a)) (q (w 0x160c32446fb80da 0xddc48446498a0e 0xdde6cc860b1d0a 0xddc0cd8ba310c1) (w 0x17d438184430d5a 0xf9c352804107ce 0x9c25284bf0cfa 0x225c41682fd0a16)))) (q (q (q (w 0x2c4c6c98aad0a1a 0x165400185830832 0x95c101878c8007 0x33f21bbc6a519fa) (w 0xa421f3c3fb0d4a 0x1ebc49987710ac2 0x31d47a8867116b6 0x66c34a818b009e)) (q (w 0x174411d8239026a 0x29142e383e70f1a 0xbb4068864306ee 0x2a64433861f131e) (w 0x14ec28683590986 0x11a4351864903b2 0x17e4381846d089e 0x194c37d83fb08d6))) (q (q (w 0x62e00185951056 0x2426188330229 0x380c46a42398b2a 0x25ac47688bb12d2) (w 0x1bec25b85068477 0x17d47084359912e 0x94c38183778082 0xc11c81d900ca)) (q (w 0x1962ca835908d6 0x113c12983770bc5 0xdde2ca835908d6 0x76432484c30cf5) (w 0x11ac001806506ee 0x1960c5859506b2 0x1094287865108b9 0x28a43b5858b0ec6)))))) (q (q (q (q (q (w 0xfb42af86df12f2 0x5432f898e8317 0xb54321863c802b 0x1d5c23e8f5686b3) (w 0xe2c51743778dc2 0x35dc0ea43e78b1a 0x1e40a08584889f 0x2cc2236cbaf166e)) (q (w 0x106417e453b98b2 0x23b2001c0030062 0x92c4be40318c4a 0x28e46924561877a) (w 0x1b7434846499e8a 0x21240dc8e23032a 0x1194375465192d6 0x21e4328817117f6))) (q (q (w 0x1b7c51486d91c46 0x20a44b58af10442 0x6544bc8721178e 0x194413283d31092) (w 0x6544bc8721178e 0x250a0b8c84907a6 0x119641488490346 0x2eea328ca210081)) (q (w 0x25aa329c8ed0c5a 0x194c2db867b8d4e 0x16de46a88291092 0x1a9c4b580471285) (w 0x20a4424894f10f2 0x57c0ab88d505b2 0x3c6c6f9465387da 0x1c8459b8497124a)))) (q (q (q (w 0xe8c38d87130d7e 0x200c32988ed0372 0x37406a81410b6e 0xb640ab88291092) (w 0x288445d815f11aa 0x125e4af80db01aa 0x244a329cab512bd 0x125c34ac0410c16)) (q (w 0x6a465144978ca6 0x14bc4b4894306a2 0x250a329c5590a1a 0x257a36cc8490352) (w 0x13b403686530fe2 0x2124401863f0c86 0x2b8c3c0810901ae 0x1b7626284970aa2))) (q (q (w 0x1624424838b1225 0x125c2a885591d6a 0x22ec36e8925098a 0x2ebc23f89128df7) (w 0x1aac476471f9092 0x20a463882630f73 0x23542ac894f10f2 0x23b23eac3ed1286)) (q (w 0x1fb61a1837315f6 0x70c4b5803f027e 0x1f5477a823301ca 0x23542a889790e42) (w 0x131424b8ae3056e 0x4fc39587ec8fab 0x70c3ba896b007e 0x162c77a823301ca))))) (q (q (q (q (w 0x1f5459b871f18e2 0x212415b88d50ab2 0x154436e89251286 0x1c7e262849715c6) (w 0x1f843eac1ab1225 0x1bec42481050e3e 0x125c2a885591286 0x22ec36e8925098a)) (q (w 0x23b401f8a2a8df7 0x3940d681af0fc2 0x8cc4018943056e 0x66c42484650db2) (w 0x125c2a88ae30df6 0x272431f42b7898a 0x71c675813f01ae 0x212a37dc03f01ca))) (q (q (w 0x4ac7478e6300e2 0x4ae0e3836f06e2 0x25da38fc4e90c7d 0xf0c1f5880d0586) (w 0x4ac21e80d70e3e 0x71c072803f0df6 0x19dc2da821e8257 0x28a44c580fb09f6)) (q (w 0x193432787110ea6 0x1dac3b6876f0716 0xd444488b970eea 0x15644a788790db2) (w 0x3ee1f68849020a 0x4ac3f081ad0fa9 0x8cc4b580fb1006 0x15645718ef50ade)))) (q (q (q (w 0x235426284970aa2 0x2494424810512d2 0x3ee36e8edd1286 0x119457e899b1121) (w 0x15644a180fb1052 0x235426284970aa2 0x2494424810512d2 0x3bd44b540fb8dba)) (q (w 0x6bc2a4862d074a 0x21244a180fb11da 0x131424b85510ab2 0x25a436e892511aa) (w 0x152477a862c81f7 0x1cac45d88ed0476 0x4ae4b488910eea 0x3ea0e3c25d1345))) (q (q (w 0x3ee0e388bb056e 0x1c3430f85e10735 0x13142ab80fb000a 0x18ea07dc009092e) (w 0x1e1c2e541c784ba 0x249432c8802843f 0x257a11dc943035e 0x11943168c711502)) (q (w 0xade12688ed11aa 0x10f41978edb0ee5 0x3440e18ce70ae6 0x9340028009186e) (w 0x37c24b8ef505ca 0x16d64c3895e865f 0x398c3b9899d12bd 0xadc1978d250b6a)))))))) (q (q (q (q (q (q (q (w 0x3ec0028009186e 0x2cea15bce7305ca 0x31c42a889430ab2 0xcbe3f089131092) (w 0x6ac15582af14d5 0x2041d289e10812 0x25ac4768943020a 0xcbc77a81c51092)) (q (w 0x143f08a8f0336 0x235424b894f10f2 0xcbe1f688bb1226 0x66c0e18d531051) (w 0x20a42328d528b6b 0x4d401f890f0c77 0x30dc06882d50b6a 0x16d642480050012))) (q (q (w 0x156421e81c90255 0x154429b84651286 0x25ac29a8ef515c6 0xcbc42481050b6a) (w 0x2461b80d1092e 0x22ec46a80df000a 0xc3c18081ed081e 0x249415b80fb05f2)) (q (w 0x1dc46c489428257 0x2d14194847d0e1e 0x1564355896906a2 0x249448988d50aa2) (w 0x2a1462841c99006 0x15443b885591286 0x23b41a583290e1e 0x125c45d861d0392)))) (q (q (q (w 0x244c07d80df05aa 0x7260958803124a 0x25ac54284ef15f5 0xdec15c86a30376) (w 0x178465782971cc6 0x154465383430ab2 0x257c623820d0aae 0x30dc24b824d11da)) (q (w 0x235406f80050012 0x39cc0e482e50256 0x30dc2b6895e8257 0x72606f80050012) (w 0x2122095c4970256 0x125c0e442b78c76 0xc061288e7285f3 0x39cc2f28d670b2d))) (q (q (w 0x226473185ff0602 0x37c57182e901f6 0x316c1ed432f892e 0x15f427386850686) (w 0xa5c4b481f90b72 0xb544148c35131a 0x23b44b588bb0ab2 0x21221bdc597073a)) (q (w 0x5ec6b5843d0476 0x2f046d9837b0ac2 0x39cc476862515c6 0xba451180d101f6) (w 0xbe4197891305de 0x2461b80df0256 0x4ac1808497000a 0x39cc34d8bc085df))))) (q (q (q (q (w 0x125c06f8a2305de 0x182c56042ef8256 0xc06493896885f3 0x3692197cc7102e1) (w 0x69e1a580f7034e 0x39ca1bdc1090ec1 0x244a207c4971782 0x154221ec49705f2)) (q (w 0x10f406f82ef0d3e 0xbbe07d8497081e 0x3844328412b8256 0x11fc4eb440f92be) (w 0x93445d83e706ee 0x8ec54281a911da 0x249442489131006 0x27e45d743779286))) (q (q (w 0x8741a282850dee 0x25ac57d83a5160e 0x1b221ec94f0d46 0x8cc2a88063097a) (w 0x39c44fc83a2897b 0xd0c615863289df 0x25ac3908da50f86 0x12f42e986a3087a)) (q (w 0x23b40d784ef1052 0x3b74653858f0d56 0x250c24b80050a1a 0x3ec17788d505b2) (w 0x38444af8925020a 0x11fc1f3443d83f2 0x4144cc81af032e 0x11fc70e84fa89df)))) (q (q (q (w 0x4141f3853588fa 0xdc41b78e6287cf 0xfc184813e8a6f 0x119407284bd038a) (w 0xb0c14b82470a6e 0x23b41f381ad0fc2 0x125c0fc843d09de 0x250c49288491226)) (q (w 0x1044af80fb06ee 0x161c2a843099c22 0x13e427d84a508fa 0x25ac0d785a6887b) (w 0x3b7435586a311da 0x1dc44fb8721087a 0x1c3c38588730eb2 0x4147088309065a))) (q (q (w 0x244c24b894f05b2 0x250c492884911aa 0x257a184c0fb05de 0x41c20744659442) (w 0x4ac1bb83091176 0xc2663885b68257 0x141429783010ca5 0xc2477a82330826)) (q (w 0xdec4a888031176 0x257c2a88ae30ada 0x125c004812b0982 0x4ae42482ef01f6) (w 0x6ce4d981b30b11 0xbbe6e0897b175d 0x2400281551df1 0x23546448b288613)))))) (q (q (q (q (q (w 0xbcc2328694881f 0x3e45704107820e 0x200c4a18925150a 0x13343408d4a85e7) (w 0x12c07987510962 0x1b9c3ae81950a86 0x2b8458287750ed6 0x44443b850d0366)) (q (w 0x26cc17984f50986 0x24d443c80b91052 0x93447681af0256 0x41c40189431092) (w 0x352c43e895e8097 0x130c08888770d02 0x108c2bd40f3820e 0xd6c56387930cee))) (q (q (w 0x1b844c5894f12d2 0x25e43b587630b12 0x1a8c0d7892508b2 0x25ac18488d506a6) (w 0x25e4390876b0ec6 0x3cc4928a8508b2 0x6bc08388030096 0x4ac49a824d11da)) (q (w 0x25aa025c9431092 0x24d42af80f38d46 0x17c40f0818a820f 0x2ed439b878b0f42) (w 0x1a8c4b58b0308ae 0x16243a785130a1e 0x291c514876b020e 0x253c59b86df12f2)))) (q (q (q (w 0x24940828943126a 0x1ee2083c3ed0cda 0x250c0958107035e 0x41e424804b1176) (w 0x4fc06c80d70e3d 0x26f401e83c71dce 0x4460f681c501ca 0x25e43b587630cf5)) (q (w 0x62e3f081ad166e 0x3b9c09c8bb913b1 0x197c3308d9d01aa 0x1e0c73182ed0646) (w 0x714072818b0222 0x41c76e8e191052 0x22ec09589351286 0x62e42489250096))) (q (q (w 0x2a3c1f580d504e9 0x62c0f58e0f078a 0x20a40e280e5000a 0x250c0838edd1c32) (w 0x12c45d812b126a 0x15ea0c5c849124a 0x19d42c48763060a 0x25e4210898b0ed6)) (q (w 0x285458e8b170dc2 0x19aa0d9c105166e 0x18fc01f84ed080a 0x35406d80dd1096) (w 0xb24038818d0306 0x1e0c0d981ad0fc2 0xd0c1b8836f0a6e 0x25a44a781c50316))))) (q (q (q (q (w 0x3b7470c882901ca 0x4ac49a8943020e 0x2124492804b1176 0x37cc0d781b28317) (w 0x25a445d894f11da 0x6a41a881b2838b 0x3b740e2818b1006 0x253c492810712d2)) (q (w 0x250c424812b126a 0x15ea083c04b1176 0x16243b18305084e 0x262c3b586750cee) (w 0x2c7458c86e112f2 0xe0c46a418b8326 0x15ec16a870d061a 0x163432184270c7e))) (q (q (w 0x262c3b586750cee 0x1b7c370897913ee 0x130c4a78009000a 0x250c2af8969020e) (w 0x126a0d9c12b126a 0x27ac3a484f700f6 0xfb42ad842d0e66 0x7145928912838b)) (q (w 0x24d44a788790b1a 0x190c0e341c588aa 0x7143b7898b0cea 0x141c03781b3032a) (w 0x3dc40184c301e2 0x24d44a189690316 0x22ec424894f0256 0x244a0d9c1070096)))) (q (q (q (w 0x250c4248935161e 0x1a9c6f941c58256 0x7142af81b312d6 0x12c4a1812b126a) (w 0x4ac1c380ce8367 0x1bc0d687e100e6 0x41c26181090a0e 0x68c41481a91006)) (q (w 0x6cc0cd89431092 0x1e0c29b8110838b 0x1f8441481c5078a 0x6b40d188ed1006) (w 0x21240d981af0352 0x42428341119286 0x44428689830367 0x150a088c1070986))) (q (q (w 0x1b7c5af8a4708ae 0x157c0c98b210e9e 0x25ac0d4851f0a4a 0x35c08486551006) (w 0x2e4286850701e2 0x250c4248935129e 0x4ac08384c309ea 0x1d8c07940b98222)) (q (w 0x3dc0c989790ed6 0x14cc0d940f38352 0x44405c80f31006 0x12c45d81070986) (w 0x250c424812b126a 0x2e626180e08097 0x1ada079c3ed0a21 0xfb435c410787da))))))) (q (q (q (q (q (q (w 0x7161f688828223 0x1cda0e3c3ed07f1 0xfb451641e187da 0xbce1f6873884eb) (w 0x2e0a184c3ed0d61 0xfb4602430d87da 0xfd61f683f486a7 0x2dba1fcc3ed17dd)) (q (w 0xfb46d8442387da 0x115e1f68dba88ab 0x2e6a023c3ed008d 0xfb44f5445987da) (w 0x125e1f686ee88cb 0x1172000c3ed0001 0xfb4063445d87da 0x126e1f684d0818f))) (q (q (w 0x1252258c3ed1e7d 0xfb4047449587da 0x130e1f68f30811f 0x1f2131c3ed04c5) (w 0xfb471d407d87da 0x10b61f6842c899b 0x15aa0e5c3ed0395 0xfb441344d187da)) (q (w 0x13b660d88ec87db 0x2b4a0b9c173142d 0x2402144ef82da 0x6ae0d681aa8087) (w 0x3262288c6e91965 0x6a432c45138346 0x14960f885608a3f 0x14de08289fb166d)))) (q (q (q (w 0x15866ca8c631099 0x15422b5c2db0659 0xc2413a457b897e 0xb6e194864705b6) (w 0x6bc47986ad17a1 0x161e48c884f1292 0x1e5a2d3caeb11e5 0x182c0df45b582b6)) (q (w 0x9342d345b791b6 0x23a42ca8dee8b4f 0x1e416f45e591b6 0x9cc1c681411552) (w 0x2fa40b98789073a 0x179402082510726 0xd0c46d82f1049a 0x2a945bc81be85bf))) (q (q (w 0x25e4427819500f2 0x9cc0a083db0e42 0x92c4aa8a17073a 0x1022f2c24d11e6) (w 0xcea2dbc37d0b6e 0xb3e1788937059e 0x1c841ee82a11549 0x27fc0c9805b12f2)) (q (w 0xe7450b8d430282 0xcec16780f104a2 0x93447982f1126e 0x179444342518b6e) (w 0xd0c16f836106d6 0x946427837d04a2 0x94612885a7109d 0x236c41781551db1))))) (q (q (q (q (w 0x93447983a1075a 0x7045ef42cf873a 0x2c9a0e0c09918da 0x356414b42df8126) (w 0xe040268382875b 0x169e36d83dc809b 0x23b43168c710372 0x19c16941b991aa)) (q (w 0x103a2dbc2531a1e 0x31d21a5c34b01ee 0x120c08884990636 0x6416c860709ee) (w 0x244c0c980fd032a 0xde449a887904b6 0xf6c1a28dc10e2e 0x1c6c35f87130e42))) (q (q (w 0x322446a85a71556 0xad403d84648033 0xd241a280190d6a 0x6540c983db050e) (w 0x1c6c38986bf0e42 0x21e44a78aab0b4e 0x162200ccc8911aa 0x1d4c3b884f91abe)) (q (w 0x126a18dc7210e52 0x163421480130aba 0x1dc408f811d0b12 0x2c64024870f0da2) (w 0x3dc0d48bcd0652 0x4c0a783ec8093 0x64c4eb85890b1a 0x1b4435f8771023e)))) (q (q (q (w 0x2c12009c0f70352 0xb840a7855d0c5e 0x1b343808309038e 0x2fc26e80e30d96) (w 0x47c08e842f002e 0x31a00bc3050352 0x6c2ae842705b6 0x275c2c4858d029e)) (q (w 0x1b4c4bc87750326 0xcac18280170d9e 0x1ebc3878a870cee 0x6a407b80490026) (w 0xd443fc40138a4e 0x3a5c3ff4017922e 0x762024c1a90236 0xa7414d820f04a6))) (q (q (w 0x31e73a8864817f 0x6b43f086030fad 0x2184071c6ad145e 0x4762ca89608237) (w 0x31ca08fc0930d2d 0x180c27682c717e6 0x2cfc30580410236 0x10427682c71802)) (q (w 0x46c59f860b0c06 0x213c0d788f28237 0x36c3a0800c835b 0x1ac639429b85da) (w 0x17240cd80b30e86 0x211c430811f0956 0x145457b411f90c2 0xb861298e1e85b7)))))) (q (q (q (q (q (w 0xc02176c2c31801 0x22ea180ca030c06 0x28241ef43059e52 0x54458788de87db) (w 0x3dc58c4429874a 0x3b1c3038ecc885f 0x2f4474244999d0a 0x10ba24dca0d0abe)) (q (w 0x267c623435186a2 0xd4616c8350885f 0x12ae55589db1b81 0x2c94216c4650859) (w 0x256c35f877109ee 0x65a26ec55f110a 0x162c13a847f08ca 0x13de35f87711bc6))) (q (q (w 0x1ebc1ef81b50ce5 0x9d227bc4f70e52 0xc7402044f98e62 0x84420c85c48a4f) (w 0x43401c83188b8b 0x179630184ec8b93 0x47a2f8c0eb00d9 0x1ab408b411f858e)) (q (w 0xa024c0490ff2 0x1ecc13f41178f8a 0x18963568c748c3b 0x383c75d40498092) (w 0xc4c51b462d87d6 0x18be1e1806b0306 0x19431dc50305f9 0x43402181e48c8f)))) (q (q (q (w 0x79453a8ec08c9f 0x11c423384370f8a 0x1bc03980ad016e 0x18f20f2c03d0a62) (w 0x211c0f284e904ba 0x3bc0be88190a66 0x4d40bb813d01d6 0xf1c73282f70c9e)) (q (w 0x26f401e83711bd6 0x93402481ed059a 0x273c0b440ef8336 0x2d4168888d00e6) (w 0x4b40918b8b015a 0x5a61f58cc901d6 0x5f61e183c5110d 0x5a20f6c6a70b0d))) (q (q (w 0x6240b580cf00b6 0xdbc498805b80e2 0x16a166ce9907d6 0x18b41b7893f078a) (w 0x1240f682cd0abe 0x16e2ac80ef0336 0x79c0c681311565 0x54c30041ed80e2)) (q (w 0x3ac09680b7108e 0x28642b842cd831a 0x5d4037813701e2 0x7bc1668073013e) (w 0x347c44686c71116 0xdcc1a1824d03da 0x56c0ab83eb06de 0x18143568778813f))))) (q (q (q (q (w 0x1e3444582950082 0x55c024836f111a 0x3d740f3417582b6 0x55c0ad809f02ea) (w 0x1564077824d0056 0x1240cd83eb00b6 0x2d414b8096813f 0x222c03685090862)) (q (w 0x4b4091888d0f1a 0x1c403580eb0262 0x27c0c48e9500e6 0x66c02483eb06de) (w 0x1baa04fc55901de 0xd1c1a7861104c2 0xe0433a86710d1a 0x1f0c36087a70f6e))) (q (q (w 0x34344a286c30f3e 0x48e25286ab05b2 0x171c2d585c11b05 0x34344a286710c66) (w 0x1c5c4c583790d56 0x48c2a881411556 0x7bc16c81cd0b02 0x1c445893f0ace)) (q (w 0x1e0c0be8d1f0d8e 0xf1c1e183c50b62 0x156402d809f073a 0x16e077824d0056) (w 0xa2402086ad0759 0x1c44360832d0702 0x2e9c54b87c1031e 0x7bc16c86ab1a1a)))) (q (q (q (w 0x347c363878d1116 0xf0c1e2865d02fa 0x934015839d078e 0x10204fc05b01de) (w 0xdbc07786650bb6 0x1240cd809f07d6 0x2e2c11981ec8247 0x5d60f3803906c6)) (q (w 0x8cc09689cf016d 0x10c0ad81890306 0x124091807102ea 0x48e0cd809f07d6) (w 0x394487853119d9 0x12404f81230212 0x4cc283409f8336 0x5ac777884b01ba))) (q (q (w 0x424072800d00e2 0x138428841238012 0x31aa096ccc90a0e 0x4b40378133024e) (w 0x38cc68f41279992 0x1a9c0b488ef1a36 0x4c428384cb0a22 0x27341b9812701d6)) (q (w 0x9341f5836f0246 0x398c3328f52824f 0x43402186ad03ce 0xfac1b78123024e) (w 0x27c077819b0092 0x2a5c3558d0c8247 0x23ba093c15105b2 0x1b1c68f81270d56))))))))) (q (q (q (q (q (q (q (q (w 0x1e0c74c8bbd02fa 0xf1c1e183c50cba 0x16c04f8123073a 0x16e077824d0056) (w 0x1e34295853911c1 0x934292409f9a3e 0x2e2c1c381ec8247 0x3acc09181e70072)) (q (w 0x3d240ba83b715a2 0xdbc04f807115a2 0x3acc35586a7076e 0x3bc0cd804900b6) (w 0x9b4295839280b7 0x434595409f8592 0x7a40ac862e8247 0x27c1b780e90246))) (q (q (w 0x12402d80ef0336 0x27c39a800c813f 0x27e02d82c901de 0x36c1918a49070d) (w 0x243c06781830af2 0xfc052853300de 0x3a40848e650272 0xbfc5248322814b)) (q (w 0x14c40ad8405070e 0x4e40c1818d0a66 0x2940f4804300d6 0x9341b780e90246) (w 0x33e3028e8e814b 0x66c024809f014a 0x12602d82c30082 0x33a04fc4a50c3d)))) (q (q (q (w 0xb0c02080490786 0x68c312404980b6 0x16c024804e80b7 0x38c63a40499d2e) (w 0x104c03640498092 0x296226879680b7 0x1b0a024c6ad0091 0x2b2067c54116fa)) (q (w 0x3752056c0b508e6 0x1cc0578b3f0126 0xe40cd89f500de 0x2d602488610ffe) (w 0x1b4003841513cd 0x2ba077c07300e2 0x4f407580ef1566 0xe405a85c9026e))) (q (q (w 0x1ffc4fa8861021a 0x250205ac0490336 0x12443040ef9dee 0x48c01c87fe8247) (w 0x8c413641238092 0x203a093c29d053e 0x172409e823104da 0x2acc1b1806d015a)) (q (w 0x48c086813701d6 0x218405a89f50ffe 0xc2056c19b0092 0x4b659f81238c06) (w 0x2184056852d108e 0x2b602480b50ffe 0x2d626081570a9d 0x2b405a8b910b41))))) (q (q (q (q (w 0x110205ac04913ea 0x250c2e78413108e 0x1ffc01f86031c16 0x4c60248b3f10c2) (w 0x182c276811f0081 0x2cfc43081310c06 0x15cc037856f0092 0x27d405a87ff0466)) (q (w 0x1bc675411f8092 0x47c08480e50466 0x27d43ff80b50ae6 0x161a05ac04910c2) (w 0x27d426081571362 0x6b44a4411f8092 0x47c22885a08263 0x47e05a8049015a))) (q (q (w 0x16940c480e90799 0xfc45b413780d6 0x339a0b4c5730466 0x3840b481870622) (w 0x11442d080e50982 0x27d43ff80ad0336 0x386343804910c2 0x3840ad81570b41)) (q (w 0x1244fa80b5023e 0x1e7426540b5815a 0x386200846f08e6 0x299407585a50b41) (w 0x66c070806d0972 0x43c43089f5015a 0x375208fc0490ffe 0x168468d806114a2)))) (q (q (q (w 0x1a1c032811f01ba 0x2b420e8b3f016a 0x1243ff810f0862 0x10047a1411f89fe) (w 0x37445241698996 0x5a4032416b97c2 0xf2c1e4800a82d3 0x4c40b5816882eb)) (q (w 0x27d40cd84ff023e 0x2b420e80b510c2 0x1243ff810f0862 0x224c1728a82823f) (w 0x1945b285bd0682 0x1dc037847308e2 0x66c087811f0a0e 0x12405a89f50ffe))) (q (q (w 0x1de21880ad083a 0x1ffc29688470245 0x47e0248b3f10c2 0x1edc3f18cf7174d) (w 0x18d43cf87c30d82 0x19425282d90c8a 0x1f8a0b4c3a50a0e 0x46c385884313ee)) (q (w 0x4741a682d91ad2 0x5a407881090a06 0x2d41358d7d0ffe 0x5a602481310056) (w 0x5ae23886a90941 0x4dc02e81210925 0x1284237880f0b4a 0x1ffc0cd878f0d52)))))) (q (q (q (q (q (w 0x168443089f500d6 0x5a46ad816b0212 0x2b420e8077023e 0x5ae02487ff0862) (w 0x100407080dd0995 0x141c03286a90942 0x66c0b48d5b02d6 0x2b420e89f50ffe)) (q (w 0x2d403b811f0862 0x1a9409140778092 0x1de03b8049167e 0x290a070c0490245) (w 0x33240fc86e5073a 0x12dc27082990d52 0x54442382c70056 0x210c4a18a5109b6))) (q (q (w 0x94c04885090a0a 0x182c07780410236 0x1ffc0cd86030c0e 0x2cfc05a826b1afa) (w 0x1684035811f00ee 0x12443089f5015a 0x186030896e82d3 0x47c0b481090a11)) (q (w 0x1de02487ff00ee 0x2cfc43088471585 0x274208fc04900ee 0x46c47241698092) (w 0x5a42c9804902d7 0x1dc08f80490ffe 0x2cfc30380ee80ef 0x37472140ef8092)))) (q (q (q (w 0x3942c9850700da 0x346c09b411f8212 0x4de03580b7015e 0xc5c006826f0bd1) (w 0x4e401e80dd0306 0x4240cd8be10a0e 0xb1c018416981ca 0x2dc0578603012e)) (q (w 0x5f659f819b0266 0x1f0c319858f0bc5 0x18ac2e386710f4e 0x180c01882c70a1a) (w 0x2cfc623802b05b2 0x1246ad81310c8a 0x14cc0be818f9baa 0x11a459f838702d2))) (q (q (w 0x1b46be807308ea 0x2d40568049080a 0x164c084800900ee 0x14c4675416981de) (w 0x6b62fa80e082fb 0x4c20e6c049167e 0xb1c352862b16d6 0x2aac38b80e11316)) (q (w 0x182c0208a210056 0x356c59f8ab5039a 0x50406d839d1afa 0x6140c6850d0a66) (w 0x1b40b48073023e 0x1dc024819b02fa 0x39407785930212 0x1244fa804910c2))))) (q (q (q (q (w 0x38666c804081b7 0x29420b4c6a91c11 0x8fc020802b0122 0x2a5c3d5860b05b2) (w 0x5440b48d5b0c8a 0x16841358861035e 0x156459f80ad01b6 0x10140988d7d074a)) (q (w 0x3bc05a838710a2 0x210a0b4c04913ea 0x3bc06d81690236 0x12406d816b0092) (w 0x484283416981de 0x2cfa09bc4cb026e 0x1bfc059416b8c06 0x4da0bec1851a36))) (q (q (w 0x66c0be86a501d6 0x1ac59f8077016a 0x27d405680db0b42 0x48c0b4804910c2) (w 0x102091c049167e 0x1640304137858e 0x1ac077819b030a 0x27d405680db0b42)) (q (w 0x48c0b4804910c2 0x17c02e896e80c3 0x1dc0cd8121015e 0x36c2d0806b01de) (w 0x1840918861015a 0x4f2090c04913ea 0x48e01e80b70462 0xf3413d8f5f0165)))) (q (q (q (w 0x1b409181750016 0x66c09085090826 0x168403580ef00ee 0x5a443080ad01b6) (w 0x27d403080eb01d2 0x9dc0a341218092 0xf401f800b00da 0x355c68d80af0166)) (q (w 0x18407480eb0242 0x21842d0806b02d2 0x2b4024819b13ea 0x18606d8077016a) (w 0x355c0c68d1b15b9 0x2ce43089f50336 0x21840948133031d 0x2cfc296806d08ea))) (q (q (w 0x27d429884050bce 0x3752075c0490a66 0xe1c07580af0122 0x1dc0cd80b3167e) (w 0x1ac05a8d7d01de 0x27d405680db0b42 0x2ce024806110c2 0x16840488dd5167d)) (q (w 0x12443080ad01b6 0x1ac02c8478816b 0x63a02cc86113ea 0x1940d680590bce) (w 0x4a4097813302ea 0x2d40578b3f007a 0x1684036806b0166 0x14cc4fa88611afa))))))) (q (q (q (q (q (q (w 0x36c030852d0a62 0x1dc05680490336 0x16602487ff01de 0xfc21c805f1ca9) (w 0x2b8c1bd82330b42 0x57425f857b0fbe 0x27d43ff80ad0336 0x18602c804910c2)) (q (w 0x56403583870311 0x2e203bc0590336 0x1684386815501ca 0x27d43ff8059015a) (w 0x19c6ea40af8092 0x3752033c86113ea 0x2c033805f1e8a 0x1dc1de83b9167e))) (q (q (w 0x56412a886100c2 0x16402489f5015e 0x3a41dc818280c3 0x3b6417d839880cf) (w 0x3d242d081590492 0x66c0f88071077a 0x27d43ff8059015a 0x1de030804910c2)) (q (w 0x66c0878b3903c9 0x1243ff89f510c2 0xbe459f40af80c2 0x2403080af05f6) (w 0x16403b800b02b2 0x182057c04913ea 0x27d40ac80090e76 0x2cba004c0590092)))) (q (q (q (w 0x1dc0058009021e 0x66c02487ff10c2 0x1863058b3e8013 0x56403380af0011) (w 0x66c02c87ff13ea 0x2602c82550092 0xf473282311095 0x3940338185001a)) (q (w 0x242d081550212 0x1ffc02c80ad0336 0x1dc024886113ea 0x3417480e68013) (w 0x394675803d00da 0x1bc45b81550212 0x2403580730b42 0x1ffc4fa886100ee))) (q (q (w 0x16405680490336 0x13ec210858c8013 0xf62b384570962 0x21cc5d7801b0659) (w 0xcb2024c10512f2 0x2ec4496405985b2 0x19e40f88e31276 0x10203bc2bb0081)) (q (w 0x3d1402040ad95ca 0x168c2408536815f 0x24e448b84a902a2 0x2d66c780408167) (w 0x21647280851071 0x126476383a50889 0x245c28f884c8173 0x186c3b140db91e2))))) (q (q (q (q (w 0x2e605c840c81cf 0x38b206dc0db1251 0x544370818b1316 0x11b402040eb930a) (w 0x152c4bd846c81df 0x48e2c280408243 0x4a628b83bd0f75 0x19141fa85b31791)) (q (w 0x1f0c3a9855f0952 0x65a097c7630ed6 0x4ce4cc838b1bf6 0x102050c0a10081) (w 0x152c020413d8ff6 0x1043bb8a58828f 0x5d62528b1a82d3 0x5f60fe81070de9))) (q (q (w 0x35a40c1c3d504f1 0x78c1d08c18830b 0x65c08181070612 0x1dd439586e7112a) (w 0x1e442c68149029a 0x22d42aa87cf0922 0x230a0c4c8ad10aa 0x41446488c70266)) (q (w 0xe2c29a8bbe8267 0x1c8402483f8831f 0xb645d68b070b4e 0x246c76141ad874a) (w 0x1b040c28b06839b 0x1620c2c72b0e22 0x4ac3bc4059820a 0x232423b88da83cb)))) (q (q (q (w 0x7b606188cb118e 0x2362053c2bb014d 0x311a059c1050166 0x146c36f41fd824e) (w 0x8c0644231874a 0x31a4195858d0842 0x534439877109f6 0x1c8439486890ace)) (q (w 0xe947018549046e 0xdb466e4249869a 0x28940c488be84df 0x62606188a9114e) (w 0x23644268aed0fc9 0x162c01f8e3684ef 0x9e60e185590466 0x3fe08280ff1159))) (q (q (w 0xa566748891122d 0x114a124c5150491 0xb6c74f42998a2a 0x134c121429d8922) (w 0xb601689d08577 0x7f2164ce2d12ad 0x1e40fec20d085e 0x1ed447042cd81e2)) (q (w 0x106a168c59500ca 0x3c7413482d10fd2 0x3362ca820d019a 0x22fc4b883a51555) (w 0x3c454042d191e2 0xb966bc8d8505b7 0xba60fe8d251125 0x8343e881ab01e2)))))) (q (q (q (q (q (w 0x368c2868ca285ef 0xa5c42d83431a0a 0xb1c6008bf319ba 0x236c322855f05ee) (w 0x233446c86a503da 0x269477441ed841a 0x251c26c8b0e85f3 0xbe608782f885f7)) (q (w 0x1f9c3ec8bdd036e 0xc260a882fb1292 0x18a43f183430339 0x6764c286df13ee) (w 0xb540eb8d05036d 0xf6c1ef83890742 0x337414b8343047e 0xc2459282c717e6))) (q (q (w 0x1dac0ce8949110a 0x25e44fb898b0e42 0x16a44c286df0dc2 0xbec10680a30c1e) (w 0x1040f681510d4a 0x26415a43098c16 0x22144ad821902f2 0x14ac03c83431a4a)) (q (w 0x224c1d283a1073e 0x288421781fd188e 0x207418480f11502 0x54410680a30c1e) (w 0x1a94305804103da 0x148c28e84f683db 0x328c1d583af029e 0x19142af8a79161e)))) (q (q (q (w 0x229c54d86a511b6 0x233c42c88c311b2 0x53e30785a9119a 0xf7c62b821b0575) (w 0xe7c26e87290e1e 0xd342558b190742 0x22144ad88c105b2 0x5443058b0f0abe)) (q (w 0xc261d284aa8577 0x54415d89491166 0xc462af8b0e8577 0xaec1a3c8e511e6) (w 0x53c0a886a505f6 0xd7a0a7c5a903da 0x89c66e82971db6 0x3c7a0f6c2c7041a))) (q (q (w 0x19bc2a284830902 0x5440f6802b020a 0x1ffc6be8d5b0952 0x53c00480c310c2) (w 0x6720a7c60b0082 0x6760a883a505b6 0x10416dc6a50199 0x233409980c2869f)) (q (w 0x169403584da8267 0x6ac4e187d10122 0x19400180f10212 0x4c3f98133070e) (w 0x2c3c28981411af2 0x2a6c35288db0abe 0x233c42c88d9114e 0x53c1a78041119a))))) (q (q (q (q (w 0xc4446040138c16 0x18ec4ea406b9166 0x14340db81f900ca 0x25242ca818b1422) (w 0x194061418b92b6 0x62a0dbc0f1020a 0xd340a881b70c52 0x1a9417d806b068e)) (q (w 0x53c1a7801302a2 0x36418c40138c16 0x45426383cf1116 0x235c2e78269007e) (w 0x62e2ca8ce107fa 0x4e401c80d90231 0x3a42088e6d027e 0x24042e8887b002a))) (q (q (w 0x1ffc2ca8ce10316 0x1a944fa80090336 0x53c009886105b6 0x2f2a009c60b0082) (w 0x24e43fe8cc106b6 0x278403c829e8233 0x76c15080f104a6 0x357466e8c47089e)) (q (w 0x4fe1068f4b1022 0x28a4268816d05c9 0x1c8c294852112f2 0xd6c57d8af30e42) (w 0xe9409f87fd0232 0x1a9440e893b0c8a 0x24e4465892f041a 0xfe422b84d08233)))) (q (q (q (w 0x10ac26a8a2909de 0x29e439181010956 0x36941d280ab15e6 0x1a9449d86451c06) (w 0x21ac08c88b1069a 0x46649c88cb125e 0x8e40fc863b0239 0x30c19580650006)) (q (w 0x6dc390824910e6 0xe944588dc1069a 0x1a94496893b019a 0x238c49c826b0232) (w 0x4c435892f1196 0x2462009c60b0082 0x231c48b88ad1c06 0xbe473f411991be))) (q (q (w 0x12ac456413f922e 0x24640b483a5033a 0x237c4638d01122e 0x389c0ce8040829f) (w 0x4c352814e82db 0x237c0b68918829f 0x3cbc0db86288317 0x231c48c818b115a)) (q (w 0x1a940a7801311be 0x62e4c58670829f 0x2cfc009814f1211 0xbe44c140138026) (w 0xfa430187e117ba 0x3b745ee414f841a 0x37520cec6030fc2 0x2be20a7c19d029e)))))))) (q (q (q (q (q (q (w 0x83409f8b1d059a 0x1441f785ee833b 0x30c2c784a90a2a 0x3844020819d0f4a) (w 0xcc40a8814f122e 0x137c528414f98ea 0x75c0bc419d83fa 0xe841a18ee9164a)) (q (w 0x311c4d2898b0ed6 0x254437089791502 0x67403c80911376 0x21e410681510b52) (w 0x114c3b9872e83b7 0x30c76d8edd06ee 0x734301896903b6 0x311a0edcdd5041a))) (q (q (w 0x186404883431d02 0x83448b813f033a 0x1441f78e9a83fb 0x7f406184a90a2a) (w 0x244c14081cd0b1e 0x31d40ed8e73122e 0x4c7828a0d029e 0x148c1578a0080a3)) (q (w 0x53e040879102f2 0x47c26584e51991 0x47e0e1850710a2 0x1a840c683210ccd) (w 0x1bc29685f900e6 0x53c3f081c3023e 0x2c3c2ac855b0aba 0xe841cf80f10186)))) (q (q (q (w 0x2c5c401839d136a 0xc141a584ab081e 0xfa40a888bb1be6 0xfa415d86030026) (w 0x10b2039c0130b52 0xacc0bc80bb00f6 0x2144202811f0fae 0x2464286852301e2)) (q (w 0x1fe41ce8ea30186 0x7cc18486191632 0x3cbc16c83510956 0x24344318917115a) (w 0x3c140a880731226 0x4c63a801300a2 0xc2028c013141a 0x142018c0510026))) (q (q (w 0x4c518803102d6 0x14612e87a48063 0x1ee30580738082 0x284476e81f90c8d) (w 0x37cc0db811d01d6 0x244c4a1807b1176 0x12c4b4893511aa 0x12e01880131912)) (q (w 0x12a039c60500e5 0x7e417e407b8c06 0x1944ea8a110a06 0x30c286825d036e) (w 0x22b479781f30c32 0x1ec68089171216 0x4c018804b00e6 0x2cfa018c0131462))))) (q (q (q (q (w 0xc400981af1c12 0x9a42f883068063 0x12e44b8595148a 0x4e01880131461) (w 0x3412018c20d05d1 0x25c41a1823f0196 0x1a9466e8bf3052e 0x17a203dc2c7041a)) (q (w 0x2e4422885590e3a 0x162a02ec09700ba 0x211a05dc48b0ace 0x70c0388d4d1c8e) (w 0x1efc3b8827880e3 0x25c029805d1722 0x1e5c225806e80a7 0x176074803f0272))) (q (q (w 0xad42178219110d 0x22144ad839f01e2 0xf7c1ed83f3059e 0xa5c1a181d915f6) (w 0x337416f8bf3103a 0xa04163820d0d4a 0x25e39580990c1e 0x36343b58e7d0b19)) (q (w 0x65c14e8b9112f2 0x15642b480f1102a 0xbdc01880810922 0x32e46c88c70fa2) (w 0x26944c58ee90ce9 0x296c1ef80f10e4a 0x14341f188c881d3 0x3c44d28baa81d7)))) (q (q (q (w 0x14fc3d8855907e6 0x3ac5e586751946 0x2fcc14b81d90686 0x32c16382df19ba) (w 0x83435288db0c8a 0x2364466860b0082 0x32e009853d118e 0x1c8415081a507b5)) (q (w 0x3a7c1d2897913c2 0x245c3f285cd12e2 0x43c768858c81d7 0xa744bc80c30ed6) (w 0x25243f38c6d1d3e 0x115a08fc0f11232 0x1f740c98b2507f2 0x25e43b8858b0f96))) (q (q (w 0x1ca423f808b0102 0xe9458389e10e42 0x35406c83d68273 0x1e40198c4914a2) (w 0x27843b3831d05c2 0x345415086270c46 0x3c4075811f074a 0x3ae10686a50062)) (q (w 0xa3c3bd801f020d 0x18d4318837f03ee 0x156408fc551094a 0x1bf43e18a29174e) (w 0x1c8c0a0814d0292 0x318403f8df10e42 0x1a945018919074a 0x218c48b87d7054e)))))) (w 0x3ac020860b0106 0x1fe06580130b52 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,222846737750257574251306500102),(1,127008022519922),(3,98967590600839),(4,1761313),(5,98967590600843),(6,98967590600851),(7,1116995523670302840),(9,9150625511933514039327),(10,1117019715275235442),(11,1116976275706552375),(12,39881261899389527615105454636196429855),(16,846849518089030855946956030024),(21,12214255649),(22,15791448860575337668639),(24,69822329095795203936223347),(30,67797768039999964398932169738355474454),(32,1425454),(33,106113409409163),(35,309515236545769524621889232925),(36,124824800856404757194203143),(37,5030631862747464349683287845970034),(38,1414163272303001611),(39,1277980),(40,9150666051476381884530),(41,2442171186939309200159613773152741412976427040),(42,9298276032862875959410),(43,931007081019790585770514645048),(44,93695994163116321102151711),(45,1040449725651321031),(46,298123080157540363336954867453558816645257),(48,12885286945),(49,990912328907726963),(50,127008022642802),(51,76170370280914671773614128),(53,623976789282287359651270090778),(54,14228750536),(55,119311441690777),(56,596753294007457792766359249038),(57,9150666051476381384817),(58,55915217450096557952253966),(59,132503030833198),(61,2765620475205328603722388931322125877122654239),(62,963203790936997240536834424849),(63,337600155664656019986763060710188263931935),(65,9664061455),(66,9150449851754152353856),(71,193132550029904561722414415878),(75,71949353904556664636597268195771154463),(78,127006882013353),(79,124256760250451),(80,1080990916712218670),(81,127005874454574),(82,8080597252170094690443),(83,8892366574258851537069),(84,596756922371597863262438375559),(85,36574286156377732552253472),(86,106115422855214),(87,102815679758382),(88,986406528108871734),(89,5030577379782221039558510847983647),(90,1121523314097201198),(92,623991301078077651921723203609),(93,12987070831176561827872),(94,69521130658506892114133023),(95,1040428282691076238),(97,1753174),(98,846853145309220565352855535686),(99,131951194357894),(100,2028471242300489109506482273075206),(101,337600155664656019986762930078310809731103),(102,623996742093018842866780594290),(103,309521584070553929409513275418),(105,7650795550),(109,9150548936441365012505),(112,1085460978416574510),(113,106112536551457),(115,309514329630174497402702463008),(116,16991997278125010538118942842286008098476081274894),(119,86445095576572960602062879),(121,14942407690241203429452),(125,1080984316958097520),(127,66195551632414177451302935),(131,1823976541990764550),(136,1841990940500246534),(138,9298276032865023705202),(139,1040451375119589511),(140,792357796619728951528634564640),(141,1040437076837539873),(142,8523341620242357043314),(143,152224338378764218405879770569852119309808786267491196199252377610),(144,463042468407366596429923745823),(145,102814673125422),(146,136903762043084),(147,833264898855452814),(148,68613440133636077340803186),(149,131956093378672),(150,16107700257),(151,20771641890456881210710186934908764192),(152,138551351017505),(153,614082944101285424735499583519),(155,132503030603822),(156,196023414988306440553574660794240089710614),(157,1035946121862733938),(158,1121523312150593582),(159,5030569952144309846729125834465358),(163,11806758416042317692960),(165,14564114486),(169,9150666051479267647654),(177,102265051635847),(179,9150666051479267565703),(180,76170370280931170084716575),(182,571983611118188938019704406047),(183,127247965455200005283831830),(184,5111761478491317379376609650491406),(185,842273747042017394),(186,63774084003459423694667790),(188,19647110820264355939172366),(190,252553672137058329290067755014),(191,16107372568),(193,6368961371981203983421693099384878),(194,71947000857815462659191851700164231190),(196,337595668729141414862440561909021244915743),(197,1896081971361939544),(199,2454411749009051605876224420995094),(204,777492843671939859775008243771),(206,8523418197379008290958),(207,10470162465),(208,19647221500728248306376718),(211,37783174906860529969782809),(213,3579082724898160951313),(214,37361029557394780168056576227783341733437218488351),(216,1134992873239355453),(217,972895731106128019),(218,277330306866150144393750085666),(219,1040394189776609303),(220,594269254159215454343223762992),(221,105563317993505),(222,4381461043096104420541146531512456),(223,102816619053134),(224,623959260079304414858322509841),(226,1012721393541430119660534218762),(227,1805998431794724936),(228,8855423561908492648595),(229,68457777371355939752130371417725468697),(233,792727003308638254),(234,6863017558368784269427),(235,511804786755282129721090455014657052999714),(236,94018043199622),(238,124804368777350),(240,1824012830304206920),(241,14905419600110310195234),(242,1080984316354281584),(243,95117554827398),(244,99515601338502),(246,8892371075658985709713),(247,8338914727845095194738),(249,36574175444400187866800160),(250,7932937721842857205875),(251,23757373539),(253,1040432681274515591),(258,69823546725023655358840967),(265,8523413684433464967302),(266,1035928528602734689),(267,614076294640027436117242904608),(271,15053047625036465766440),(274,1040434330005020807),(275,8892371075658583056529),(277,8338910223695779127410),(279,4192877687674215211631825992392432482469347382),(280,710615365687965782955581202463),(281,121510733349021),(282,8892371095453014081650),(283,19647258430245742634549270),(284,76171477261231919232761970),(285,72543445067950019484065823),(286,14905428604010761609222),(288,1342097980676988938),(289,767611684168065468537604784168),(290,1072109273214080734491128037431),(294,1581239),(295,1121499123901980838),(296,1135009922716500082),(299,1062973769357050028),(302,16107987058),(305,47688082829932397421023843468236267546),(307,69823841746828046554751146),(308,127008761258150),(310,98967926169768),(311,9187518980838405824665),(312,124258371403944),(314,1747451636638908488),(315,5030498138926170159213951238488078),(318,1121524412602171542),(319,10469908508),(322,3288653839),(328,106393220434204796455190560),(330,106394622220108017693286432),(332,299610809168276970215374577686),(333,3813536238801366294905024746233970),(340,765690009562390577),(346,2271877479334687806636249575604240),(347,72541305124040277894774806),(352,129757875617906),(354,106114751782942),(356,206724829847640),(357,1085470326144606353),(360,6369300612286909530330409959120922),(366,542278793642921171429886263318),(367,1085463728604979335),(368,129757070352523),(371,100617462112370),(373,102816485367922),(374,1040437628539904135),(375,299607786041985620508739362830),(376,102816619585650),(377,1837523629186318408),(378,102816350888050),(382,127006881923186),(383,837769598262722675),(384,1135043461646295155),(385,71946777681972486200700469567958466566),(386,8855274924974552252467),(388,309521584070432314625576140826),(389,10847144909444330348550),(390,36272091640008665385730100),(394,9187523502030688821363),(397,794823699591872109683300106262),(399,1017933924456882290),(407,5111761487559884430051653070356494),(408,16107307089),(412,986406530055766216),(414,828762947891413043),(423,74962293187184317621485614),(425,14942272545964605792262),(427,869297544165146785),(428,124252666609715),(430,1135039057291722886),(433,118210990121095),(434,126456051654710),(435,6442835983),(442,41210449345230768672792641907717226632),(443,131955757875312),(444,3449203),(453,106690950599804599530684447),(454,8080525187430506422427),(455,6899906540717217112215),(456,1085468127255675049),(465,11584848044704326213661),(468,916151799441142539984130727986),(474,1080966727188471920),(477,1139535512979595432),(492,123617277192009961460531234),(497,986407080079843475),(498,58031317285805668635426830),(499,594240538555127000283929116703),(500,136355548954703),(502,36574286084320138245832736),(503,1040432130980995095),(504,8338914712451731021991),(507,37783211944482009621430304),(508,15089702383366206349318),(511,72845861093901949281116299),(513,5111781310924000469468921458131058),(516,3579060206902842753046),(518,15436562490),(529,4132561611054912176172),(532,3894532158230787802892022227140639),(535,1040432131384664214),(537,767580859659285786415587442710),(538,1049459124130234482),(541,11437373169657520111647),(542,7140254997666629847310661516386326),(543,130869429999517199419834399),(547,18136064199188913963876374),(548,1032495794575179479080858001434),(551,6863017558367844589683),(553,240186967199484584104573526038),(554,14942425704640249831496),(555,15053106169082507141192),(556,14942074387581001416719),(558,7707625169460437396075983185518664),(559,792729752825061391),(562,14351814606019314769930),(565,15168282794),(573,2535600816705977789725482202652727),(580,69823509705430319588581514),(583,1017933926738837618),(586,14315123814493300858897),(587,14351832620417824284678),(588,1135033564565086301),(589,1135039062123225181),(590,66499000721094423130357898),(593,41875712444584986988392238206501191712),(597,299616248522722925113529073690),(598,1121523315976626377),(599,7505328435577908255056601729613842),(600,15052993577442018517068),(601,846853145309220564801958363154),(605,120410819158130),(606,66196584731170742476103795),(607,120410953375858),(609,1010265462141132823407404638240),(610,120410684416114),(612,132502896468107),(613,981901281160478835),(614,2535548817784198423395765091368994),(615,1085494518487900274),(616,517249969361716922252418954640481151582236),(625,8080516178031825715357),(629,309521584070535900715809177632),(630,1080969471202172961),(632,1085497817962438868),(633,75263749811297729922900116),(636,1472732059369308232),(640,7505368117057444026126415715549268),(649,3579082731498452017181),(652,963853889651286094),(653,1032479775902164654429017956383),(658,842273197487530099),(659,1044962120432017454),(661,98968060395688),(666,217903744039531901117022855190),(669,1040449724912812182),(671,1135012671697158205),(676,299610809352780439751368302624),(682,819734300642762767),(688,614076294639919340379128987678),(693,11437499269896189689875),(694,8523382168583801094294),(699,869293696008708231),(701,990912328974418034),(705,1040450275608019079),(712,1085466478256726191),(714,15504007282),(715,15436898419),(716,9298023790046486437952),(719,105565397712942),(720,864771402066083873),(723,284745856294081232413839851546),(730,986399382491603083),(731,4868278490687242472504997425922187),(733,1116976276981882910),(738,1040455773166428295),(741,13282160193960348811304),(742,1116971880478400527),(747,1017933926671949939),(748,1117024664621220008),(750,3246987287826171904014),(751,37783212025555599678210098),(754,1080969470195392545),(757,8892240471270127689898),(761,10588822941716789379103),(763,945830146903646297),(765,96768768655499),(766,112713499254954),(767,1135039063399170220),(772,968390481808662663),(774,1819515828954578990),(778,37783101264017565484982304),(780,36574175444400737622622240),(782,386275075653531644853609783351),(783,124258908258418),(784,8597025012095827361942),(786,1581152),(796,124808731189362),(799,134154512908402),(800,117651435413527),(804,8043622685486292820083),(808,1040432131183132718),(811,284753715308100461477128036381),(813,9334894774494520754291),(817,217903744039531901117022855194),(820,72844680538322124993282214),(841,1117016967099867250),(846,842273747646120104),(847,134705007009907),(857,11843201539279130345503),(858,14315123789751604543522),(861,67964488909673283996701188193312374818),(862,3449143),(863,3514655),(864,3547451),(865,13651153631026661179442),(868,3481873),(874,9187564043223227007144),(875,309521584070576447957741568032),(881,1116995523670392952),(882,1116998272918749241),(883,3547423),(886,129757540212782),(888,1040455772226838663),(889,3186983),(894,3383599),(897,129757875880050),(898,96768433111086),(899,1121523315976298665),(900,571996609764109550677930729494),(902,842271545871089778),(904,3547447),(905,3383611),(906,2810171),(917,3547457),(918,3187043),(925,6899902032168378056819),(926,6899906535768945041562),(927,1017924578943811722),(929,62870636662092568835793031),(930,3383631),(931,3481935),(933,3187027),(935,29319845686869884500394006),(937,3383639),(938,1085494518957351078),(939,3449175),(942,3383643),(943,7121294495597609738408),(945,12987070831177367224352),(947,1044962122311065775),(948,80273610948638),(952,3514721),(956,1080944184179867760),(959,8523238036351483216022),(960,986406526230118514),(961,869298643206906003),(966,98967590625448),(968,3579064710499651502097),(970,15503081502),(971,986399382491603098),(972,3416435),(973,284755830743754298146871984154),(977,67133518578307852587661242631723483170),(980,103366643654795),(982,72542633514826559015665803),(993,3383667),(995,86446239720557494717898774),(998,63475173277808086433841299),(1001,76169189644257962249576526),(1013,1116976274834137118),(1015,1085466478256726161),(1023,12886147105),(1024,1017933926604423282),(1026,136355079987377),(1028,9298275989428407902297),(1030,9298276030116244635762),(1032,6863013050369298194547),(1038,132502896615590),(1041,102816082485383),(1042,9297924710858509262909),(1046,127558852591730),(1048,986391134678147211),(1055,15436316700),(1058,1135022565288525917),(1059,132505379938449),(1065,27808651527870649867649038),(1067,819735405792378934),(1069,837749804301860922),(1071,864771402066083904),(1072,12886081569),(1074,80273610948686),(1076,132505849667754),(1078,810744151738220686),(1080,80273610948704),(1081,3383607),(1087,990912325082046578),(1091,1135006073687965820),(1092,6973711529761297465501),(1093,98967590600871),(1096,12987052816778924843040),(1097,6863013045421294633075),(1099,127008157302898),(1100,106115422855322),(1101,6899902034917157068915),(1102,842273747377660018),(1103,986405429805555859),(1104,37781108803955435071840270),(1105,1135039062661112010),(1124,1117010367815032890),(1129,11806713413031996907552),(1136,9298276030114432434290),(1152,1044962121505898610),(1165,8523413677836462268531),(1167,1445719259778662482),(1168,1445724207648178236),(1173,117659959230487),(1183,98967590600800),(1186,76171477031524700146016371),(1192,8855405529915917942896),(1193,846779546565165170),(1196,1139534962686836850),(1198,1098993770350174322),(1199,1966310),(1200,8338874179505261527154),(1201,8080642281020750618738),(1206,1121520564311597170),(1209,933918),(1212,3383583),(1214,6936818044912748806259),(1215,74962256293718157952106630),(1217,1117024659184681049),(1218,10551947470165694996502),(1221,3449209),(1223,134155922456690),(1225,3088737),(1226,7932964726946336424000),(1227,36574286124865180886564896),(1232,6863017558368448749683),(1233,1017933924591100018),(1234,7785363769252576936051),(1235,100059182391311),(1238,138553633136779),(1239,309520072249192106574746091552),(1242,8855301932278463569979),(1244,1040450275608043655),(1248,1044962120431952007),(1249,9150670508343744839794),(1250,11437526296992653131814),(1252,1135043461982617785),(1253,11806479192865622130736),(1256,15436611648),(1262,309514328670813196232205615135),(1264,19647258394216945615552526),(1265,309521584070576447957808676896),(1268,824254950284402785),(1271,309521584070549411513952895005),(1272,542278794823679445675146977338),(1274,12886179873),(1275,3416379),(1278,29319845686888028321480733),(1279,1134987379708313724),(1281,1135043453391888462),(1282,29319845722916825407553568),(1283,36574286156372784414244886),(1285,11843354666614263267366),(1286,16107913306),(1287,26297162157928486757777430),(1290,26599578080272879938953242),(1291,842273747041992818),(1294,96218878451851),(1297,990912328639144083),(1298,1117010367546597430),(1300,3416445),(1303,1966110),(1304,16107700288),(1306,6936818046562150465651),(1311,129755929600175),(1314,127558852329586),(1318,9298280537558256320614),(1319,12765664863547799822362),(1320,1040432130981970062),(1321,1884190),(1323,12885426223),(1324,12886327360),(1325,19647110820264355939139598),(1326,1121523315238314134),(1328,981870487116439579),(1331,777502511240898437642916806682),(1332,842274297670213779),(1334,8338851670303486361755),(1335,138553096110173),(1336,72846304000435343800713352),(1337,13557538989),(1339,8080281956762583310425),(1340,37783211921949166198521888),(1341,3039543),(1342,102816753819802),(1343,37783396492999085485949016),(1344,4685689757393953241241532473016346),(1348,1135043453391888414),(1349,11437733490063571353655),(1350,55315034689386229911437448),(1351,455612715245090992391564951686),(1352,986406525491798130),(1353,19647258443765338347929626),(1354,1040450275608289415),(1356,1017931725836279922),(1357,9150449853955188408377),(1358,15167873163),(1359,15167774859),(1360,139104396001450),(1361,16107405340),(1362,102816149790862),(1363,864791192133902366),(1365,11585073225236054728730),(1367,1134973634403524686),(1368,1693481561116835896),(1369,118761685377159),(1370,127003996086386),(1373,6899870498173819601010),(1375,1080969475833340048),(1376,102816283836462),(1377,131954280882240),(1378,11409399883),(1380,986407080079573106),(1382,950359589014364275),(1383,1040449172807925874),(1386,12987016787981636984849),(1387,1117012560395837527),(1389,1134986279256711183),(1391,118211594494102),(1393,120410617782426),(1399,16926990841650492131688462),(1401,36574286084320138514333728),(1405,11806479192865622130720),(1406,10551803340134145040406),(1411,11806479192865622065184),(1413,139103389311181),(1415,29319845736435318991872026),(1417,127008760782983),(1419,26296202859679909463449626),(1420,16926990841650492131721238),(1421,26599578134303431016497166),(1422,29319698112917294823981078),(1423,10201727009),(1424,27808651527870649867649046),(1426,12987052816778052313120),(1427,1085463728604979342),(1430,119861063278730),(1433,37782916774043986778521632),(1435,10551929453568162258970),(1436,100617193595030),(1438,118761685926023),(1439,12885540897),(1440,968374537145409671),(1445,1121523315976364201),(1450,1711502556964552764),(1456,126458535567499),(1457,11437373169657520209951),(1460,36573843362462369485094944),(1462,130306826453197),(1464,215421213946507966182341214239),(1466,132506319544525),(1470,3039579),(1477,53199119357155448965939336),(1479,1666456664415027250),(1480,120960977182859),(1481,11806461196059701379097),(1482,1121530463204868153),(1486,1085494518957662409),(1491,14020088512500852293692),(1495,10551929453568162258958),(1496,4612122915974116933661),(1503,12987052816778589241376),(1504,103366643802266),(1509,309521584070535900715876286496),(1514,116009685147786),(1516,16913399932),(1526,869290946491195534),(1529,96768768483467),(1531,11806479223652350337056),(1532,12214255663),(1534,117269494144196338226946082),(1536,1040428282691068039),(1537,8523310101641565421703),(1539,122105197422654854925770786),(1540,102816485294234),(1541,15436529718),(1544,1040428282691272873),(1545,16107618358),(1546,1139531114798768285),(1547,103366643761299),(1552,124807925784691),(1553,57128423418805974448898184),(1554,120960977551507),(1556,10551947455322220896270),(1561,76169411027715291604025498),(1562,9298023808193931911324),(1563,98416425255046),(1565,1035946125889290374),(1572,788210208669253766),(1577,544759813427198308464242081834),(1578,111829918476942290041921591),(1579,11437499272096421175334),(1590,1134986279256858705),(1591,102265051004955),(1592,1080966175620202523),(1594,1966176),(1597,15436824666),(1599,26296202859679909463449614),(1600,105557411618831),(1604,8855419042361449373723),(1607,851283145185796126),(1608,1589834447854518322),(1609,85221816000646),(1613,864790096045736000),(1615,824256598612434990),(1622,102816753819818),(1635,12986944725439192760337),(1638,1017933375103950986),(1641,1040455770549117063),(1642,792729753027223687),(1645,96768768532615),(1646,1040432681274704047),(1648,132506319184045),(1649,9150666051479267508390),(1650,15839543435),(1651,5111711971772808855189187672096916),(1652,12987016787981905813536),(1658,1117024664621359272),(1659,138553095594014),(1660,385054),(1664,119859250315291),(1665,123617129618052973334986786),(1667,1135039062660710570),(1671,13557440685),(1673,981870491076845706),(1674,792729752825946256),(1679,124806650757288),(1682,9866182799),(1687,8043694750228364476572),(1691,33853944758281041174921250),(1692,120410617634955),(1693,1085463728873414798),(1703,101167351849095),(1705,37781108803955435071840278),(1706,1085494515534741673),(1709,136352327729185),(1710,1040432681274720431),(1713,1040437628540108969),(1714,8080516174183870578843),(1716,11437499272096421175318),(1717,8375664084311025746090),(1719,846779546028318867),(1722,98967590600782),(1726,105565598990369),(1727,1022419930287661190),(1728,132504104607790),(1736,138553633153194),(1737,1040455773166362759),(1738,1116998272918429726),(1739,968367938397724810),(1740,786479),(1746,309519768837001462063827255318),(1747,10551749296938616569873),(1749,1666447868389384290),(1751,66497856869815823421882521),(1753,1135039062660833455),(1756,65288746582760457151651976),(1758,842259452384034894),(1760,11806461178467179749408),(1766,6973711533059362496566),(1767,871585959133831136440144814112),(1768,13651113095329869389874),(1770,1425487),(1771,43221496398194943306489878),(1772,16643981359),(1776,10551758312384275669018),(1779,12550758446),(1780,96768164479022),(1785,9150666030035837517881),(1788,842268248410013742),(1793,96718677800160054364004384),(1794,1884207),(1795,1884334),(1796,16106913871),(1797,1884256),(1800,1966127),(1801,132506319282349),(1802,10551893420373096783894),(1808,828762946549137542),(1810,8043627195683057139855),(1812,160950341171321142648986877966),(1818,119857237680263),(1820,986391133134307406),(1824,8043618185727237677083),(1829,986374640459890766),(1832,1044962121572728967),(1838,1116992768381034553),(1843,10551803340134145040398),(1844,64684246315537051739750414),(1847,131953878229050),(1849,1966254),(1855,1116976276981882958),(1858,1135026959375114318),(1859,1134992874514653262),(1861,9298239962829606887517),(1864,96768432914478),(1865,1581103),(1871,10551893412126692392977),(1873,864776895597092923),(1875,309521584070576445756839034909),(1879,1040455771018895529),(1880,16644882552),(1883,11585046203638290464813),(1889,74962256293718160435437736),(1890,309512515282083774287235506190),(1891,16913318012),(1892,1040432681274703918),(1893,96722588789153246367678496),(1900,6936818045460960985222),(1901,96218878623889),(1903,968376736571383955),(1905,6936818045460759527558),(1907,55616380669045303061651592),(1910,124259512213643),(1914,1139531116342124698),(1918,65289853400914029070958728),(1922,16107651130),(1937,1400667868462891030),(1938,132503030800430),(1941,102815478431790),(1943,1116998272918601785),(1948,1139543212044017839),(1949,103366643810350),(1958,842273747780182166),(1960,16644964472),(1970,1121523313090437255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec0f680db100d 0x178448d407b928e 0x10bc4d289450aae 0x5e407480f10282) (w 0xf8a06dc20d14b6 0x6d40eb80570a1a 0xe02074c3a1073e 0x25e4389819707de)) (q (w 0x36a075c3db0e42 0x25244428b2501d2 0x1ec07583a51232 0x76403c8343047e) (w 0x1ec466e8bf3052e 0xb7c40e8b270eea 0x8343528097058e 0x32c30780130b52))) (q (q (w 0x52408f407b80fe 0x6544f08141029a 0x1c843e186fd12f2 0xf4280409787ba) (w 0x6441fc877d0ea2 0x25c044828b070a 0x1dc434785590aca 0x1c4c3a987c31452)) (q (w 0xf7439087230e52 0x34da044c3a50a7a 0x1c84346868f17ee 0x25e36f89791452) (w 0x1c46ba805d1519 0x4408180530186 0x1fe408382270386 0x2bec5c98c070686)))) (q (q (q (w 0x218c486804117ee 0x14e07882a1074a 0x1a3434782d71a6d 0x1c8c3898a290702) (w 0x52463780530e42 0x6540cb8141029a 0xa8c1438283012e 0x24641d28089054a)) (q (w 0x245c48586a51406 0x104305890d10c6 0x16a4065807f00f6 0x27c2029c60f0026) (w 0x101c2c584870886 0x160c28487450ee2 0xf7c07887210e52 0x264c339405d94b6))) (q (q (w 0xeac26681b50b16 0x1e1203dc9970a46 0x29e403fc5cb08aa 0xaac157807b0156) (w 0x4cc286852300ba 0x16a446d8645132e 0x236442c88cf0026 0x12440408a9b114e)) (q (w 0x1f4435288cd118e 0x41a02ec0530c1e 0x97c03440cb8202 0xe0404d80bb0d8a) (w 0x1c4c364877108ca 0x1c843938729029a 0xe94583827713c2 0x25c416c84910342))))) (q (q (q (q (w 0x220445f87e50b9a 0x26c231858a80d3 0xfe4364877105e6 0x1c9c39485230a3a) (w 0x296c1ef81c10202 0x1f9c636834d02f2 0x26e460888512b6 0x1d340e2877b0a01)) (q (w 0x71c17981e103be 0x5342b2859d0846 0x2e9c34680bb164a 0x1f0c5148771032a) (w 0x1c84391872912f2 0x26c1d28645160e 0xc240c881388137 0x1a404d855515b6))) (q (q (w 0x26e0a480ca80d3 0xe943068713009a 0x1c8416c83091b4a 0x4644568f2f1232) (w 0x16a40348863122e 0x1f2026c0130a7a 0x1c6c35a86bf08ca 0xabc1558183068a)) (q (w 0x90408386f880d3 0x2774065c10100fb 0x5340a480691b4a 0x25c416c82ab04ee) (w 0x220445f87e50b9a 0x29ec121406992ae 0x27fa06dc6f50f46 0x14342c185070982)))) (q (q (q (w 0x41c022814d0f22 0x3c407e810101b6 0xabc63f8aef0186 0x1f9c16c834d0556) (w 0x16a4460888512b6 0x8cc5c8885681d3 0x160c28384130982 0xd545e540eb8a12)) (q (w 0x204c0758189144a 0x25c74f8e6701e2 0x52c3e782ab055e 0x14c307801310aa) (w 0x47e322805d074a 0x74412d845501b5 0x29e42cd82230856 0xd3405589dd1796))) (q (q (w 0xe94322811f05b2 0x1a400985a901d2 0x174352860f009a 0x6446d240e980a6) (w 0x155456d834d0612 0x183c026806901d2 0x3a6029805d0d4a 0x3694306814d0135)) (q (w 0x22b479789190612 0x13403480e910c6 0x174029860f0b52 0x28a4268404d8d4a) (w 0x1a639184d50856 0x22845e58a790156 0xe9432282d91c06 0x252445986e50102)))))) (q (q (q (q (q (w 0x24f44a3890b0fb6 0x246415380888103 0x243443187d71406 0x1a94040804d0c16) (w 0x4c29e85a900ba 0x1d2c280404d80a6 0x14740f082750ef6 0x1dc433a80bb164a)) (q (w 0x1ca427a87c31316 0xf7c09987210e4a 0x233c009853d0b52 0x236432288cd118e) (w 0x216c423874280bb 0x1142b684c1096a 0x14fc1d881c30002 0x50446d88590a7a))) (q (q (w 0x148c111807e8103 0x19145e58a790156 0x22622b858a80ff 0x654043847f0222) (w 0x3dc59287f30102 0x1dbc07880fd0202 0x19cc4c58a070dc2 0x10415a82230436)) (q (w 0x216446780990c1e 0x236c1d783ab0542 0x174099807f0c16 0x233435288db0c8a) (w 0x231c46c88a71536 0x183c00985a9119e 0x121a02ec04d00a6 0x1154045848d0816)))) (q (q (q (w 0x18dc0fb877b020e 0x15442a984a50886 0x123421140818ab2 0x2ccc2c584d704c2) (w 0x2ec0408a050d1e 0x1f0c51487710702 0x5340a487130e8a 0x1c8439187290282)) (q (w 0xe9416c8b070b4e 0x99404086908137 0xad43a383790f6e 0xd1438c87170e26) (w 0xe9416c82210306 0x2060a4814d0282 0x27746d2825b0195 0xb640a681490102))) (q (q (w 0x7dc25740818136 0x162c3be87510aca 0x22c23f80fd0222 0x6540c98b37010e) (w 0x1c5c35f877106f2 0x14f404082d10e36 0xb644b8888112ae 0x20648b860b117e)) (q (w 0x14543bd874d0a01 0x15941178455038e 0x1dc45d380bb164a 0x1ca43e18a291316) (w 0x22d439087230e4a 0xfe404440cb8c8a 0x2242044c08b08fe 0x3ac0618a25045e))))) (q (q (q (q (w 0x204c044819701e2 0x262c1c28b250286 0x1ef437386c10ee2 0x96c34687c10f7e) (w 0x2bec11082b504ca 0x19140658bf7160e 0x21540a588c1074a 0x32e29e85a9116a)) (q (w 0x3a65c8849d0f2d 0x5040bc845f14cd 0x20bc29d823301d2 0xe8c0fc80f10186) (w 0x1c4c4e28d6916c6 0xb641ef872110e6 0x15646d740eb869a 0x11fc038858b110e))) (q (q (w 0x3a2038c1c300f2 0x142408fc4130466 0x20240388aef01e2 0x2c940eb80570a1a) (w 0x1c3c43987710f4e 0x864111821b18ae 0xe741d0839f056a 0xb6404c860f0b52)) (q (w 0x5044ad8885069a 0x36a038c143105e 0x7c10d825b020e 0x1c4c4e28d690702) (w 0x1c46e0872110e6 0xb642d4814d0292 0x7e4ad8885069a 0x654533808700f9)))) (q (q (q (w 0x1c3c38586bf13ee 0x40415a821b18ae 0x2c641d0839f01fa 0x256c075801f0956) (w 0xb1c04c860f110a 0x7e1a682d90082 0x148c2cd811108ad 0x5340a481d10202)) (q (w 0x36945e580ab14f2 0xe94322830913ba 0x32c16c834d003e 0x17435280810c16) (w 0x183c029804d0132 0x32200fc5a90026 0x40436185230ace 0x1f0c5e58a79029a))) (q (q (w 0xb641d283091b4a 0x3cbc50189190e42 0x24344318119115a 0x183c2d48081003e) (w 0x13402e86a50132 0x1a200fc01300a6 0x2f2c0558a790286 0xe9432283091c06)) (q (w 0x251c4a488b30dca 0x174352801f127a 0x7e009853d00a6 0x2044739404d9e0a) (w 0x2e443bc82050476 0x4ac0a08c710aea 0x200a029c01f0026 0x15d45c88e2103f6))))))) (q (q (q (q (q (q (w 0xf7c4da834306b6 0x64c4bc872107ba 0x104106889301e2 0x4ac02680530c16) (w 0x762029c01f0026 0x224c14b85fb19b6 0xa843058041041a 0x7c009812b00a6)) (q (w 0x14e00f83e90c06 0x10642868ab10b85 0x2d8c07880c30b06 0x21cc4c5820f1ad2) (w 0x1c8439287790082 0xf7c2ba8b911c22 0xc2a02ec12b0372 0x1e7c38889c51c22))) (q (q (w 0x1df437a81f70c6e 0x1de400883f9020e 0x3bd42ba8b91094a 0x5040a6814918e2) (w 0x1f82008c12b10f2 0x143467a879119aa 0x83c20c85830b86 0x3c42ba8b910ef2)) (q (w 0x2c6402089b50186 0x4430584ab162e 0x22ec6f9805d0542 0xfa4009812b060a) (w 0x7c02986030b52 0x20443fc4011809a 0xd0c1ad844f1c42 0x145409f80c280a7)))) (q (q (q (w 0x7c43d6405d922e 0x14c0ea89a100d3 0x83402e86190686 0x3a202ec9171226) (w 0x160c29d85751c96 0xe8c0fc80f11036 0x21cc3898c571ad2 0x17dc725407185b2)) (q (w 0x1e6431b84a50aa2 0x1bcc0fb82430e16 0x3a8c35a85750e5a 0x370415682b1073e) (w 0x1434038872107be 0xb640f986190186 0x10402e88ad1e5e 0x243443189171c22))) (q (q (w 0x4c2d480111226 0x1aba008c04d003e 0x7c63a8011003e 0x7e0668dd48023) (w 0x1a9400f8133114d 0x39bc0088013099e 0x7e352801e809b 0x200408181750229)) (q (w 0x1762ca8141092e 0x2cda00fc011003d 0x1ca44bc87710112 0x102458389e10e42) (w 0xc3435d4071874a 0x2ec11083450962 0x28a4390876b07b6 0x1f628786df12f2))))) (q (q (q (q (w 0x2063a887530965 0x52404483f90ed6 0x65c59b808b090a 0xe94038845300fa) (w 0x255c44088bf12e2 0x7c07f82990812 0x14f435284cf0186 0x7e02680110026)) (q (w 0x7c00880511ce5 0x3fc14c83e880e3 0x7c03881ef0186 0x7e00885950026) (w 0x12140a483f90101 0xbbc11b87210116 0x22cc37280ff1c06 0xe943058041019a))) (q (q (w 0x1a9426789490186 0x13400880130a7a 0x382400f894710de 0x504549401f803e) (w 0x27841ee828b0636 0x2ff402e8446809b 0x13602682870506 0x9a40148efd00d9)) (q (w 0x2e44432821105fa 0x2ec4502881b0ab2 0xa62ca89a3112e 0xa1c5fe805d1c51) (w 0x1fe402680f10052 0xe941a1835b06aa 0x218c48b89190a2a 0x13e40104029921a)))) (q (q (q (w 0x2244252842708b6 0x1dc44c78677177e 0x190c32687531316 0x2bcc39087250e52) (w 0x14541d285a915f6 0xa406680408043 0x246406180211e5e 0x4c5ba86a5099e)) (q (w 0x245c463890d0b2a 0x291454e84348043 0xc2478335186e 0x244a014c59500ca) (w 0x7c485802100e6 0x7cc061404d8022 0x244c02688ad03de 0x7c48b890b0042))) (q (q (w 0x4600980110b2a 0x14544f185491181 0x1e7c3888432803f 0x170c31980f103f2) (w 0x2e74209858f0a12 0x205c11985cf0a62 0x1a944798645008e 0x22a416c88e710ba)) (q (w 0x182442f40219186 0x205c11f8b9110d2 0x23cc322804718a6 0x30942a684b50d4a) (w 0x239c42e80130042 0x230c45482d911e2 0x5043318b1c8043 0x30c28a810505ba)))))) (q (q (q (q (q (w 0x28c45480850042 0x2394478801314ae 0x217a010c01111be 0x265405485070982) (w 0x4140c7404d80de 0x21402680c30a2a 0x114452b80a31152 0x23c400980210896)) (q (w 0x8600888df11ca 0x11fc13a805d1429 0x2efc05d856508fa 0x3fc204838b1122) (w 0x145452b80a31152 0x1a9426788f30186 0x239c42e80130042 0x237c47288f11186))) (q (q (w 0x4446f8ac30022 0x100c0f582568023 0x112c108826919c6 0x268c014873f06ba) (w 0x472010c0510b2a 0x165440084bb156a 0x1ffc0f68dd48053 0x38240088b3f10c2)) (q (w 0x1360088b3f035e 0x96c06d846101e5 0x2e9c1c0868d0cea 0xe9432289cb0446) (w 0x1e9c352813100ae 0x250c4fb8a290e42 0x180c305870b10e6 0xac37282d916c6)))) (q (q (q (w 0x30c2d48b3f009a 0x21bc0048d5b1afa 0x13600881af127a 0x105c0208eed0b41) (w 0x228c278882d0c16 0x45426285470e06 0x27d4119856f0aea 0x1fbc5c540518b2a)) (q (w 0x89c6dc8055127e 0x1562ca8b130072 0x1b4423841714e1 0x8d45ba80550052) (w 0x15601c85950d4a 0x841088b0b0095 0x25641ba40218b2a 0x12c0de8bd50412))) (q (q (w 0x4742ca8b0b112e 0xe402a86af0042 0x1445c8887f10e2 0x1ffc0cd8013167e) (w 0x240d7886113ea 0x28a010c04d0022 0x1dc421e40398c16 0x1a2c3db87bf0ea6)) (q (w 0x55c163862b0bda 0xac082811b14b2 0x19142e7849f0072 0x15d430188f309da) (w 0x145443085590466 0x237c00480c311ca 0x36401f8c228073 0x154425e8ce7030e))))) (q (q (q (q (w 0x1a9408d815701ca 0x21843ff80090336 0x23c44fa803911ca 0x2b0c00980110042) (w 0x46a01cc02111be 0x15bc2ba8115098a 0x12c43f811a8097 0x4447289f50026)) (q (w 0x25a2008c0390042 0xce2009c891052a 0x860ad8551014a 0x2a0413180f115f9) (w 0xe61d281430ad2 0x2c94179851d0985 0x113c710404b8176 0x8f402c404d841a))) (q (q (w 0x5344398049020e 0xb641ee85a70e42 0x8fc0a084468093 0x156080819680a3) (w 0x85202bc0110819 0x444af405d83ea 0x462039c6a500e3 0x1cac061805d06ca)) (q (w 0x278c3e0834d0a2a 0x38140208ba714f2 0x3b1c1d28eb10c8a 0x14c5e5407d881a) (w 0x17406180bd0a2a 0x38140208e0b13d2 0x14e2068ec7074a 0x22e404d834d00fd)))) (q (q (q (w 0xe94303894b10ea 0x16bc43989c480bb 0x22b410b872105b2 0x14c02e81191222) (w 0xe9403e84991dda 0x3ac470580410c8a 0x165c2068e051d8e 0x1c430780730022)) (q (w 0x17649083da80a7 0x162c2c4842508b9 0x4402989d080e3 0x1f64f4833e80a7) (w 0x1fe203fc1130429 0xd0c1ad807d0216 0xcfc17381268103 0x216089820b1682))) (q (q (w 0x24c02040879522 0x24e08487cc8113 0x3cba03ec07f00f9 0xc6a03fc34d06ca) (w 0x1cc76340998282 0xda43fe40738022 0xc3c03c852b1d8a 0x2145a0881d0686)) (q (w 0x1f610a89e900fa 0x1f428d87230231 0x2e40298169074a 0x31ec0a88b0f1d62) (w 0x1a1c008849900ae 0x20410a407d80e6 0x152428a88ad01ce 0x1264587807d0186)))))))) (q (q (q (q (q (q (q (w 0x1a1c0b48eb1074a 0x4463d815100e6 0x257c0088e0b00ae 0x1d2c24a407d8022) (w 0x1d4c3b880c5177e 0x16b439087290c9a 0x1f5c5b48afb15e6 0x2f4488890d0102)) (q (w 0x29dc16f80870186 0x14f41d2821513d2 0x15645aa40819c16 0x50416a857b0c7e) (w 0x21625f82370652 0x1434119819915e5 0x2b2456f8c3b02c6 0x2c404280f10f02))) (q (q (w 0x1c4c43983a5097e 0x2bec3918a290e42 0x145404c8236810b 0x2bec04280c301fe) (w 0xe94705808100fe 0x15c039807d1d62 0x44703801100a6 0x444e8801112be)) (q (w 0x150c562869080a7 0x440d78e0a80af 0x14e00889d100a6 0x2afc03c807503a9) (w 0x3c468a819d0542 0x1ce10680310ece 0x15203ac33d0705 0x84472840558116)))) (q (q (q (w 0x1564119832e80fb 0x31c474581708103 0x27dc3418074810b 0x50454a81950dbe) (w 0x8407481e512a2 0xe942e98081010a 0x102010c5a9149a 0x8403c808d033a)) (q (w 0x228c2a940218b72 0xd742288a9d00eb 0x8609580210b8a 0x19fc026806903a9) (w 0x672034c5d503ea 0x7d43b387790122 0x25e432181ca8103 0x3c41998e150d0a))) (q (q (w 0x14bc2098a5d0b86 0x1ca043c5590466 0x107c04340738102 0x200c0428b910b6a) (w 0x1cc0208315011a 0x253c4b5877908a2 0x1ce029807d0256 0x2060a080e918dd)) (q (w 0x9f201cc0390081 0x84452282fd0066 0x114435186a906ba 0x2d2c4d1896d04e2) (w 0x56c05240338b2a 0x21e2bf845c810b 0x1542048c36b1341 0x5f204cc961156a))))) (q (q (q (q (w 0x16a052c21d039e 0x16e2838509096a 0x35a40a480a50659 0x78411e40a585b2) (w 0x129c210802308b6 0xb2427d858d0b12 0x1ab460940239636 0x87401140a9849a)) (q (w 0x1af43ab876b00b2 0x2bbc37089791316 0x8e16c8105175e 0x23c387877115a9) (w 0x23e0a4814d014a 0x6c00e8f230659 0x1a9c50186708037 0x2c7437086171316))) (q (q (w 0x218c489808f166e 0x16a4011801b07ce 0x1ab47a8810505b2 0x1ab44b4401b9d26) (w 0x6c28a89170c06 0x163200dc0c30152 0x23241c581050a6a 0x93400d88c7114e)) (q (w 0x31a00dc6250186 0x10477681670d26 0x763568e1104ba 0x2041fc841f05e5) (w 0x1b82011c863121a 0x17740ca86170316 0x2fb43888a8a811f 0x265c33a83310f62)))) (q (q (q (w 0x55c0e48092814b 0x20144e040938982 0x219405f84190b06 0x8c04780790126) (w 0x15642b385651722 0x1fe47538a7f1546 0x1a9c18089131232 0x7400d8e110082)) (q (w 0x3dc08080f11ea2 0x3242011c24d1826 0x12e3be804b03ee 0x1143f082ed0ef1) (w 0x12c1fc81110f22 0x21e4095894f12d6 0x3f408080230c06 0x10435383010b52))) (q (q (w 0x93460982d91c22 0x2192011cf51003a 0x5c040809306c6 0x244c7a88aef011e) (w 0xaf42ec40819722 0x2fc20c83631382 0x29400b809310ca 0x15645c8808100f2)) (q (w 0x24647538a7f1546 0x10435383011226 0x304c16c801b1c22 0x8c7a8801d049a) (w 0xe9c75b868c802f 0x1b7c68189f71452 0x2c72040c19715de 0x204045847f07f2)))))) (q (q (q (q (q (w 0x21e44a7896b0096 0x3d4401180170c06 0xb6435383010b52 0x5e00e824d1826) (w 0x16c06383fb0109 0x43443240238b06 0x2a8c04980230086 0x218c48c8e7f008e)) (q (w 0x304c16c86a7121a 0x1de2025c50d049a 0x2a8c0118043021a 0x253c4b58983008e) (w 0x12c30188790256 0x1a9c16c80170a1a 0x934609801d0036 0x1bc02d40179e0a))) (q (q (w 0x189435680168037 0xe24144832c802f 0x1b7c37089f70d7a 0x182c68088c70f8e) (w 0x3904352806a803b 0x9344568c131162 0x244c53f89188047 0x3d44353849b161e)) (q (w 0x11e00b8a0d02a2 0x1872025c5150165 0x2cf408488650086 0x39fc06784a50a0e) (w 0x2c3c48b89131232 0x12c06186a70936 0x54416c80470a1a 0x3c1400b8a0d0046)))) (q (q (q (w 0x27c59040438d5a 0x1a9400e8e8505aa 0x24246808595036e 0x763058e11115a) (w 0x2cdc68086031911 0x30c00987750dce 0x59c4d6835d0472 0x74020825d0936)) (q (w 0x10c01186a70d5a 0x1ab463a8017049a 0xf8477340138d56 0x15642a8818701b2) (w 0x39401f891914fe 0x1fe428a84bd0d4e 0x180c48b881b1c96 0x30045f980c70256))) (q (q (w 0x38c0d181a90586 0x24061819b18ea 0x1aac70880410026 0x31545be8a4e802f) (w 0x54435383010936 0x24061824d0056 0x3c143558c75141a 0x5e3568013002e)) (q (w 0xfac47080d10535 0x2b3c06382030f06 0x1a9c5f98cd3009e 0x38c02082c30d56) (w 0x97463a8e110346 0x5c00980090336 0x4e356895f0d5a 0x28ba00bc515025d))))) (q (q (q (q (w 0x147403840138026 0x8e26081b2803b 0x154c2528b8f1539 0x8c3b484510a9a) (w 0x245c74288908057 0xae4dc802a807f 0x25fa021c2c30081 0x7fc020404783ba)) (q (w 0x1ae12980408097 0x102037c2470081 0x83c02040718416 0x21610080408103) (w 0x102045c9c10081 0x834020408f853e 0x27e14980408127 0x102052c2bf0081))) (q (q (w 0xa0453640a98572 0x2c660180408157 0x102059ca3f0081 0x226c02040b99892) (w 0x2f614082128177 0x10205fc5770081 0x333402040c59822 0x3266708040818f)) (q (w 0x102065cd3b0081 0x1d7c02040cd94a2 0x3464b18040819f 0x10206ccc150081) (w 0x35ac02040db9ade 0x3966b2804081c7 0x95a073c3570081 0x287402040e98502)))) (q (q (q (w 0x3ce761804081d7 0x10207fc3910081 0x3bb402041078992 0x42e4d680408213) (w 0x102086c3ff0081 0x364c02041118e0e 0x4664368040822b 0x10208dcbc10081)) (q (w 0x2224020411d9db6 0x4c61da8040825f 0x102099cf390081 0x35540204139871e) (w 0x50e4188040827f 0x1020a5c38d0081 0x3574020414d954a 0x58e3348040829f))) (q (q (w 0x1020b3c6f10081 0x227402041698b22 0x5c6408804082d7 0x1020bacabb0081) (w 0x30cc020417d9b66 0x6264118040830f 0x1020c5c2250081 0x99c020418d8dc6)) (q (w 0x3e0078040831f 0x1020c8c2450081 0x27a40204199903a 0x29e0538040833b) (w 0x1020d0c4890081 0x17ac02041a3858a 0x6a61f88040834b 0x102094c1290081))))))) (q (q (q (q (q (q (w 0x49c02041b38c92 0x6d66b18040824f 0x1020dcc2e10081 0x10bc02041bd85be) (w 0x70e2db80408383 0x102090c1210081 0x1a402041c584de 0xc6018804080d3)) (q (w 0x102048c0910081 0x13402041c79a2a 0x7260f68040809b 0x30a020c1f50081) (w 0x1ab400941cb8012 0x7366c087048027 0x73e009805314a5 0x33dc53c847b0395))) (q (q (w 0x75642783a51082 0x2c1a0ebc6150b4d 0x1c845d78059050a 0x1c5c38986bf0d7a) (w 0x1aa40e741db8e36 0x1acc1ed41df92be 0x796354895e83c3 0x28ba0f5c1051aa5)) (q (w 0x7b600981df0022 0x7564268a8903a9 0x16ec3e185590055 0x13ac3908a790a1a) (w 0x2a240ea8e03074a 0x213455386a5109e 0x210c16c8839064a 0x756352884e8057)))) (q (q (q (w 0x7ce28a81ef89d6 0x2a9c0f9802b0185 0x210c41c8325109a 0x19d40c887b08057) (w 0x1a944278a89074a 0x72c4308515026e 0x213455388430056 0x4441b8839064a)) (q (w 0xae0f6801303be 0x4c0ef80111079 0x29e2015c02b0c16 0xd6433a41918ab2) (w 0x1dbc388898b064e 0xac3ca41cb8eea 0x460ef80130022 0x180c3e9402b8d46))) (q (q (w 0xd746cb812b113e 0x49408a806d00b6 0x1c5427e41f3895a 0x12941ce84070702) (w 0x13cc1918b130162 0x227c07682ff06ba 0x174c33c867f00da 0x55c25285508163)) (q (w 0x20420380b9141e 0x17042df81f9013e 0x3b433e80b081db 0x77c354802b064a) (w 0x2c616c823f0022 0x27dc46f83a50701 0x164095870b0c06 0x9a40b381f906ba))))) (q (q (q (q (w 0x354c02780b10466 0x2f6411f8013020a 0x443548f0505b2 0x30c517802b03be) (w 0x44354832503e6 0x2cfa02cc02b03be 0x1e3463a80590bca 0x3a42f18ce50222)) (q (w 0x4c3548d070bfe 0x1660ef802b0022 0x2a74055811503b1 0x175c03a88a3184a) (w 0x1645ba844b08d6 0x77202cc02b03be 0x5fc055c0231372 0x3c145178a31034e))) (q (q (w 0x16400981b917b2 0x44092802b0bfe 0x2432058ce1103be 0x1240c1894f0c06) (w 0x2aac1a481d10292 0x6bc0ed81e10702 0x28c451783a505b2 0x4c63a8bd91e0a)) (q (w 0x30c0ef802b0b52 0x42024c0b11c22 0x1aa402440b18d52 0x14cc05540498022) (w 0x28c451781a702fe 0x440098bd91e0a 0xada055c02b03be 0xb6408281eb04fe)))) (q (q (q (w 0x27d45ec8f05145e 0x2ac06180630ae6 0x16401580130372 0xe943cd40638092) (w 0x2f647828a3105b2 0x11d425285530282 0xac009806316da 0x12422580590b1e)) (q (w 0x12600886a91c22 0x10a400c815103ad 0x2f645188a2f0936 0x3c140098a0d18ea) (w 0x12602480198056 0x12202cc1af145d 0x28c2024c013025a 0x16463a40638026))) (q (q (w 0x2c4024405980c6 0x36942dc8b948093 0x3ac07881c70c86 0x17f42f6805b0bbe) (w 0x11440dc858f1a1e 0x8c4dc81e70212 0x28bc0d3817f0a66 0x28c41d282d900de)) (q (w 0x1247828bd91c22 0x4c0ef80110056 0x162c30986908047 0x1d6c3ba87c1007a) (w 0x24344318185035a 0x7841a281050c06 0x6aa01ec2d9074a 0x78c20482b508aa)))))) (q (q (q (q (q (w 0x21e44a789130136 0x7841a28349007a 0x28bc1d282d9020a 0x2f6401180c304b2) (w 0x16a47828a3118ea 0x4c0ef802b0092 0x4435480191c22 0x6600886a900b2)) (q (w 0x112c235805100e9 0x2ccc30a80fa8047 0x1bc2ac82c10bda 0x131418f800d0132) (w 0x8c036816706ba 0x42463a8bd9074a 0x28c409e85950052 0x1a8c3ca81b71e0a))) (q (q (w 0xc940ef80190022 0x8c44c240238026 0x8c63a8a0d17b2 0x4435180131462) (w 0x643ca8f05036e 0x31d2011ce1103be 0x643ca8063035e 0x44354802303be)) (q (w 0x2ccc30989fc8023 0x661d285690c2a 0x132011c3d9043d 0x37a4035826d06c2) (w 0xa60498091019a 0x304a015c6a303d9 0x4c2cf403d8022 0x47c2934049807a)))) (q (q (q (w 0x4c02080691c96 0x47429540418126 0x24c01886510382 0xc6c0b8851880a3) (w 0x64c03c81410052 0x30c02880f1032e 0x2a8c39089790082 0x24430180191d96)) (q (w 0x28bc0b68a0d074a 0x1ca00cc95f1e0a 0x8648980130042 0x1340ad84510385) (w 0xddc0e2836d1eca 0x253c01c8aa30042 0x5b4506801910f2 0x3c145178c7512be))) (q (q (w 0xf4048804917b2 0x66015801303da 0x257c0b680331419 0x1245ec8f05145e) (w 0xac00c803d0d5e 0x4c0968e110026 0x860ce81bc8033 0x4c02981c91069)) (q (w 0x20f430580190022 0xa60098053039e 0xd3c42185bb03dd 0x20e43f58837109a) (w 0x440098053106a 0x73c41e860b0032 0xa6014801300a6 0x20d408780310f29))))) (q (q (q (q (w 0x234c427402b8022 0xc4352872b038e 0x30c5df89730eea 0x213442184910056) (w 0x1f2441e8839106e 0x20d404980190052 0x73c008801300a6 0x20dc57d81d48057)) (q (w 0xc600c80131072 0x1dc442185bb198d 0xac3f580310e52 0xa43e4883d1072) (w 0x14c67c801300a6 0x8410a40298026 0x213400c88611086 0x440098053106a))) (q (q (w 0x4c3ff40218052 0x21840e480188057 0x14c41a802b0042 0x33e401480110026) (w 0x62008c01300a6 0xdf4008c0110d52 0x6617180108027 0x42010c2eb0021)) (q (w 0xee400840298766 0xc612580108057 0x42019c2550021 0x1c3400840399bce) (w 0x1060b08010807b 0x42024c15f0021 0x564008404d82ba 0x14e1db801080a3)))) (q (q (q (w 0x4202cc1550021 0xe5c008405b8726 0x1a61ca801080c7 0x42035c3c10021) (w 0xbc4008406d8736 0x1d617a801080e7 0x42048c3bf0021 0x29a40084099877a)) (q (w 0x2ae3d480108137 0x42058c8990021 0x288c00840b38166 0x3a660b8010819b) (w 0x4205dc0bb0021 0x3cac00840c7818e 0x3b66fc801081d7 0x4207dca7d0021))) (q (q (w 0x1a740084109995a 0x45639e80108223 0x4208fcd390021 0x254c00841259a5e) (w 0x33e0678010825b 0x4209ec95d0021 0x1dfc008414996c2 0x346068801082a3)) (q (w 0x4206cc0d90021 0x38c00840db81b6 0x396072801081c7 0x2073c0e70021) (w 0x38e400840018026 0x55e165801082ab 0x420accc8f0021 0x3b8c008415b9dbe))))))))) (q (q (q (q (q (q (q (q (w 0x57e6de801082bb 0x420b0cd7f0021 0x28d40084167942e 0x5c64be801082db) (w 0x4208dc11b0021 0x138c008417f9582 0x4be09780108307 0x420c2cdcd0021)) (q (w 0x1bb400841318262 0x4ce0998010833b 0x420d3cf3b0021 0x51c00840af815e) (w 0x2b60568010828f 0x4209cc1390021 0x50c00841ab837e 0x6b61dd80108287))) (q (q (w 0x420a5c14b0021 0x93c008414d829a 0x58e0b18010836f 0x420dcc73b0021) (w 0x3d3400841bd9c26 0x70632d8010837f 0x420e1ce250021 0x5ac00841c59532)) (q (w 0x71e310801082d7 0x420bac1750021 0x61c008417d82fa 0x7261158010830f) (w 0x420c4c1890021 0x634008418b8316 0x63e0c78010831b 0x420e7cc090021)))) (q (q (q (w 0x29c008400f801e 0x6860d08010814f 0x42050c0a10021 0x4a400841a98352) (w 0x5ce0b980108253 0xc0a091c1230021 0x3b6400840138026 0x3be077801083a3)) (q (w 0x420eac5250021 0x94400841b38366 0x486090801083af 0x6da008c02d0021) (w 0x172016c36b0096 0x3b1c4e8807f0c8a 0x52c6c0804b9d62 0x4cc02d806d073a))) (q (q (w 0x1762cb819d0bda 0xf440c0817b016d 0x1ab40c3407f8d5a 0x8b403f88470ade) (w 0x5a400680cd0e0a 0x6e40e78d2501be 0x12a03fc1230236 0x3b1c4e8883f0762)) (q (w 0x1fc02680e51b02 0x67409985ed00ba 0xe44af80a70b2e 0x1760d68aa08097) (w 0xf744548b371071 0x239205bc72b0dce 0x22cc42186e50242 0x30c05b87751b9e))))) (q (q (q (q (w 0x1741e881e901a2 0xa846c081371e4a 0x50402680490296 0x16c0368143073a) (w 0x2140a48174819b 0x5a4295870503a6 0x12c066802100ea 0x8601c895f014e)) (q (w 0x2240bf807f02e9 0x13406c810d0196 0x1ab43ff89f510c2 0x844af80a70072) (w 0x165c0d4402183ca 0xe40bf816702c6 0x62403883368097 0x1741e8810903d2))) (q (q (w 0x39403b811100b6 0x60c02580410092 0x84126803901fe 0x2ec063402192be) (w 0x17654e80c68097 0xe40c481090269 0x12e02e804a80e3 0x1d6689818902c1)) (q (w 0x2acc284803501d5 0x50403c8122806b 0x12a03fc193032e 0x42c063404b8b2e) (w 0x774083817e810b 0xa4409d80350c72 0x1fc3b180f10a1a 0x1c8439489790ee2)))) (q (q (q (w 0x157c4e8834d028e 0x31ec75886a5010a 0x1dac008803e806b 0x30c07789790d7e) (w 0x1a94763804b006a 0x257c52986ad1816 0x257c3548e0b0042 0x2240b081748023)) (q (w 0x218407080cb018e 0x12c356801113ea 0x464af80210072 0x31c02e8a9f0245) (w 0x69201ac0210b2e 0x4f418b89c9165a 0x270c68980dd0676 0x1740d686af020e))) (q (q (w 0x5ac09681731c6a 0xe401a807302ce 0x12e008824d0042 0x1fe028805903d1) (w 0x27c3c68361036d 0x36a037c02d00de 0xaa2042c00d0122 0x6541ee809180f2)) (q (w 0x1b9c224884111c6 0x33a43ba876d0e56 0x13c0a0839d14de 0x5fc096817303ae) (w 0x6ac12680390d46 0x84354813100e6 0x27e008804b006a 0x1b7c1ee80911851)))))) (q (q (q (q (q (w 0x5041ce84490e46 0x4b40b981d7009e 0x1cc01c86a302fe 0x24b447286a90262) (w 0x934010809f1086 0x246008804b006a 0x72464f81610251 0x24400487ff13ea)) (q (w 0x12c016803500e6 0x260108011049a 0x462008c34d028d 0x3b4748808f0452) (w 0x1547974021839e 0x414388843b0026 0xd655f83d08027 0x12e0ca8b370aa9))) (q (q (w 0x96012802701d5 0x347c09a80a50375 0xac0bb809901c6 0x2a408840278336) (w 0xac4454055814a 0x73c68f40738132 0x32048c17d0162 0x6d40e781b9015a)) (q (w 0x6d4048400d8012 0x24601c80090d4e 0x21406280a51a49 0x6e40e781230012) (w 0x21604886af0072 0x14aa048c0a50189 0x28204fc1c1039e 0x1b5a042c009010a)))) (q (q (q (w 0x29e47988e50b32 0x2894459856913c5 0x2a645f88c11026 0x7c1a68a61046d) (w 0x7e0828a6f014e 0x1b2033cad700cd 0xbbc2b0409f813e 0x211405480c3014e)) (q (w 0x3242de850b13ea 0xe7429581d50332 0x3403c80df01ae 0x5fc08d81cf0372) (w 0x4fc04f818d0246 0x27e01c8009010a 0xa840478dd71935 0x1cc0ac802b020a))) (q (q (w 0xe740c28099025e 0x30c00f80a880e7 0x202c2b18a78803f 0x3654420884f1512) (w 0x9ec16040a79072 0x18c0e7806d0a56 0x21404f8039027e 0x1ac0b840858012)) (q (w 0x16402881e906ba 0x1240238008813f 0xb4a023c0850082 0x39435381c1013a) (w 0x23c017818b010a 0x11c00480390102 0x22c04e85d88153 0x2760c480810a76))))) (q (q (q (q (w 0x9cc01a8029017d 0x1dac6e78c74806b 0x2afc0d1804b12f2 0x274061803502e2) (w 0x204047802f0152 0x13407280470316 0xe404281410012 0x29464980ae806b)) (q (w 0x282c0084047818a 0x7e46098f511462 0x16c0e182d501d6 0xd402e86a7035a) (w 0x21401c8047013e 0xa468f409d8012 0x3742854029815a 0xa435740a581aa))) (q (q (w 0xe402e8009008e 0x2a604e8035010a 0x24aa057c74f18e9 0x2bc078850b151e) (w 0x39c1988a6f0346 0x100426586af0086 0x3ac0598c210bfe 0x70c09281f10626)) (q (w 0x5c402d80e902da 0x11c04e80a9034e 0xe40a08009013e 0x276042803500ba) (w 0x1a9c0358abf02e1 0x28bc1778a3080d7 0x14e1ce80531826 0x283418087991ba1)))) (q (q (q (w 0xb5451781950dbe 0x30c035805300b6 0x23c03c800f022e 0x62c0408e3503a6) (w 0x2401a809d000a 0x1601c80850282 0x22a01ac0950171 0x204047802f0c4e)) (q (w 0x1040728137006a 0xe400280850092 0x4dc04a40358012 0x294610808f0e0a) (w 0x1740b0810702ca 0x3c00f80a680a7 0x69c0a680cf073a 0x1740b0813f0d4a))) (q (q (w 0xe4002803500a6 0x293a00fc009010a 0x2da033c06714de 0x19c0748765073a) (w 0xa846c0810702ca 0x58402980c3003e 0x21401a805d0282 0x7e01c80050d4a)) (q (w 0x12c41a80111071 0xea43cf872b0dce 0x30c015805b05aa 0x66400781171a3e) (w 0x20471a81cd011e 0x163c352801f0316 0x2140a0803500ba 0x2401c8005027e))))))) (q (q (q (q (q (q (w 0x5840128070800b 0x10c1898b1f033e 0x38c01483eb00b6 0x6d4056817d1a3e) (w 0x3e0cd80090d4e 0x9455f802702e1 0x1740e981a100ea 0x13402c8051013e)) (q (w 0x3c4fa800f0012 0x3e0028039010a 0x27d409b805903a5 0x1400786ad10c2) (w 0x22002c039010a 0x74a007c0050142 0x2455a85951b22 0xe4002800f0d4a))) (q (q (w 0x3abc7644005810a 0x3e04980f302a6 0x17c05986990d5d 0x38c59c8d4f186e) (w 0x2afc03182731a3e 0x63c126870500aa 0x24c00780eb0072 0x28ba008c009000a)) (q (w 0xd0c430801f82f2 0x440a08139067e 0x63c03c82a100aa 0x93401c80eb0e0a) (w 0x1400780930146 0x38c3aa400f8012 0x1c140b18077029e 0x1400780930072)))) (q (q (q (w 0x180c73440058012 0x16e427386850686 0x14ac039811d0afa 0x30c04a817d0122) (w 0x1544571856d0d3e 0x4ac16a8acd00f2 0x2ec031802101ae 0x340e781b900da)) (q (w 0xe400480050d46 0x3e2f980ee801b 0x22c4254814510a5 0x6cc295400f801e) (w 0xe40bf81d50372 0x3c5174011801a 0x7e4610850b0186 0x1e461a8a6f0e0a))) (q (q (w 0xb545668c37009e 0x5fc091811b0176 0x1435186ab02fa 0x73c008800d0072) (w 0x1aac1e8400d8072 0x124020817103ce 0x7a2007c6a3009a 0x3e00780490082)) (q (w 0x28bc60986571419 0x110c61080a50186 0x9cc539870503a6 0x5c40238d1f009e) (w 0x24351817d013e 0x1401c800d001e 0x1d7451480568023 0x18541ee87210e46))))) (q (q (q (q (w 0x31d428983b11226 0x28c45178a0d17b2 0x1aac0278a6f0282 0x3c008807f0d46) (w 0x3601c8005001a 0xb4c55f827302e1 0x22401780b50d56 0x3e040808f0e0a)) (q (w 0x21840ea80910a55 0x34355817f13ea 0x240028039001e 0x1aac04f89f48023) (w 0x1401c800f001a 0x3e008800d8012 0x3c01c800d039d 0x1435480090142))) (q (q (w 0x46c08a8c34801b 0xb4351824d02fe 0xd84093806f0e0a 0x240498005036e) (w 0x1e400f400f801a 0xd0c051824d0ffe 0x1bc38282a106da 0xd84093800f0282)) (q (w 0x340498005036e 0x1dc36a400f8012 0x49c0378705001e 0x24c01681b706c2) (w 0x160048005001a 0x10ac01140099c0a 0x1e9c6e086730cea 0x15aa006c34d0e42)))) (q (q (q (w 0x743b1400f81fa 0x1dac36f8a290abe 0x88c1ef401192f2 0x36322800c803b) (w 0x1200fcbf90009 0xcc2f4402199f2 0x1a94708402388a2 0x38440024025800a)) (q (w 0x143568a56804f 0xa940064029804e 0xf4c0cb83e512f2 0x19ca015c863121a) (w 0x262c390800d003a 0x642006c6e112f2 0x112c3cb85530362 0x7648c801b07f6))) (q (q (w 0x301c252891f07bd 0x29e428683ab0a0e 0x7dc485855f0946 0x7448483530ef6) (w 0x218c48685a9000a 0x50448b8a031232 0x1fe40068641032a 0xac07880f70202)) (q (w 0x246472e8a03122e 0xa4305890d10c6 0x242d480050d52 0x33e4013860f004a) (w 0x1aa4708400d800a 0x7dc6d5402b800a 0x3c4286877b0a0e 0x3c195867508b2)))))) (q (q (q (q (q (w 0x1c9443987c31316 0x237c79783df0e42 0x245c43185a90d5a 0x3cbc5b8400f811a) (w 0x3c06186ad11be 0x280c013828d050e 0x94004808d0056 0x1467c8005001a)) (q (w 0x7ec3fc400d803e 0x93446f834306b6 0x7e0aa815c801f 0x6c2016c15f03a1) (w 0x222a017c39d0156 0x1b407d82070062 0x15b201ac33b0682 0xd416a86c3094a))) (q (q (w 0x10630580048073 0x54419f85bd0379 0x29e428683430a12 0x10e32583ab07ee) (w 0x1ec291851d010d 0x28a44c583d50cea 0x11e36f86e1012e 0xa940238287032d)) (q (w 0x7c48440498546 0x44007839d005e 0x24340cb83e513c2 0x7e48c824d11be) (w 0xe433a810f1cfd 0x1c8439287c31316 0x245c12688df07be 0x6c2fa8022805f)))) (q (q (q (w 0x56c3fc8865021e 0xbc1a1835b001e 0x245c557824d11be 0x74200dc6a51232) (w 0xf74027800f073a 0x145418d8bb107be 0x93446f801b120e 0x8e3528919122e)) (q (w 0x1064089803b006d 0x74400c852b0422 0x13c1ce815700d2 0x5c0a289af0186) (w 0x1240a080231212 0x245c3528aaf1232 0x2434431824d11be 0xbe002860f0b52))) (q (q (w 0xf7c011800f02a9 0x25e400887211212 0x1e4041802f0326 0x183c0028049003e) (w 0x237c431890d0b52 0xac48b8aaf049a 0x9c35280411232 0x7473f401f801a)) (q (w 0x3a1a00ec9170cea 0xf540a88ba702ae 0x1e9c3db801d0686 0x245c55780390f86) (w 0xa9c3eb86a51232 0x7612688df000a 0x55c4128e8713c5 0x89c0df8d750062))))) (q (q (q (q (w 0x237c07c85150ff2 0x3c43528919049a 0x14ac1b487f88047 0xd4c0ab80f502a2) (w 0x10c0a28c07009e 0x7400c8e851212 0x50401180c3006a 0x246448b8863121a)) (q (w 0xa9c3eb80f10d4a 0x378412688df000a 0x1415182a5008e 0x218c48685a90c1e) (w 0x245c557824d11be 0x219200cc6a51232 0xfb41a1800f0136 0x1fe45d88001008a))) (q (q (w 0x241c08180f90a2a 0x237c431853d0036 0x246448b8aaf049a 0x3040a080190d4a) (w 0x8440e3807c8003 0xe7403181d10062 0x5144d780c3009e 0x5040008909002e)) (q (w 0x2abc12688df10c6 0x3c43528919122e 0x14345e540018032 0x13454a800f0362) (w 0x93446f801b02aa 0x6e3528919122e 0x1340a8809903a1 0xfb40278343001e)))) (q (q (q (w 0x6c48385151762 0x245c557824d11be 0xb2007c6a51232 0xd0c251850d152a) (w 0xe743eb815702a2 0x26bc0618da7009e 0x242400b801113de 0x3c400c8001001e)) (q (w 0x24343078005003e 0x2abc12688df10c6 0x10448c802b122e 0x242c00680270d4a) (w 0x601080090082 0x182006ca570009 0x4002802907a6 0x4c4d381968003))) (q (q (w 0x101c27d875b0dce 0x1e5456780bd03f2 0x30c00080050b2a 0x460b786e0801f) (w 0xff400385d11201 0x16540de880d002a 0x4e30581aa800f 0x123c001811f0079)) (q (w 0x5e0008595097e 0x3c58d84a5000d 0x32044788515000f 0x43ca800511ca) (w 0x1d6c27d400f8186 0x1454384843f080e 0x146ec8105069a 0x6600085950d52)))))))) (q (q (q (w 0x251c1b38011175d 0x41400780190dca 0x43ca86a5000a 0x9c35480170186) (w 0x40038794801f 0x3c5fc40078186 0x140098009000a 0x3a14345400f8002)) (q (w 0x28a4305890b1232 0x29140fc832d0e16 0x2c16a85ed0ba2 0x5430f82c10c86) (w 0x270c2818033131e 0xc0e280f1017a 0x16540de800500ca 0xa340e540038002))) (q (q (w 0x245c28a803f000e 0x414305890b1e5e 0x3c00280030186 0x16540158025004e) (w 0x240028bf90002 0x400280130042 0x6bc6cc80048007 0x140698003001a)) (w 0x28e930002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h79 h95 h97 h103 h112 h117 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568446 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3934,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z949,(R u98 Z1739 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z309,Z4013,Z309,Z309⟩,Z1129,(R u55 Z1970 55),(R u128 Z3116 128)⟩,⟨⟨Z529,Z4097,Z529,Z529⟩,Z1288,Z2205,Z3553⟩,⟨Z717,(R (R Z1469 u31 31) u61 61),Z2448,Z3794⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3952 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z981 18),(R u34 Z1800 34),(R u128 Z2899 128)⟩,⟨⟨Z385,Z4031,Z385,Z385⟩,Z1182,(R (R Z2058 u103 103) u112 112),(R Z3228 u125 125)⟩,⟨⟨Z593,Z4117,Z593,Z593⟩,(R u82 Z1334 82),Z2239,Z3614⟩,⟨Z780,Z1502,(R u98 (R u82 Z2577 82) 98),Z3848⟩⟩,⟨⟨⟨Z187,(R Z3971 u79 79),Z187,Z187⟩,(R Z1046 u53 53),Z1850,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4049,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1215,Z2103,Z3339⟩,⟨⟨Z618,(R Z4135 u112 112),Z618,Z618⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3661⟩,⟨Z797,Z1536,(R (R Z2642 u119 119) u123 123),Z3879⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3991,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1083 18),(R u34 Z1922 34),Z3001⟩,⟨⟨Z455,Z4068,Z455,Z455⟩,Z1260,(R u98 Z2148 98),Z3463⟩,⟨⟨Z664,Z4155,Z664,Z664⟩,Z1424,Z2333,Z3737⟩,⟨(R u18 Z894 18),(R u128 Z1645 128),(R u117 Z2745 117),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3939,(R u65 Z28 65),(R u65 Z28 65)⟩,Z953,Z1751,(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z317,Z4017,Z317,Z317⟩,(R u55 Z1142 55),Z2011,Z3196⟩,⟨⟨Z542,(R Z4104 u103 103),Z542,Z542⟩,(R u18 Z1302 18),(R (R Z2221 u111 111) u123 123),Z3572⟩,⟨Z721,(R (R Z1473 u31 31) u61 61),(R (R Z2458 u47 47) u64 64),Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3957,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z997 82),(R u34 Z1812 34),(R u128 Z2905 128)⟩,⟨⟨Z398,Z4035,Z398,Z398⟩,Z1191,Z2076,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z600,Z4122,Z600,Z600⟩,(R (R Z1364 u31 31) u59 59),Z2243,Z3618⟩,⟨Z784,Z1510,Z2594,Z3859⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3977 u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1057,(R Z1875 u53 53),Z2969⟩,⟨⟨(R u1 Z424 1),Z4054,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1222,(R Z2114 u97 97),Z3395⟩,⟨⟨Z630,(R Z4140 u112 112),Z630,Z630⟩,Z1399,Z2309,Z3691⟩,⟨Z820,Z1545,Z2652,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3996,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1094 18),(R u98 Z1936 98),Z3016⟩,⟨⟨Z497,Z4072,Z497,Z497⟩,Z1267,(R u98 Z2157 98),Z3488⟩,⟨⟨(R Z668 u79 79),Z4163,(R Z668 u79 79),(R Z668 u79 79)⟩,Z1428,Z2345,Z3756⟩,⟨(R u82 Z903 82),(R u128 Z1652 128),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3918⟩⟩⟩,⟨⟨⟨⟨Z88,Z3943,Z88,Z88⟩,Z963,Z1769,(R u55 Z2860 55)⟩,⟨⟨Z329,(R Z4022 u103 103),Z329,Z329⟩,Z1161,Z2020,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z554,(R Z4108 u103 103),Z554,Z554⟩,(R u82 Z1319 82),Z2226,Z3579⟩,⟨Z735,(R Z1494 u95 95),(R Z2511 u53 53),Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3962 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),(R u98 Z1826 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z402,Z4040,Z402,Z402⟩,Z1200,Z2088,Z3317⟩,⟨⟨Z607,Z4126,Z607,Z607⟩,Z1370,Z2258,Z3633⟩,⟨Z789,Z1516,Z2604,Z3864⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3981,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u117 Z1064 117),(R u117 Z1898 117),Z2989⟩,⟨⟨(R u65 Z440 65),Z4058,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1228,(R u34 Z2122 34),Z3437⟩,⟨⟨Z634,Z4146,Z634,Z634⟩,Z1404,(R (R Z2325 u111 111) u125 125),Z3706⟩,⟨(R u18 (R u1 Z836 1) 18),Z1552,Z2680,Z3902⟩⟩,⟨⟨⟨Z287,(R Z4000 u112 112),Z287,Z287⟩,(R u82 Z1109 82),(R u98 Z1943 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z512,Z4077,Z512,Z512⟩,Z1274,(R u98 Z2163 98),Z3496⟩,⟨⟨Z695,Z4167,Z695,Z695⟩,Z1437,Z2363,Z3762⟩,⟨(R u82 Z910 82),(R u34 (R u1 Z1668 1) 34),(R Z2776 u53 53),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3947,(R u1 Z99 1),(R u1 Z99 1)⟩,Z970,Z1792,(R u55 Z2866 55)⟩,⟨⟨Z353,Z4026,Z353,Z353⟩,(R Z1178 u119 119),Z2031,(R u128 Z3218 128)⟩,⟨⟨(R Z564 u79 79),(R Z4113 u103 103),(R Z564 u79 79),(R Z564 u79 79)⟩,(R u82 Z1328 82),Z2231,Z3594⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1498 u125 125),(R u34 (R u18 Z2551 18) 34),Z3835⟩⟩,⟨⟨⟨Z172,(R Z3966 u79 79),Z172,Z172⟩,(R u82 Z1011 82),(R u98 Z1836 98),Z2958⟩,⟨⟨Z406,Z4044,Z406,Z406⟩,Z1211,Z2094,Z3327⟩,⟨⟨Z614,Z4131,Z614,Z614⟩,(R (R Z1389 u95 95) u123 123),(R Z2270 u112 112),Z3641⟩,⟨Z793,Z1532,Z2624,Z3874⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3985,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1076,(R u34 Z1910 34),Z2994⟩,⟨⟨(R u65 Z447 65),Z4063,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1248,(R u34 Z2132 34),Z3452⟩,⟨⟨Z652,Z4150,Z652,Z652⟩,Z1412,Z2329,Z3722⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1628 u31 31) u64 64),Z2699,Z3908⟩⟩,⟨⟨⟨Z300,Z4009,Z300,Z300⟩,(R u82 Z1119 82),Z1955,(R u128 Z3108 128)⟩,⟨⟨Z519,Z4083,Z519,Z519⟩,Z1283,(R (R Z2193 u47 47) u59 59),Z3524⟩,⟨Z705,Z1445,Z2375,Z3769⟩,⟨Z917,(R u34 (R Z1729 u2 2) 34),(R u117 Z2787 117),(R Z3928 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3936,(R u65 Z24 65),(R u65 Z24 65)⟩,Z950,(R u98 Z1740 98),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z310,Z4014,Z310,Z310⟩,(R u55 Z1133 55),(R u55 Z1974 55),Z3117⟩,⟨⟨Z530,Z4099,Z530,Z530⟩,(R u18 Z1290 18),Z2211,Z3559⟩,⟨Z718,(R (R Z1470 u31 31) u61 61),Z2450,Z3795⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3953,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z983 18),(R u34 Z1802 34),(R u128 Z2900 128)⟩,⟨⟨Z386,Z4032,Z386,Z386⟩,Z1184,(R (R Z2059 u103 103) u112 112),(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z594,Z4118,Z594,Z594⟩,Z1337,Z2240,Z3615⟩,⟨Z781,Z1503,(R u98 (R u82 Z2583 82) 98),Z3849⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z3972 u79 79) u112 112),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1051,Z1852,Z2965⟩,⟨⟨(R u1 Z420 1),Z4050,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1216,Z2106,Z3341⟩,⟨⟨Z621,(R Z4137 u112 112),Z621,Z621⟩,Z1394,(R (R Z2300 u47 47) u61 61),Z3670⟩,⟨Z814,Z1538,(R (R Z2645 u119 119) u123 123),Z3881⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3993 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1088 18),(R u34 Z1923 34),Z3007⟩,⟨⟨(R Z484 u2 2),Z4069,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1262,(R u98 Z2151 98),Z3464⟩,⟨⟨(R Z665 u79 79),Z4156,(R Z665 u79 79),(R Z665 u79 79)⟩,Z1425,Z2339,Z3739⟩,⟨(R u18 (R Z900 u2 2) 18),(R u128 Z1647 128),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3940 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,Z960,Z1753,(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z318,Z4018,Z318,Z318⟩,(R u55 Z1145 55),Z2013,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z546,(R (R Z4105 u103 103) u112 112),Z546,Z546⟩,(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),Z3574⟩,⟨Z722,Z1479,(R (R Z2459 u47 47) u64 64),Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3958,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),(R u34 Z1813 34),(R Z2908 u119 119)⟩,⟨⟨Z399,Z4036,Z399,Z399⟩,Z1196,Z2080,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨Z601,Z4123,Z601,Z601⟩,(R (R Z1366 u31 31) u59 59),Z2252,Z3619⟩,⟨Z785,Z1513,(R u55 Z2595 55),Z3860⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3978 u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u117 Z1058 117),(R u117 Z1886 117),Z2972⟩,⟨⟨(R u1 Z426 1),Z4055,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1224,(R Z2115 u97 97),Z3412⟩,⟨⟨Z631,Z4141,Z631,Z631⟩,Z1400,Z2320,Z3697⟩,⟨(R (R Z826 u79 79) u112 112),Z1546,Z2670,Z3898⟩⟩,⟨⟨⟨Z275,Z3997,Z275,Z275⟩,(R u18 Z1095 18),(R u98 Z1937 98),Z3017⟩,⟨⟨Z498,Z4073,Z498,Z498⟩,Z1268,(R u98 Z2158 98),Z3489⟩,⟨⟨(R Z670 u79 79),Z4164,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1429,Z2351,Z3758⟩,⟨(R u82 Z906 82),(R Z1653 u95 95),(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3944,(R u1 Z89 1),(R u1 Z89 1)⟩,Z964,Z1780,(R u55 Z2862 55)⟩,⟨⟨Z332,Z4023,Z332,Z332⟩,Z1167,Z2021,(R u128 Z3215 128)⟩,⟨⟨Z558,(R Z4110 u103 103),Z558,Z558⟩,(R u82 Z1322 82),Z2228,Z3589⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1495 u95 95) u125 125),(R Z2513 u53 53),Z3824⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3963 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1008 82),(R u98 Z1827 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z403,(R Z4041 u112 112),Z403,Z403⟩,Z1202,Z2089,Z3318⟩,⟨⟨Z611,Z4127,Z611,Z611⟩,Z1375,Z2259,Z3635⟩,⟨Z790,Z1527,(R u55 Z2606 55),Z3866⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3982,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u117 Z1065 117),(R (R Z1900 u97 97) u103 103),Z2990⟩,⟨⟨(R u65 Z441 65),Z4059,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1234,(R u34 Z2125 34),Z3439⟩,⟨⟨Z643,Z4147,Z643,Z643⟩,Z1406,(R (R Z2326 u111 111) u125 125),Z3716⟩,⟨(R u18 (R u1 Z838 1) 18),Z1606,Z2681,Z3903⟩⟩,⟨⟨⟨Z288,Z4004,Z288,Z288⟩,(R u82 Z1113 82),(R u98 Z1944 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z513,Z4078,Z513,Z513⟩,Z1277,Z2166,Z3498⟩,⟨Z700,Z1439,Z2364,Z3763⟩,⟨(R u82 Z912 82),(R u34 (R u1 Z1669 1) 34),(R u117 Z2781 117),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3949 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z971 18),(R (R Z1794 u97 97) u103 103),(R u55 Z2869 55)⟩,⟨⟨Z377,Z4027,Z377,Z377⟩,(R (R Z1179 u95 95) u119 119),Z2034,(R u128 Z3219 128)⟩,⟨⟨Z565,Z4114,Z565,Z565⟩,(R u82 Z1329 82),Z2233,Z3595⟩,⟨Z777,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3837⟩⟩,⟨⟨⟨Z173,(R Z3967 u79 79),Z173,Z173⟩,(R u82 Z1012 82),(R u98 Z1839 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z408 1),Z4046,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1212,Z2096,Z3328⟩,⟨⟨Z615,Z4132,Z615,Z615⟩,(R (R Z1390 u95 95) u123 123),(R Z2275 u112 112),Z3642⟩,⟨Z794,Z1533,Z2630,Z3875⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3986,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1077 18),(R u34 Z1916 34),Z2995⟩,⟨⟨(R u65 Z449 65),Z4064,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1251,(R u34 Z2135 34),Z3456⟩,⟨⟨Z653,Z4151,Z653,Z653⟩,Z1413,Z2330,Z3724⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1629 u31 31) u64 64),(R u117 Z2732 117),(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z302,Z4010,Z302,Z302⟩,(R u82 Z1120 82),(R u55 Z1961 55),(R u128 Z3109 128)⟩,⟨⟨Z522,(R Z4085 u112 112),Z522,Z522⟩,Z1285,(R (R Z2195 u47 47) u59 59),Z3525⟩,⟨Z713,Z1446,(R Z2376 u112 112),Z3773⟩,⟨Z922,(R u98 Z1735 98),(R u117 Z2788 117),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3937,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z314,Z4015,Z314,Z314⟩,Z1135,(R u55 Z1977 55),(R Z3121 u123 123)⟩,⟨⟨Z531,Z4101,Z531,Z531⟩,(R u18 Z1297 18),(R (R Z2217 u111 111) u123 123),Z3560⟩,⟨Z719,(R (R Z1471 u31 31) u61 61),Z2453,Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3954,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z984 18),(R u34 Z1810 34),(R u128 Z2902 128)⟩,⟨⟨Z391,Z4033,Z391,Z391⟩,Z1187,Z2064,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z595,Z4120,Z595,Z595⟩,Z1341,Z2241,Z3616⟩,⟨Z782,Z1504,(R u98 (R u82 Z2586 82) 98),Z3854⟩⟩,⟨⟨⟨Z194,(R Z3974 u79 79),Z194,Z194⟩,Z1052,Z1854,Z2966⟩,⟨⟨(R u1 Z421 1),Z4051,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1217,Z2109,Z3372⟩,⟨⟨Z622,(R Z4138 u112 112),Z622,Z622⟩,Z1395,(R (R Z2302 u47 47) u61 61),Z3680⟩,⟨Z815,Z1540,(R (R Z2646 u119 119) u123 123),Z3895⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3994 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1089 18),(R u34 Z1924 34),Z3012⟩,⟨⟨Z486,(R Z4070 u112 112),Z486,Z486⟩,Z1264,(R u98 Z2152 98),Z3465⟩,⟨⟨(R Z666 u79 79),Z4157,(R Z666 u79 79),(R Z666 u79 79)⟩,Z1426,Z2341,Z3741⟩,⟨(R u82 Z901 82),(R u128 Z1648 128),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,Z961,Z1754,(R u55 (R Z2829 u53 53) 55)⟩,⟨⟨Z320,Z4019,Z320,Z320⟩,(R u55 Z1148 55),Z2016,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z547,(R Z4106 u103 103),Z547,Z547⟩,(R u18 Z1306 18),Z2223,Z3575⟩,⟨Z723,Z1481,(R (R Z2460 u47 47) u64 64),Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3959,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z999 82),(R u34 Z1814 34),Z2912⟩,⟨⟨Z400,(R Z4038 u103 103),Z400,Z400⟩,Z1197,Z2083,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨Z605,(R Z4124 u112 112),Z605,Z605⟩,(R (R Z1367 u31 31) u59 59),Z2253,Z3620⟩,⟨Z786,Z1514,(R u55 Z2600 55),Z3861⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3979 u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u117 Z1059 117),Z1887,Z2977⟩,⟨⟨(R u65 Z434 65),(R Z4056 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1225,Z2117,Z3417⟩,⟨⟨Z632,Z4142,Z632,Z632⟩,Z1401,(R (R Z2323 u111 111) u125 125),Z3703⟩,⟨Z830,Z1548,Z2678,Z3900⟩⟩,⟨⟨⟨Z281,Z3998,Z281,Z281⟩,(R u82 Z1103 82),(R u98 Z1938 98),Z3071⟩,⟨⟨Z504,Z4075,Z504,Z504⟩,Z1271,(R u98 Z2160 98),Z3491⟩,⟨⟨Z671,Z4165,Z671,Z671⟩,Z1430,Z2361,Z3759⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1663 1) 34),Z2753,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3945,(R u1 Z90 1),(R u1 Z90 1)⟩,Z966,Z1781,(R u55 Z2863 55)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4024,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R Z1176 u95 95),Z2026,(R u128 Z3216 128)⟩,⟨⟨(R Z559 u79 79),(R Z4111 u103 103),(R Z559 u79 79),(R Z559 u79 79)⟩,(R u82 Z1323 82),Z2229,Z3591⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1496 u95 95) u125 125),(R u117 Z2525 117),Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3964 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z404,Z4042,Z404,Z404⟩,Z1205,Z2091,Z3321⟩,⟨⟨Z612,Z4129,Z612,Z612⟩,Z1381,Z2265,Z3637⟩,⟨Z791,Z1528,(R u55 Z2613 55),Z3868⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3983,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u117 Z1069 117),Z1905,Z2991⟩,⟨⟨(R u65 Z443 65),Z4061,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1235,(R u34 Z2128 34),Z3445⟩,⟨⟨Z650,Z4148,Z650,Z650⟩,Z1407,(R Z2327 u125 125),Z3718⟩,⟨(R u18 (R u1 Z840 1) 18),Z1617,Z2682,Z3904⟩⟩,⟨⟨⟨Z293,Z4005,Z293,Z293⟩,(R u82 Z1114 82),(R u98 Z1948 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z517,(R Z4079 u103 103),Z517,Z517⟩,Z1280,Z2170,Z3505⟩,⟨Z702,Z1442,Z2365,Z3764⟩,⟨(R u82 Z914 82),(R u34 Z1719 34),(R u117 Z2782 117),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3950,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z972 18),(R (R Z1795 u97 97) u103 103),(R u128 Z2896 128)⟩,⟨⟨Z378,Z4028,Z378,Z378⟩,(R (R Z1180 u95 95) u119 119),Z2053,Z3220⟩,⟨⟨Z588,(R Z4115 u112 112),Z588,Z588⟩,(R u82 Z1331 82),Z2235,Z3596⟩,⟨Z778,Z1500,(R u34 (R u18 Z2560 18) 34),Z3840⟩⟩,⟨⟨⟨Z184,(R (R Z3969 u79 79) u103 103),Z184,Z184⟩,Z1021,(R u98 Z1840 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z411 1),Z4047,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1213,Z2097,Z3333⟩,⟨⟨Z616,(R Z4133 u112 112),Z616,Z616⟩,(R Z1391 u123 123),Z2276,Z3644⟩,⟨Z795,Z1534,Z2636,Z3876⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3987,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1081 18),(R u34 Z1917 34),Z2997⟩,⟨⟨(R u65 Z450 65),Z4065,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1256,(R u34 Z2137 34),Z3460⟩,⟨⟨Z654,Z4152,Z654,Z654⟩,Z1421,Z2331,Z3733⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1630 u31 31) u64 64),(R u117 Z2733 117),Z3910⟩⟩,⟨⟨⟨Z305,Z4011,Z305,Z305⟩,(R u82 Z1121 82),(R u55 Z1964 55),(R u128 Z3114 128)⟩,⟨⟨Z524,Z4091,Z524,Z524⟩,Z1286,(R (R Z2196 u47 47) u59 59),Z3536⟩,⟨Z714,Z1447,(R Z2381 u112 112),Z3774⟩,⟨Z940,(R u98 Z1736 98),(R u117 Z2789 117),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,Z952,Z1746,(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z315,Z4016,Z315,Z315⟩,(R u55 Z1139 55),(R Z1980 u47 47),Z3177⟩,⟨⟨Z541,(R Z4103 u103 103),Z541,Z541⟩,(R u18 Z1299 18),(R (R Z2219 u111 111) u123 123),Z3561⟩,⟨Z720,(R Z1472 u61 61),(R (R Z2456 u47 47) u64 64),Z3800⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3955,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z985 18),(R u34 Z1811 34),(R u128 Z2903 128)⟩,⟨⟨Z395,Z4034,Z395,Z395⟩,Z1190,Z2067,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z599,Z4121,Z599,Z599⟩,(R (R Z1363 u31 31) u59 59),Z2242,Z3617⟩,⟨Z783,Z1509,(R u98 (R u82 Z2587 82) 98),Z3858⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3975 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u117 Z1053 117),Z1867,Z2968⟩,⟨⟨(R u1 Z423 1),(R Z4053 u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1218,(R Z2112 u97 97),Z3385⟩,⟨⟨Z628,(R Z4139 u112 112),Z628,Z628⟩,Z1398,Z2307,Z3684⟩,⟨Z817,Z1542,Z2647,Z3896⟩⟩,⟨⟨⟨Z244,Z3995,Z244,Z244⟩,(R u18 Z1093 18),(R u98 Z1932 98),Z3015⟩,⟨⟨Z489,Z4071,Z489,Z489⟩,Z1265,(R u98 Z2154 98),Z3467⟩,⟨⟨(R Z667 u79 79),Z4162,(R Z667 u79 79),(R Z667 u79 79)⟩,Z1427,Z2343,Z3745⟩,⟨(R u82 Z902 82),(R u128 Z1650 128),(R (R u117 Z2749 117) u119 119),Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3942,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z962,Z1763,Z2859⟩,⟨⟨Z323,Z4020,Z323,Z323⟩,(R Z1150 u31 31),Z2019,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z548,(R Z4107 u103 103),Z548,Z548⟩,(R u82 Z1316 82),Z2224,Z3578⟩,⟨Z725,Z1490,Z2488,Z3821⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3960,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),(R u34 Z1815 34),Z2922⟩,⟨⟨Z401,Z4039,Z401,Z401⟩,Z1199,Z2086,(R u128 (R Z3316 u112 112) 128)⟩,⟨⟨Z606,Z4125,Z606,Z606⟩,Z1369,Z2257,Z3632⟩,⟨Z787,Z1515,(R u55 Z2601 55),Z3863⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3980 u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1063,(R u117 Z1888 117),Z2978⟩,⟨⟨(R u65 Z437 65),Z4057,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1227,(R u34 Z2119 34),Z3432⟩,⟨⟨Z633,Z4145,Z633,Z633⟩,Z1403,(R Z2324 u111 111),Z3704⟩,⟨(R u18 (R u1 Z833 1) 18),Z1550,Z2679,Z3901⟩⟩,⟨⟨⟨Z282,(R Z3999 u112 112),Z282,Z282⟩,(R u82 Z1107 82),(R u98 Z1942 98),Z3087⟩,⟨⟨(R Z510 u66 66),Z4076,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1273,(R u98 Z2161 98),Z3495⟩,⟨⟨Z694,Z4166,Z694,Z694⟩,Z1432,Z2362,Z3760⟩,⟨(R u82 Z909 82),(R u34 (R u1 Z1666 1) 34),Z2773,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3946,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,Z1782,(R u55 Z2865 55)⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4025 u112 112),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R (R Z1177 u95 95) u119 119),Z2029,(R u128 Z3217 128)⟩,⟨⟨(R Z560 u79 79),(R Z4112 u103 103),(R Z560 u79 79),(R Z560 u79 79)⟩,(R u82 Z1325 82),Z2230,Z3593⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1497 u95 95) u125 125),(R Z2538 u97 97),Z3833⟩⟩,⟨⟨⟨Z139,(R Z3965 u79 79),Z139,Z139⟩,(R u82 Z1010 82),(R u98 Z1829 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z405,Z4043,Z405,Z405⟩,Z1210,Z2093,Z3325⟩,⟨⟨Z613,Z4130,Z613,Z613⟩,(R Z1388 u95 95),Z2269,Z3639⟩,⟨Z792,Z1529,Z2623,Z3873⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3984,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1070,(R u34 Z1906 34),Z2992⟩,⟨⟨(R u65 Z446 65),Z4062,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1242,(R u34 Z2131 34),Z3451⟩,⟨⟨Z651,Z4149,Z651,Z651⟩,Z1411,(R (R Z2328 u111 111) u125 125),Z3719⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1627 u31 31),Z2697,(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4006,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1115 82),(R u98 Z1949 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z518,Z4081,Z518,Z518⟩,Z1282,(R (R Z2191 u47 47) u59 59),Z3521⟩,⟨Z703,Z1443,Z2374,Z3765⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1723 34),(R u117 Z2783 117),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3951,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z974 18),Z1799,Z2898⟩,⟨⟨Z380,Z4030,Z380,Z380⟩,(R (R Z1181 u95 95) u119 119),Z2056,Z3222⟩,⟨⟨Z590,Z4116,Z590,Z590⟩,(R u82 Z1332 82),Z2236,Z3613⟩,⟨Z779,Z1501,(R u34 (R u18 Z2561 18) 34),Z3841⟩⟩,⟨⟨⟨Z185,(R Z3970 u79 79),Z185,Z185⟩,Z1023,(R u98 Z1841 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z414 1),Z4048,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1214,Z2102,Z3337⟩,⟨⟨Z617,(R Z4134 u112 112),Z617,Z617⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2297 u47 47) u61 61),Z3651⟩,⟨Z796,Z1535,(R (R Z2641 u119 119) u123 123),Z3878⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3988,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1082 18),(R u34 Z1918 34),Z2998⟩,⟨⟨(R u65 Z452 65),(R Z4067 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1259,(R u98 Z2145 98),Z3462⟩,⟨⟨Z663,Z4154,Z663,Z663⟩,Z1423,Z2332,Z3735⟩,⟨(R u18 Z886 18),(R (R Z1631 u31 31) u64 64),(R u117 Z2736 117),Z3912⟩⟩,⟨⟨⟨Z308,Z4012,Z308,Z308⟩,Z1126,(R u55 Z1968 55),(R u128 Z3115 128)⟩,⟨⟨Z525,Z4095,Z525,Z525⟩,Z1287,Z2198,Z3546⟩,⟨Z716,Z1464,Z2446,Z3793⟩,⟨Z948,(R u98 Z1737 98),Z2805,(R Z3931 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
