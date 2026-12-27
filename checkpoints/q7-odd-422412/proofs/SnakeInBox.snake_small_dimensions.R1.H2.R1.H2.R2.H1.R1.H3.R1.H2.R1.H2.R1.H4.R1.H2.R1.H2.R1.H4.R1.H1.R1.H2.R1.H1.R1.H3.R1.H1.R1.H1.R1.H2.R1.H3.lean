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
private def s2568132 : Store4 := (node (node (node (node (node (lf 90119) (lf 35737416622121) (lf 68725987057749) (lf 12482723875)) (node (lf 10035389090457605750792) (lf 4094124059) (lf 139104127393965) (lf 14630469699)) (node (lf 3959644171) (lf 14430052551) (lf 3424537) (lf 3959644171)) (node (lf 12282306727) (lf 133605092925651) (lf 3375457) (lf 12282306727))) (node (node (lf 10134560903) (lf 92487031319405306755432466) (lf 53332555800657) (lf 16912769148)) (node (lf 10403111059) (lf 35738221977629) (lf 16443662549) (lf 15369683030)) (node (lf 88521223397525) (lf 13490512009) (lf 3162407) (lf 88521223397525)) (node (lf 12416589993) (lf 16443449557) (lf 3252619) (lf 12416589993))) (node (node (lf 110511187435657) (lf 12685090997) (lf 15571108038) (lf 12214362166)) (node (lf 5838675991) (lf 139100905906333) (lf 1024091) (lf 16241279077)) (node (lf 19193348118) (lf 1679437) (lf 3350935) (lf 19193348118)) (node (lf 129204361715851) (lf 1777753) (lf 128652524994576) (lf 129204361715851))) (node (node (lf 95118293082253) (lf 35737953558569) (lf 130307900334283) (lf 12483076154)) (node (lf 119307280507029) (lf 869298094524989600) (lf 139104597409980) (lf 119307280507029)) (node (lf 10773348927599370633250) (lf 1504246261309030414) (lf 3162443) (lf 10773348927599370633250)) (node (lf 15906349229) (lf 1794139) (lf 138548666662936) (lf 15906349229)))) (node (node (node (lf 1335431) (lf 4362477613) (lf 68725987057693) (lf 1335374)) (node (lf 7674566190327676371080) (lf 12685107379) (lf 202317388120112) (lf 16241279043)) (node (lf 120407060603027) (lf 117661167575174) (lf 3359007) (lf 120407060603027)) (node (lf 12282290311) (lf 120410953375891) (lf 3514795) (lf 12282290311))) (node (node (lf 13355835527) (lf 133603213631667) (lf 193520556769360) (lf 11677491246)) (node (lf 14161240211) (lf 95509714816837451367415836) (lf 16980549845) (lf 14630518874)) (node (lf 103914386186389) (lf 15638143177) (lf 3359023) (lf 103914386186389)) (node (lf 15637749897) (lf 1540279456911474758) (lf 3244411) (lf 15637749897))) (node (node (lf 1812062219) (lf 1499191) (lf 15168225446) (lf 12214599734)) (node (lf 5838921751) (lf 1581231) (lf 942139) (lf 133056611369066)) (node (lf 88521223381137) (lf 7315628109) (lf 3473729) (lf 88521223381137)) (node (lf 1417261) (lf 53332287348761) (lf 95667712540696) (lf 1417261))) (node (node (lf 1171471) (lf 101717107875993) (lf 129758144512202) (lf 138550948364346)) (node (lf 119307817394313) (lf 696393) (lf 3187075) (lf 119307817394313)) (node (lf 1876137) (lf 5436465225) (lf 3440975) (lf 1876137)) (node (lf 26941189316623) (lf 6107521051) (lf 105563585773596) (lf 26941189316623)))) (node (node (node (lf 89070240874630) (lf 106114751766673) (lf 139103053766861) (lf 14631067738)) (node (lf 7674638256168252833928) (lf 12550758555) (lf 7718199347) (lf 786510)) (node (lf 120409073868947) (lf 7047028807) (lf 3490079) (lf 120409073868947)) (node (lf 2751782921) (lf 1089988771796639890) (lf 3342697) (lf 2751782921))) (node (node (lf 7305658333200028598407) (lf 8929043885775664726162) (lf 860261) (lf 11677728814)) (node (lf 99516339658901) (lf 139100906021045) (lf 16443580633) (lf 133055537627226)) (node (lf 103914654638229) (lf 58829979639883) (lf 3277107) (lf 103914654638229)) (node (lf 58827026554891) (lf 1540278906820018198) (lf 3383707) (lf 58827026554891))) (node (node (lf 10403029131) (lf 1396146674501730326) (lf 1908905) (lf 133053121708086)) (node (lf 118209782145171) (lf 105565600006318) (lf 13946297028757492023354) (lf 118209782145171)) (node (lf 105563922038928) (lf 14832771277) (lf 3178821) (lf 105563922038928)) (node (lf 7315365933) (lf 14564384981) (lf 10201096216) (lf 7315365933))) (node (node (lf 3154239499) (lf 12416622745) (lf 129207784521898) (lf 119859653066816)) (node (lf 7969822190145161576584) (lf 1745097) (lf 3326211) (lf 7969822190145161576584)) (node (lf 1026919682631073954) (lf 6510223433) (lf 3342675) (lf 1026919682631073954)) (node (lf 1360112928808026126) (lf 120410684874907) (lf 10469769244) (lf 1360112928808026126)))) (node (node (node (lf 1543626759) (lf 32439284441139) (lf 139103053652125) (lf 15704809578)) (node (lf 5570224147) (lf 35738222026805) (lf 134156727763122) (lf 16912449614)) (node (lf 33537051025429) (lf 5973286921) (lf 3227941) (lf 33537051025429)) (node (lf 7046897705) (lf 14564368595) (lf 3457393) (lf 7046897705))) (node (node (lf 92919001325703) (lf 12416622771) (lf 1941733) (lf 133052584837166)) (node (lf 954862087519248530) (lf 139101174472885) (lf 16376332472) (lf 16241279072)) (node (lf 8117414157133615939732) (lf 129206375243915) (lf 3522871) (lf 8117414157133615939732)) (node (lf 129204361732267) (lf 972895731106496662) (lf 105562780467216) (lf 129204361732267))) (node (node (lf 13624500363) (lf 12416639143) (lf 7315742795) (lf 12482887738)) (node (lf 1253401) (lf 175926223011888) (lf 139104664527069) (lf 1253401)) (node (lf 1368227) (lf 14832738445) (lf 3293509) (lf 1368227)) (node (lf 12685025453) (lf 14564384921) (lf 10201333784) (lf 12685025453))) (node (node (lf 5301985295) (lf 7084382990303170461848) (lf 110016824868412175078228012) (lf 133053792796736)) (node (lf 1946378251) (lf 125358554317000) (lf 3514795) (lf 1946378251)) (node (lf 10846928731713944436742) (lf 50033618231379) (lf 3539287) (lf 10846928731713944436742)) (node (lf 11745419407) (lf 120410617757850) (lf 11677319203) (lf 11745419407))))) (node (node (node (node (lf 9518817198302440800262) (lf 35737416622097) (lf 53332555767837) (lf 12483584058)) (node (lf 79724190736521) (lf 3959840795) (lf 1067481769849749676) (lf 786499)) (node (lf 6107389979) (lf 118210990497927) (lf 3522841) (lf 6107389979)) (node (lf 11342766215) (lf 133605361361107) (lf 3408225) (lf 11342766215))) (node (node (lf 13355786375) (lf 133602945179827) (lf 1585320401323098192) (lf 100067235512366)) (node (lf 12013723795) (lf 68723839311925) (lf 16443662517) (lf 128657222615126)) (node (lf 88521223397517) (lf 14564335817) (lf 3211559) (lf 88521223397517)) (node (lf 15637815465) (lf 16443482325) (lf 3449251) (lf 15637815465))) (node (node (lf 110512261177481) (lf 16443187381) (lf 15571108006) (lf 12214452278)) (node (lf 47832447000599) (lf 7084401006900703232156) (lf 1024059) (lf 16242221170)) (node (lf 19193348110) (lf 6241755211) (lf 3375425) (lf 19193348110)) (node (lf 129205167022219) (lf 53332287348821) (lf 133050571571216) (lf 129205167022219))) (node (node (lf 112710479126669) (lf 35737953558553) (lf 130307900334251) (lf 15369453626)) (node (lf 119307817394327) (lf 581699) (lf 139104597278908) (lf 119307817394327)) (node (lf 1384611) (lf 1504245711217672206) (lf 3244363) (lf 1384611)) (node (lf 15906218125) (lf 6241869907) (lf 95667980976156) (lf 15906218125)))) (node (node (node (lf 1204363) (lf 4362477609) (lf 105181121517887267174711324) (lf 14362001443)) (node (lf 7674638247921714299016) (lf 12685107355) (lf 202317387923504) (lf 16912449603)) (node (lf 102814874558603) (lf 1646665) (lf 3408159) (lf 102814874558603)) (node (lf 6715398561535624495238) (lf 133605092909203) (lf 3539297) (lf 6715398561535624495238))) (node (node (lf 11208417415) (lf 133602945163411) (lf 16309379299) (lf 11677581358)) (node (lf 14161436819) (lf 106115557187741) (lf 16980549813) (lf 14630559834)) (node (lf 121506572230805) (lf 14564270217) (lf 3440943) (lf 121506572230805)) (node (lf 8560118009301034123400) (lf 12617969311018801217558) (lf 3342715) (lf 8560118009301034123400))) (node (node (lf 5033287691) (lf 31339772698647) (lf 1908841) (lf 12214640694)) (node (lf 118207768879251) (lf 1532087) (lf 876635) (lf 138554169589866)) (node (lf 106113677893777) (lf 14027432139) (lf 3506497) (lf 106113677893777)) (node (lf 4094009387) (lf 53332287332377) (lf 100065759117336) (lf 4094009387))) (node (node (lf 3154255887) (lf 12416639145) (lf 129758144512170) (lf 12885450816)) (node (lf 6789122479188201341064) (lf 696397) (lf 3227907) (lf 6789122479188201341064)) (node (lf 1482925) (lf 6510223439) (lf 3457359) (lf 1482925)) (node (lf 1360113478899417126) (lf 121510733439179) (lf 10469621788) (lf 1360113478899417126)))) (node (node (node (lf 1105927) (lf 106114751733905) (lf 121510733389981) (lf 1335392)) (node (lf 1204243) (lf 102816351084699) (lf 134706483585203) (lf 1876046)) (node (lf 120409073868939) (lf 5973352521) (lf 3522847) (lf 120409073868939)) (node (lf 3825606697) (lf 1089990970819895442) (lf 3244397) (lf 3825606697))) (node (node (lf 9740205152083657170950) (lf 8929061900174174208146) (lf 893029) (lf 11677769774)) (node (lf 117108525703317) (lf 103916399599773) (lf 16443449529) (lf 138553095848026)) (node (lf 103914654638221) (lf 99740291233316286277107722) (lf 3359031) (lf 103914654638221)) (node (lf 90068884478223274941366282) (lf 119311441748167) (lf 95667175669776) (lf 90068884478223274941366282))) (node (node (lf 13624254603) (lf 1396146124410372118) (lf 15638012073) (lf 138550679928886)) (node (lf 118209782145159) (lf 1581121) (lf 2072701) (lf 118209782145159)) (node (lf 319523) (lf 15906513101) (lf 3195205) (lf 319523)) (node (lf 12684992683) (lf 119311441764505) (lf 10201186328) (lf 12684992683))) (node (node (lf 5301723147) (lf 12953526441) (lf 1941613) (lf 12885688384)) (node (lf 7969822190145161560200) (lf 1876169) (lf 3350935) (lf 7969822190145161560200)) (node (lf 1368103) (lf 6510223377) (lf 3359063) (lf 1368103)) (node (lf 11879702699) (lf 120960977617098) (lf 128653330300956) (lf 11879702699)))) (node (node (node (lf 2617434119) (lf 63225610018867) (lf 1135028616763703500) (lf 16241279011)) (node (lf 3422773267) (lf 35738222026797) (lf 133605831098546) (lf 119861129461846)) (node (lf 51131384569883) (lf 14027399367) (lf 3260709) (lf 51131384569883)) (node (lf 12416524455) (lf 14832804051) (lf 3482023) (lf 12416524455))) (node (node (lf 110511187370119) (lf 12685058227) (lf 2007269) (lf 138550143057966)) (node (lf 1237015) (lf 139101174472877) (lf 15571026104) (lf 16912449632)) (node (lf 8117414157133615939724) (lf 129207314768011) (lf 3359035) (lf 8117414157133615939724)) (node (lf 102815948431499) (lf 118761685926038) (lf 9664315408) (lf 102815948431499))) (node (node (lf 7453250302387237781643) (lf 828762948696850582) (lf 7315742763) (lf 117660227125306)) (node (lf 10330573028832560988180) (lf 175926222979120) (lf 139104664527037) (lf 10330573028832560988180)) (node (lf 1400995) (lf 15906480269) (lf 3342661) (lf 1400995)) (node (lf 11879686285) (lf 14564368537) (lf 15369175064) (lf 11879686285))) (node (node (lf 96216999387275) (lf 1531963) (lf 139104127639757) (lf 138551351017536)) (node (lf 3959660571) (lf 1630279) (lf 3547567) (lf 3959660571)) (node (lf 100617059377319) (lf 47834460741651) (lf 3211609) (lf 100617059377319)) (node (lf 792729753094504590) (lf 1810525) (lf 11678277678) (lf 792729753094504590))))) (node (node (node (node (lf 1138823) (lf 4362477615) (lf 68725987057741) (lf 12886237248)) (node (lf 114908697059469) (lf 3959775259) (lf 1135037413527748780) (lf 1876035)) (node (lf 85232590957988797898440714) (lf 13490512007) (lf 3244315) (lf 85232590957988797898440714)) (node (lf 12282355879) (lf 120410819158163) (lf 3473761) (lf 12282355879))) (node (node (lf 10134610055) (lf 102816485367955) (lf 193520556802136) (lf 102266258800686)) (node (lf 14161207443) (lf 35738221912093) (lf 139104664576213) (lf 133055269191766)) (node (lf 103914654638235) (lf 15638077641) (lf 3162411) (lf 103914654638235)) (node (lf 12416524425) (lf 9003002018649834406036) (lf 3187075) (lf 12416524425))) (node (node (lf 110512261243017) (lf 16443220149) (lf 127558517047462) (lf 117659958689846)) (node (lf 3691175955) (lf 1581243) (lf 942187) (lf 16912449637)) (node (lf 19193315342) (lf 7315529805) (lf 3408193) (lf 19193315342)) (node (lf 6862972516324592599178) (lf 48934106603545) (lf 138548129792016) (lf 6862972516324592599178))) (node (node (lf 918828891648401546) (lf 12416639157) (lf 130307900137643) (lf 128655343566906)) (node (lf 101715094462601) (lf 614467) (lf 139104060407996) (lf 101715094462601)) (node (lf 1417379) (lf 1712209) (lf 3342667) (lf 1417379)) (node (lf 8707709976289488486540) (lf 6241869851) (lf 100066027552796) (lf 8707709976289488486540)))) (node (node (node (lf 1335435) (lf 4362477585) (lf 139103053766869) (lf 14362632278)) (node (lf 7674638256168252850316) (lf 103916399648939) (lf 202317119488048) (lf 14362001486)) (node (lf 120407060603019) (lf 5436416071) (lf 3440927) (lf 120407060603019)) (node (lf 1384489) (lf 133605361344659) (lf 3211625) (lf 1384489))) (node (node (lf 13355901063) (lf 133603213598867) (lf 1089999767986790562) (lf 117659421818926)) (node (lf 7748434236364146507923) (lf 139101174472891) (lf 139104664330421) (lf 15369715802)) (node (lf 103914386186381) (lf 8560262142083443769480) (lf 3457327) (lf 103914386186381)) (node (lf 1400875) (lf 1540279456911474710) (lf 3391869) (lf 1400875))) (node (node (lf 2885902347) (lf 1396146674501828646) (lf 1621353596925313064) (lf 15369420854)) (node (lf 100615582834823) (lf 1532079) (lf 876603) (lf 138554706460786)) (node (lf 106113677861009) (lf 14832738507) (lf 3522881) (lf 106113677861009)) (node (lf 7315234859) (lf 53332287234073) (lf 102264782405656) (lf 7315234859))) (node (node (lf 5301739535) (lf 12416639129) (lf 129758144315562) (lf 12885540928)) (node (lf 7969714099905612644488) (lf 11953940565911115726914) (lf 3285391) (lf 7969714099905612644488)) (node (lf 1876141) (lf 53331750412305) (lf 3539279) (lf 1876141)) (node (lf 1360113478899417102) (lf 121510733439131) (lf 117658213859356) (lf 1360113478899417102)))) (node (node (node (lf 1006706695) (lf 864788446912544936) (lf 139103053766813) (lf 1876003)) (node (lf 1812111379) (lf 846779546229620890) (lf 134156727894226) (lf 15704342606)) (node (lf 837755303000948874) (lf 7047094345) (lf 3178789) (lf 837755303000948874)) (node (lf 3288670217) (lf 6241853525) (lf 3285391) (lf 3288670217))) (node (node (lf 84122371432583) (lf 4094107701) (lf 1876195) (lf 15369355310)) (node (lf 117110136348821) (lf 139100906021037) (lf 16376463576) (lf 1876064)) (node (lf 6936696433977169445004) (lf 129207314784459) (lf 3424567) (lf 6936696433977169445004)) (node (lf 90068884532266470469812234) (lf 118211661586583) (lf 100065222246416) (lf 90068884532266470469812234))) (node (node (lf 11476885643) (lf 12416639155) (lf 15638012073) (lf 105565599039546)) (node (lf 819738705199775878) (lf 1441187618913452080) (lf 8389501021) (lf 819738705199775878)) (node (lf 352291) (lf 14027432077) (lf 3227973) (lf 352291)) (node (lf 11611234445) (lf 14564384969) (lf 117657945423896) (lf 11611234445))) (node (node (lf 3154239495) (lf 12953526425) (lf 8389501035) (lf 15369502784)) (node (lf 1269787) (lf 1745101) (lf 3449251) (lf 1269787)) (node (lf 30239724216359) (lf 14027423944) (lf 3424599) (lf 30239724216359)) (node (lf 11745452199) (lf 120960977617050) (lf 133051376877596) (lf 11745452199)))) (node (node (node (lf 4764917767) (lf 32439284424723) (lf 995415378645057692) (lf 16241680498)) (node (lf 5570453523) (lf 35738222026781) (lf 2007157) (lf 14362083414)) (node (lf 10478164998020038606868) (lf 14564270279) (lf 3309861) (lf 10478164998020038606868)) (node (lf 11342766217) (lf 16443416787) (lf 3506545) (lf 11342766217))) (node (node (lf 110512261111943) (lf 12148170901) (lf 15638225095) (lf 102266795671606)) (node (lf 1677910035) (lf 139101174472861) (lf 1024115) (lf 15704342629)) (node (lf 8117414155484147122316) (lf 119860459298954) (lf 3244349) (lf 8117414155484147122316)) (node (lf 129205167038635) (lf 118761685827734) (lf 117657408552976) (lf 129205167038635))) (node (node (lf 1155085) (lf 1515577) (lf 59930564976683) (lf 119859250413626)) (node (lf 10330573028832560988168) (lf 12953559225) (lf 139104127525053) (lf 10330573028832560988168)) (node (lf 1466531) (lf 1504246261309063238) (lf 3211591) (lf 1466531)) (node (lf 15906250925) (lf 14564270233) (lf 128653061865496) (lf 15906250925))) (node (node (lf 96216999387271) (lf 4094124083) (lf 139104127639725) (lf 639043)) (node (lf 6107144219) (lf 47834057990151) (lf 3178761) (lf 6107144219)) (node (lf 96218610196615) (lf 102158438020455122562727954) (lf 3244381) (lf 96218610196615)) (node (lf 1450033) (lf 68725987057755) (lf 12214255651) (lf 1450033))))) (node (node (node (node (lf 1204359) (lf 3288719377) (lf 53332555702301) (lf 639011)) (node (lf 6493974569610265067656) (lf 11584825526706189451290) (lf 202317388120144) (lf 15704342595)) (node (lf 102814874558611) (lf 14430036103) (lf 3391773) (lf 102814874558611)) (node (lf 11745419399) (lf 133605361377491) (lf 3490145) (lf 11745419399))) (node (node (lf 11208351879) (lf 133603213615283) (lf 193520556802128) (lf 105564793733166)) (node (lf 12013756563) (lf 68723839311901) (lf 139104664576181) (lf 138552827412566)) (node (lf 86322065875085) (lf 14027399305) (lf 3309867) (lf 86322065875085)) (node (lf 15637881001) (lf 1761367) (lf 3219847) (lf 15637881001))) (node (node (lf 1138699) (lf 9002857885867424759956) (lf 15570878630) (lf 119858981978166)) (node (lf 3691175943) (lf 1581239) (lf 942171) (lf 16913309820)) (node (lf 157231907782670) (lf 5436448781) (lf 3440961) (lf 157231907782670)) (node (lf 8633859947400709554314) (lf 53332287348809) (lf 10939990040) (lf 8633859947400709554314))) (node (node (lf 918828892453707914) (lf 12953526455) (lf 129207851638955) (lf 133053390143546)) (node (lf 101715631349897) (lf 680003) (lf 3162371) (lf 101715631349897)) (node (lf 1417385) (lf 5436465229) (lf 3359055) (lf 1417385)) (node (lf 1433647) (lf 6107586587) (lf 102265050841116) (lf 1433647)))) (node (node (node (lf 1335443) (lf 97318524493969) (lf 121510733455517) (lf 14630469667)) (node (lf 7674638256168252850312) (lf 12550824107) (lf 1990771) (lf 14630469710)) (node (lf 120409073885339) (lf 5973286983) (lf 3473695) (lf 120409073885339)) (node (lf 3825541159) (lf 981902380739747986) (lf 3309929) (lf 3825541159))) (node (node (lf 13356032135) (lf 6863008549520194945170) (lf 1876069) (lf 119858445107246)) (node (lf 86321931657363) (lf 103916399665309) (lf 9298262528114529304756) (lf 128657491050586)) (node (lf 121506572230797) (lf 1663051) (lf 3522863) (lf 121506572230797)) (node (lf 58827026571307) (lf 1540279456911376406) (lf 3416479) (lf 58827026571307))) (node (node (lf 5033517067) (lf 1396146674501828630) (lf 1908937) (lf 128655075131446)) (node (lf 118207768879239) (lf 1499311) (lf 745531) (lf 118207768879239)) (node (lf 105563922071704) (lf 15906480331) (lf 3547567) (lf 105563922071704)) (node (lf 4094042157) (lf 12691760790363645214744) (lf 105563317338136) (lf 4094042157))) (node (node (lf 43433863553039) (lf 12953526453) (lf 1062978719843958954) (lf 117660629778496)) (node (lf 7969822186296669536392) (lf 1679561) (lf 3293443) (lf 7969822186296669536392)) (node (lf 1876149) (lf 5436465169) (lf 3277139) (lf 1876149)) (node (lf 1360113478899384334) (lf 121510733373595) (lf 119857237147676) (lf 1360113478899384334)))) (node (node (node (lf 2617319431) (lf 1466419) (lf 139103053717661) (lf 15704342563)) (node (lf 1812127763) (lf 1548349) (lf 134156727894194) (lf 16241279054)) (node (lf 1286173) (lf 7047159881) (lf 3195173) (lf 1286173)) (node (lf 7046832169) (lf 5973385237) (lf 3375473) (lf 7046832169))) (node (node (lf 92918464454791) (lf 4094074901) (lf 1908965) (lf 128654538260526)) (node (lf 954862087250813074) (lf 139100906021021) (lf 16376463544) (lf 15704342624)) (node (lf 8117288054694580748428) (lf 120410282221707) (lf 3506487) (lf 8117288054694580748428)) (node (lf 102816082665643) (lf 118761685926086) (lf 102264245534736) (lf 102816082665643))) (node (node (lf 13624369291) (lf 101717107957911) (lf 1925227) (lf 12482797626)) (node (lf 963870385950048390) (lf 175926223011896) (lf 14020088509751603462204) (lf 963870385950048390)) (node (lf 417827) (lf 15906611405) (lf 3260741) (lf 417827)) (node (lf 15906218155) (lf 119311441666201) (lf 119856968712216) (lf 15906218155))) (node (node (lf 5301723143) (lf 12416524441) (lf 8389501005) (lf 128655746220096)) (node (lf 1946378259) (lf 1876181) (lf 3482023) (lf 1946378259)) (node (lf 10846892702916925472774) (lf 1728595) (lf 3473751) (lf 10846892702916925472774)) (node (lf 11745452175) (lf 120960977551514) (lf 138548935098396) (lf 11745452175)))) (node (node (node (lf 9597689991) (lf 63225610002451) (lf 1135028616360984732) (lf 16912449571)) (node (lf 14161191059) (lf 68723839311931) (lf 16980549875) (lf 14362124374)) (node (lf 10478164998020038606860) (lf 15638012103) (lf 3326245) (lf 10478164998020038606860)) (node (lf 15637749927) (lf 14832836821) (lf 3539313) (lf 15637749927))) (node (node (lf 92919001391241) (lf 16443154611) (lf 15638225063) (lf 105565330604086)) (node (lf 3691192343) (lf 139100905971869) (lf 1024107) (lf 15705350250)) (node (lf 8117414157133615890572) (lf 128656552321162) (lf 3277117) (lf 8117414157133615890572)) (node (lf 129205167055019) (lf 118211594469526) (lf 9664462864) (lf 129205167055019))) (node (node (lf 86321394720907) (lf 35737953558581) (lf 7181262891) (lf 12483035194)) (node (lf 101715094462613) (lf 12953559201) (lf 139104597410012) (lf 101715094462613)) (node (lf 1859747) (lf 1504246261309063182) (lf 3342663) (lf 1859747)) (node (lf 12684992653) (lf 977398781112287384) (lf 133051108442136) (lf 12684992653))) (node (node (lf 95667109314694) (lf 4094124075) (lf 130307900154029) (lf 14362001475)) (node (lf 3959644179) (lf 12027664485213765386246) (lf 3457297) (lf 3959644179)) (node (lf 11745435815) (lf 120410953392339) (lf 3318163) (lf 11745435815)) (node (lf 35737416622125) (lf 53332555816989) (lf 12215148598) (lf 35737416622125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189a219c43308f1 0x16e223cc207041a 0x11e623c85b3040a 0xbe22d9c36b06b9) (w 0x1ac0f646cf8646 0x14262d885088da3 0x1b560a086d38a86 0x150a295c5a30a55)) (q (w 0x13ec2a646d78b62 0xb6c27c854a8a9b 0x10ac22046d98a22 0x1b761eb82f88db7) (w 0x160236fc5b10a51 0x1b8e0a286e18a12 0x14a229dc5b10a75 0xd2c36745298dae))) (q (q (w 0x1b5e2d885968697 0xb6a289c4fb0a25 0x166c28746e5840a 0xdcc21446e78a5a) (w 0x1bae06783bc8dd3 0x1bb626584cd0cb9 0x1bbe0ae822d0021 0x1bc618d83230779)) (q (w 0x512379c6e70285 0x8e411746f5817e 0x74c0eb84e08def 0x1bee0c284428df3) (w 0x126237ec3d90975 0x1b4c0a246ff893e 0xaac334470185b2 0xadc32a42ab8cf6)))) (q (q (q (w 0x42155c2ab057a 0x9a407547038c1a 0x1c162c4858684d3 0x1c2621387078a96) (w 0x14d22b5c59b0ad5 0x1b8421344f589ea 0x42408680108e17 0x197426086688e1b)) (q (w 0x180c386865c8e1f 0x184630880108e1b 0x1c3408781070216 0x1c4631080108e1b) (w 0x42302c6050021 0x180c00846138c26 0xf4e1e986dc8c07 0x14b236ec387076d))) (q (q (w 0x15240f7852d89ee 0x14ce2d885328e27 0x13e429b47158a86 0x137a27cc51104a2) (w 0x15d2288c4390876 0x15d628685378b46 0x16c42b94717875e 0x1c6627a850c8ae7)) (q (w 0x14ba2ffc5ff0021 0x104417c44fb89f6 0x1c6e2b985808a5f 0x12e22d6c5af0b59) (w 0x13b4298471d87b2 0x5c2276c51b0442 0xbb2306c6a10c1a 0x10ec27045518aa2))))) (q (q (q (q (w 0x18840b8471f8872 0x13cc28f46218d8e 0x127c25c44f382c2 0x10d421d84968a3f) (w 0x1c8e38382d88e43 0x125a392c3890775 0x10ac2354727893e 0x1cae38982d88e53)) (q (w 0x16042d8c5b10acd 0x1cbe24f84b48e5b 0xd84398c56b0a1d 0x14ae29585348e67) (w 0x1bb433284cf0d5d 0x6160c284468a6b 0x1bb614f829d0bed 0xa762fa829d0ccd))) (q (q (w 0x1cd62f182a70c75 0x4236cc6d90289 0x182400847378bf6 0x10d421d84948c13) (w 0x7bc37381448e73 0x10dc21d84b68e77 0x1cfe27b85988e7b 0x1d060e981e108d9)) (q (w 0x7c21dcc3d30771 0x1694273452b8a56 0x1d0e0b080030a2a 0xb620d7c1af0362) (w 0xa0d8c1ed0a52 0x11c2273c4e909ce 0x159a274c05500ae 0x13dc2a445678dae)))) (q (q (q (w 0x103429744f78b32 0xfe22ccc3f30a5f 0x93a36bc1110712 0x1d1616b87158e2a) (w 0x137a3a3c11107e9 0xe42122c4e5048a 0x11cc2724749873a 0x16942b0474b852e)) (q (w 0x1d3615684e28ac3 0xfe23a7c4a909c5 0xe7c17c4751870e 0x12ec12184ae8ea7) (w 0x112c25d44af896a 0x1d5e0d184ba8eab 0x93a2e3c5c70021 0x8743a1475989ea))) (q (q (w 0x58c00842198432 0x87619282f882c7 0x10e0b4804305f1 0x16723adc7230849) (w 0xe1c1dd45898b12 0x104419a83f68ebb 0x1bae1e986ea8ebf 0xfd43b0c3a30929)) (q (w 0xf2421247638706 0x11541ea84b48ecb 0x12d40d384b88ecf 0xefc18e83ba8ed3) (w 0x13b627681608ed7 0x15d60a085750759 0x1db61fc834d07e9 0x111a3b7c0c10281)))))) (q (q (q (q (q (w 0x137a3b8c3250636 0x15c19f477383c2 0x5123bac3f507e6 0x5c238cc24f0e32) (w 0x1da426f824103c2 0xa9c16b47778972 0xebc38d84288ef3 0x1df637084288ef7)) (q (w 0x1b41b6877f8286 0x1e0e07d81408f03 0x1dbc06083c90e2d 0xbe41bf833c8e2f) (w 0x1e1e23d84688f0b 0x125a2c3c5890b0d 0x1cb41ae45898452 0x1df40a047898852))) (q (q (w 0x1e361b584868f17 0xbb23c7c4a10929 0x10ac3c7455b8ab6 0x1e4e061877a8f23) (w 0x7123cac1c30ddd 0x1de23cbc22f0016 0x14e23bcc58b0a9a 0xb41dd45398a9e)) (q (w 0x161c2114799876e 0xa4c0e2479b890e 0x1e761b5848a8527 0x1e5a149c0550525) (w 0x110c01781810f2a 0x8fc0b884510882 0x10ac24a849b08e2 0x1e4417c834f08fe)))) (q (q (q (w 0x5023cac6350bf6 0x66c25d47978192 0x5c23cfc4510886 0xe7425182f908fe) (w 0x1e8e12a84968f43 0x60622881810885 0x1e962518223092d 0xe641cd877709c5)) (q (w 0x1dde23d849f05f2 0x11fc238829307ed 0xe0c17c834f06ae 0x155417642938856) (w 0x1e9e260863a8aab 0x17ec31a87950eee 0x110c0c180108eef 0x11c41fb845100aa))) (q (q (w 0x125c1a783570f42 0xe0c1c6829305f2 0x18d42fd87770c5e 0x93a0c1c42b0f2a) (w 0x17ee31182938192 0x1dde221802f0611 0x127c26f47958882 0xebc38d84228f43)) (q (w 0x15662ac82ec8e37 0xfe23d4c72d084d 0xaec31347ab8226 0x1de63bc84248f5b) (w 0x11ac23480590679 0x125424f87a68f5f 0x1e4417c83350c5e 0x60c21584690c6a))))) (q (q (q (q (w 0x1ec603681428f23 0x50a3d9c26305b5 0x8ca399c06d0e66 0x5640c5423382ba) (w 0x10b60af842c8317 0x712118c15d0461 0x56c0e341c582b6 0x8be0ae822e838f)) (q (w 0x1212241c4390905 0x57437b44858872 0x6ce0aa81b28def 0xcca17fc2e305fd) (w 0x5540da433385ca 0x1136218844c836b 0xdf2110c1570441 0x54c0bc42e785ce))) (q (q (w 0x5de0a9817682f3 0x1e4a0d7c155035d 0x13bc001437d8792 0x13c6278800289df) (w 0x582001c4eb0005 0x145c0b044eb8a2a 0x145e28c81608a2b 0x58228cc51b02c1)) (q (w 0x154c17641618a3a 0xbb62ab82ec8a37 0x134228ec5a909a1 0x16bc28344d18b56) (w 0x14062d185008a0f 0x140a27fc59b09fd 0x169429045038a9e 0x14962d285248a43)))) (q (q (q (w 0x146a28ac5a70a29 0x1684001451b8b4e 0x145e2d085168007 0x14622a7c5a10aa9) (w 0x165417645198b2a 0x13be2bf84ee85db 0x13c22a9c57f0ab1 0x56400844f18a82)) (q (w 0x57e0af801082b3 0x420adc15b0021 0x594008415d82ba 0x150630e801082cb) (w 0x5c2008c6190021 0x340b840098012 0x3e0078170801b 0xe3a0b8c4350859))) (q (q (w 0x10b6055815d060e 0x57212bc2570ded 0x1d822aac00d0012 0x1cc40a145578736) (w 0x138c0f084828ab3 0x1656055838e8aff 0x3400780090e6d 0x85c1bb84988b37)) (q (w 0x15662ac835e8b43 0x13922d1c06d06de 0xddc1fa45a5855a 0x15d22d3c3ad01ea) (w 0xc1c1df45a98182 0x9bc139859a8b57 0xadc271426f8c6a 0x18660eb84848b5f))))))) (q (q (q (q (q (q (w 0x11cc243461d88e2 0x154c2c7476189be 0x1e6405087368b1f 0x15c39b47938776) (w 0x1e641f983f50142 0x9042cd47b58776 0x12e426f84e308fa 0x1ede31a84a90ed2)) (q (w 0x12a42bfc57f09bd 0x1eee07a83f48f73 0xfca3dec4a909bd 0x1f061bb87bf865e) (w 0x1f0e16d84f70919 0xbe22cdc6350b35 0x110220bc4170832 0x10ac23447c58602))) (q (q (w 0x12941c084948f8f 0x129e2538496894b 0xd74025801909e1 0x26417347c986c2) (w 0x15c23e5c3a9075e 0xebc04c82e70f92 0xd3c19f40998752 0x1e4418582ec85cf)) (q (w 0xea43e583770ade 0xbb631c86290c66 0x18d417c83830f21 0x153c2be840a875f) (w 0xd7402583328817 0xe1c3da457186c2 0x1ed627985908afb 0x107a3e4c335075d)))) (q (q (q (w 0x10923e6c751021a 0xbc43e647cf8e0e 0xe1c3c8833b05de 0x1f460e981c48f9b) (w 0xc042d9852f0f7d 0x1d423dfc3b705f6 0xcec1fb47d3821a 0xbbc24247d58226)) (q (w 0x1f1c238818303ae 0xc7c22147d78856 0xa2c27247d98892 0x75c02c81c68fb7) (w 0x1f7e20484248fbb 0x10ac3e3834d0f5d 0x1f8e18383bc8fc3 0x1cda385c70b0281))) (q (q (w 0xe423f2c0cf0196 0xfda3f3c3f70152 0xcfc1fb47e9865e 0x104c20782f88fd7) (w 0x11c41ab8618881f 0x15842a8461988d2 0xc0c1de47ed8ae2 0x163e2c7844c8fdf)) (q (w 0x110c220802f0315 0x1fc61b58426805f 0x1e7c25d8259005d 0xf4417c47f38886) (w 0x1540e243d187aa 0x11fe234847108fe 0x1f8a3e2c44f0f89 0xe241db47f581a6))))) (q (q (q (q (w 0xcec17c87370602 0x1e523fbc635066a 0xbe23cac441063a 0x10a23fcc3dd07b6) (w 0x1eec3cb47fb8e0a 0xe8c25747bb86ee 0xe7c1a886ce895f 0x1f9e3f383f28ffb)) (q (w 0xc1c227802b088d 0xcd43fb82f90fc6 0x9042cd47f78c6a 0x200613a84ba8fff) (w 0x122c18b81970b1d 0x4241fa4197890e 0x112c25887608b1f 0x1e1e19a87868ec3))) (q (q (w 0x200e23e82b509c9 0x201625582b109c5 0x1f541fb81110e6d 0xdf431687f7060e) (w 0x1724311844705f6 0x12ec13b826b0336 0x200c402859b08a2 0x5da1bec7b706d6)) (q (w 0x94428a80770a46 0x82c10482a1028a 0x188c16d82d70192 0x18cc16282cb0c4e) (w 0x14e4289825d0bf2 0xdac213858b0a9a 0x178e20a85e307f6 0x70c01587e501a9)))) (q (q (q (w 0xef422383890596 0x1fdc18087bf08da 0x16042d885e30c5a 0x12ec25a84d9084e) (w 0x1034297836b089e 0x18bc31a837d07f6 0x18dc26486250c62 0x18e425e863b098a)) (q (w 0x1e2c2b985a686fb 0x188c21480c90b02 0x18b41e0836b0596 0x178e060877a8b4f) (w 0x1cde3af847b0fb5 0x169e31a85a707a2 0x5cc12982cb0c45 0x15cc1d68491088e))) (q (q (w 0x162c2c080c10a72 0xf5421185c90c5a 0xdac18e83dd0652 0xf042d383fb0a5e) (w 0x18ec312863706fa 0x18c425e84c9098a 0xdf631786390c6a 0x18e22d3c4f10ac9)) (q (w 0x12e21bec37d098e 0xb04272477b84ca 0x9ac25d47b788fa 0x188a3f2c4510f7f) (w 0x9ac13b85c90186 0x1fee3fd859c8fef 0x1e42403c3350f8d 0x10ac18e87950766)))))) (q (q (q (q (q (w 0xc7c1db47918db6 0x1dee251877a9013 0x1f5a405c7a90b65 0x126a3e4c44f0f92) (w 0x1f843d0480d871a 0x1e82407c44f0306 0x18d40c188118a5e 0xc7419486da9027)) (q (w 0x205e22784b4902b 0x20662438587084d 0xfca40dc0bf0281 0x1e8240ec357069e) (w 0x11cc3cd481f8822 0xca429787a106d6 0x20861e086350896 0x208e1c3881d07a1))) (q (q (w 0xf041b587fb0ec1 0xe1c404852e8ec3 0xdf23fdc6350afa 0x12fc31b48098f22) (w 0x60c40383ae904b 0x130419488250c5e 0x89c24c418386fa 0x60c40448078946)) (q (w 0x1e420c1c63b104a 0xf841be8183101e 0x204c19487909013 0xdf40c188090c5e) (w 0x1e4426586368f23 0xf44411881e9013 0x85c11485fa9027 0x12042cd45fb84ba)))) (q (q (q (w 0x14bc17c87a1100a 0x3042e4481f8c6a 0xeb43fb881f07ba 0x17ec24c83770732) (w 0x162c2c085390ae6 0x204c316849f0782 0x133431284250c6a 0xf043188821096e)) (q (w 0x18dc1be8183093e 0x17ee404862f0f22 0x15cc12785a10759 0x168616b85430a66) (w 0x189c3fb826b0c46 0x974120826f0b36 0xa5c0f08761096e 0x17ec1fd87a109c6))) (q (q (w 0x18b424f83c10c62 0x60c404862f1026 0x18ba0c1c63506fa 0xbec36d426f8f92) (w 0x158c1e3854e8bf7 0x115c2fd857105da 0x153e24786290c66 0x17ec2a7842105d9)) (q (w 0x9bc31b4421891e 0x202a137c63b097e 0xbec3a8832f06d6 0xe1c3e683b70f26) (w 0xcca2a7c6310afa 0x64175837b0b4e 0xd8404c83a90096 0x16042d885730b66))))) (q (q (q (q (w 0x661b584230e36 0x1040a48061010d 0x189c23c859b0e6a 0x12ec0fe827504ee) (w 0x12d424e84a309ae 0x160c39f85ad0916 0xebc213863b0b0a 0x1fb4034834108ee)) (q (w 0xf1c1b5863306c2 0x641e485c90786 0x18a42fc848f0bf6 0x12fc31b854f0c5a) (w 0x1e9c137862f0c76 0x1ea41be81830c62 0x1f5a00cc63106d6 0x18dc2b585b3065e))) (q (q (w 0x16c42cb81968097 0x12c2bb82ed0842 0x123c314863306d6 0x17ec202840109aa) (w 0x641fd857d0c5a 0x18ec25f86370c5e 0x18c40c187a704de 0x203c31b401986fa)) (q (w 0x127c25a862f0996 0xb5c3d6859a8097 0x153427082970482 0x108c3cd858b08e6) (w 0x1c2416b409984ba 0x20620cbc25d052e 0x189c0cb84e108e6 0x2641e485c904ea)))) (q (q (q (w 0xdac02587fb0c5a 0x112c25c87690c62 0xdf40c1849f096a 0x7843ff404b8032) (w 0x12c1fd87a109c6 0x6424f87690972 0x125a00cc37d0306 0x1f12025c4950b2a)) (q (w 0x75c0e240998856 0x65e3dc82f88307 0x9be29787bd05f1 0x13ca175c2f10839) (w 0x512176c2090416 0x9c0c5437b8192 0x112c0fe848886fb 0xeb41f381408753))) (q (q (w 0xf9e1a68752875f 0xfe2200c3810f1d 0x163a202c38d0222 0x9dc25d4421871a) (w 0xd4c17c442388a2 0x6600c862a88ef 0x138a24ec4ab0971 0x2fc38c44d58956)) (q (w 0x153e13984ba89af 0xbe405b83d70721 0xac052815887af 0x15c6265864e8ac7) (w 0x1d6a2bbc4090ef1 0x11c22bec2a70812 0x130c31e45838856 0x165629481ec8b1f)))))))) (q (q (q (q (q (q (q (w 0x166e0ff820109d5 0x1934007800d0bfd 0xe6424a45a78012 0x172621585ad8742) (w 0xfca2fcc23b09c5 0xd7a311c3f70152 0x19342d346258e5a 0x7640ee84e48b4f)) (q (w 0x1f1c215861c83b3 0x189e19482f88c3b 0x18be21585c90f2a 0x18c62ff86ef1019) (w 0x18ce11384a3092d 0x4dc09c81df00c9 0x18de07e81428c6b 0x12d231dc52f07e9))) (q (q (w 0x8fc11844af895e 0xedc2b183bc8ddf 0xbe41cf83f48e13 0x1cb6051815c8e37) (w 0x126c24a823f045d 0x1d861c3849a8e6b 0xe1c24a823f0935 0x1e460e587428ef3)) (q (w 0xe1c3bc822f0935 0x1c6e3b6871a8f27 0x1104224819f0315 0x11c40c18468833f) (w 0xeec3b5871a8307 0x1e6e18082f88e37 0x138c27083570839 0x149629284ea8f4f)))) (q (q (q (w 0x7aa3d6c2050f65 0xd5c23741eb8a52 0x1122294c33507ee 0xef2013c0270052) (w 0x11f42aa47b38602 0x8e421b828f08d6 0x12e43b484b50dee 0xfac1e8804a8f73)) (q (w 0x11ac23884e30872 0x125424b828f0512 0x189c25b4289893e 0x189e11786f702de) (w 0x125405587b90512 0x8ba144c49f092e 0xd3411d846f051a 0x8ee23d84df09c2))) (q (q (w 0x155423e82b509c1 0x12d437b8239086e 0xa22146c4b90ed2 0x2ac11d828d0b5a) (w 0x8ee24f8497092a 0x12dc13c81670909 0x10e43fc82f90652 0xa3c31982c508d6)) (q (w 0x1254055823b0c4e 0x11c2144c5ad092e 0x1cca146c46b069e 0x130c34c436f86de) (w 0x19641b785b68c4f 0x67c1d983088e67 0x17123dcc0050382 0x1ccc313836f0986))))) (q (q (q (q (w 0x7cc011808b05f6 0x10b41fb80f5004e 0x7140ad81870892 0x2ac147822f02d6) (w 0xd4c1a7835b0f72 0x9e14682ef06ae 0x7141d981f50891 0x11a419a83390096)) (q (w 0xa3c117816b004e 0x2ac11d8289051a 0x9e2d68497092a 0x12e03c806b0b75) (w 0xa261b586250851 0x67a147c0c90759 0xb3419e80050612 0xa3417c84010706))) (q (q (w 0x155437b81bd08e2 0x10dc3b484b90472 0x12540558027096a 0x32438c436f892e) (w 0x12d4227836e8803 0xdac1af4027804e 0x10b603c866c86df 0x1b0c00680090a81)) (q (w 0x3400486028b5b 0xe4a2e2c00f0cc6 0x18121c9c3ed0736 0x19d4004800d001e) (w 0x19d621584488c4b 0x120a399c42b0885 0x1ee627184e106ae 0x11aa241c1d70905)))) (q (q (q (w 0xd7a3dec1b908fa 0x1db419f47c58b62 0x127c270433f87f2 0x23c1aa80668f93) (w 0x112c2214355810e 0xd4c19283748f9b 0xcec08683f686a7 0xc6400b80328faf)) (q (w 0xce02b8114802f 0x138a18cc10f07e9 0x1e8c01347f7857e 0x114422147a38856) (w 0x1fee1fd84e48887 0x8fc24980ab0465 0x174c1e4868c8467 0x1441ad80648927))) (q (q (w 0x14609c813f09ca 0xbdc21b83df0969 0x190a032c2f30876 0x11ec27247ff80f2) (w 0x202e18e84469013 0x169a407c05300cd 0x3ca109c2110426 0x12b43fb48198162)) (q (w 0x1fe413888188fef 0xbbc17a83de9033 0xe4e0548392903f 0x155200bc191002d) (w 0xf242f14191801e 0x178e0b788188aab 0x171239bc4110e6d 0x1c08a45c58cc6)))))) (q (q (q (q (q (w 0x10ac3bb4819800a 0x10e43d747778db6 0x1ed63da844c9043 0x208e235828d0909) (w 0x24006800f02bd 0x1b43214825886a 0x14fe28c853e904f 0x1e62414c3870929)) (q (w 0x3dc278482b870e 0x43c1fb482d81f2 0x1eae19d87aa905f 0xeec1df831d0ea5) (w 0x20c619783f88ea7 0x20ce132826b1049 0x20d602a80590ea1 0x171a13cc2790971))) (q (q (w 0x242ed800d001e 0x1dcc27145c78bb6 0x3400480108bb7 0x56a3b9c6bf001e) (w 0x182241bc00f0012 0x1a4c007800d0012 0x20ee24f84b69073 0x199241ec0ab067d)) (q (w 0x175241fc4c9098a 0x184a420c0c9017e 0x184e006800f0012 0x210e2e680c10cb5) (w 0x21042e580c10c89 0x184e35a86128b97 0x1c6a2d6c00f0b59 0xca436e4841870e)))) (q (q (q (w 0x1e4371431f863e 0x32412848458fe2 0x206e07d881a908f 0xb5a424c20505b1) (w 0x11442a7484b84c6 0x213603c86908a9f 0x512427c0790e75 0x1c4277485180f2)) (q (w 0x80c03586d890a7 0x215e20a84e290ab 0x216621d84370969 0x1eb210ac1a10429) (w 0x23238ac2630e2a 0x1a320f1c1e303ba 0xcec238485b86d6 0x217e102862c90bb))) (q (q (w 0x1a32083c1070e05 0x1f6417c486180f2 0xe361c6874690c7 0x110a080c10109cd) (w 0x2196215844382fe 0x1fc2433c0610c19 0x139a434c5090b02 0x18c04344e7818e)) (q (w 0x127c271486b8ff2 0x109c23987fa90db 0x152c39f87050916 0x11cc3d047fb8a92) (w 0x21c62f1860c90df 0x1ec62de87b10d19 0x21ce28482830281 0x9f6286827d0eb1))))) (q (q (q (q (w 0x105a3acc4511075 0xbe243ac4e307ba 0x133435148779012 0x40c1fb869a90f3) (w 0xddc37f410381ea 0x21f626486a490f7 0x196a43fc7f90845 0x5cc126488190fa)) (q (w 0x22160c381fa9107 0x1f22443c3a109c5 0x132435186a508fa 0x113c25d4889899a) (w 0x3fe07f81009117 0x40632d84c30d4d 0x8ea273c0c509cd 0x1a8c352888d8856))) (q (q (w 0x40432d84cd0992 0xcbc1b7868c8203 0x224629784e2911f 0x1d44294893889e) (w 0x8be055822e90a7 0x7b244ac4e709d5 0xb3c08046e78dce 0x994135860c912f)) (q (w 0x146c2bd83ce9133 0x1fc41fd8102879f 0x16c43828143111e 0xb642a1854b0a12) (w 0x18b43468079040a 0x1a74353829f112e 0xb3c31641038cb6 0x40c337457b8202)))) (q (q (q (w 0x90c12084e08207 0x21b41948416911f 0x129a44bc51f1076 0x21ba111c42b0446) (w 0x112c3ad848907f6 0x129e28f883b0782 0x226423e81d30e51 0x152439f8101094e)) (q (w 0x81443e829705b2 0x19bc34e81030af6 0x60430644a78cb6 0x40443e842b0446) (w 0x202c1ef41818cb6 0x129c44481808af7 0x196c43c81030cb6 0x113c1ee84ba8207))) (q (q (w 0x1304357418184da 0x12f435844a7897e 0xc28281049017 0x141603c8698820b) (w 0xaa2437c3650115 0xf8c2ba453f8a7e 0x202e260880a87c7 0x21f625f84bd0d91)) (q (w 0x222603980770209 0x16ea44cc573051d 0x1b322ddc37306d6 0x202e40586b3098e) (w 0x111a44dc4bf0d6d 0x12fc329489d88a2 0x98c0618744913f 0xe7c19483de9143))))))) (q (q (q (q (q (q (w 0x2142451c4b9096e 0x3441b48a58182 0x12ac13884b8906f 0x22a603a882c914f) (w 0x1b22455c27701dd 0x184a456c4c70996 0x1b0a309c2b50562 0x132c35b47398e72)) (q (w 0x12de22884b6915f 0x22c634a84c50d2d 0x1a522d6c6c30b59 0x6c2459c68f0996) (w 0x71a45ac20300de 0x119417348b788ca 0x8143ce42e780b2 0x22e626286be8f3b))) (q (q (w 0x22ee3ce85870fe1 0x161e3f885870f19 0x1c1e3f887070dc9 0x14fa45ec4bd0d49) (w 0x22fe11a81cb031e 0x1fc41a484590665 0x156a460c79d06de 0x1aca461c4070806)) (q (w 0xf941f148c58986 0xf961ac87f887c7 0x16042898573075d 0xf8c21243af8b16) (w 0x131435843af875e 0x41a1f1c8ad0d5e 0xd9404441078216 0x22b626486968d5f)))) (q (q (q (w 0xbfa462c4cf1189 0xb043e4430d861a 0xf041d248c788fa 0x14ae29582529193) (w 0x129c35984cb0d95 0x4de3fe8136894f 0x12da157c2af0c19 0xafc2e244b784ee)) (q (w 0x77404346b38582 0x171426687729197 0x199c26686c8919b 0x1314365483f907e) (w 0xcc407e85a2919f 0x1964266869481fb 0xaec15c882491a3 0x2356261866491a7))) (q (q (w 0x235e26684bf0cd1 0x236631e84cd0c9d 0x111a46dc0790cb1 0x231438748dd85f6) (w 0x171426186208e1f 0x132426186cc91bf 0x19a425e866691c3 0x133c33348e391c2)) (q (w 0x132435848e5898e 0x1732473c8e50cba 0x177a474c5d7099e 0x18f2475c5d7098e) (w 0xeba476c647099e 0x18421d7c0c10792 0x1ab4007800d0012 0x160c0eb87c68013))))) (q (q (q (q (w 0x3e46b88d4801b 0x234c308c1910e4d 0x127c43685db0572 0x21f446786cc8f8f) (w 0x235c00786ca919f 0x234e03c8288801f 0x1f162c0836d0f89 0x1a3a43cc8790cb5)) (q (w 0x188246ac659099e 0x1bcc0f64621897a 0x17341e4865a8de7 0x11e60f384788cb7) (w 0x1ed2359c2b70d65 0x55c10c44318862 0x1ed621584948433 0xe441cd82f50fd5))) (q (q (w 0x75c41b433f867e 0x170c26485b683af 0x177c26485cc8b6f 0x177426685cc8fd7) (w 0x23be060878291af 0x16b2478c38707e5 0x1ae2479c5c50992 0x1ada47ac65f0992)) (q (w 0x208a47bc65f099a 0x344392482382b6 0x23c099808a81a3 0x1c9626586708267) (w 0x23e634b84c70d1d 0xb6245cc8b90d85 0x22b432c41eb83d6 0x21760e0885c915b)))) (q (q (q (w 0x23ee33b84c50cf1 0x23f632a84cf0ce1 0x203247fc41507e9 0xfc045422b8456) (w 0x17e2406c5c30bbe 0x10242f4423f847e 0x2a424d45e98cf6 0x1e431345f9814e)) (q (w 0x155c20d490191b6 0xbd41a787e68837 0xcdc08983f69207 0x1b941028712866f) (w 0x1d1e1c487468e27 0x1dd63ba833b07e5 0x16aa3edc7db07ed 0x59441149058176))) (q (q (w 0x76c033416582be 0x1b720edc089011e 0x70c0ad479b8f36 0x212c05f86d49047) (w 0x208621a8820920f 0xdb403787c5084d 0x10ac1ab841a86db 0x28c12b441b8fc2)) (q (w 0x12d421e849484af 0x242605f88448f8b 0x1baa3e2c7c5076d 0x10dc01746eb8606) (w 0x502485c43502d2 0x129420e44f989f2 0x1f863f0842b06ae 0x1fba175c2ef05d5)))))) (q (q (q (q (q (w 0x81416a47ef81a6 0x243e13d8534921b 0x243c3d1c49f0f45 0x2312488c8c50a3e) (w 0x105a489c90f0fc2 0x243c48984191042 0x2086462891107aa 0x19dc2dc833106d9)) (q (w 0x31c082436d8cda 0x6b414a45b9818a 0x5fc44e48c5852e 0x174c3e787ac913b) (w 0x243e348866d0c86 0xdb6213872306d9 0x9e2391c2630e0d 0xe6c1d188070ed2))) (q (q (w 0x106e20d84a684f3 0x205a32ec4cb0cb9 0x1974332480787a2 0x106c446865d9042) (w 0x205e3f0841a8ccb 0x175e2ee84cb0bad 0x16fa2b8c5710c8d 0x1aa42f886b701fa)) (q (w 0x16fe166866481fb 0x19c213cc39f04f1 0x11e42dd875b06da 0x694487809101fa) (w 0x1da441d83c1042a 0x53c00c849f08a2 0x20e439185c681fb 0xac431286130b4e)))) (q (q (q (w 0xd441ac80fd056a 0x1e9c20e8297056a 0x127c33283fb04f2 0x3f62df80190836) (w 0xad410ac8250c21 0x9c43e2839b0f4e 0xf6442c851f0ed2 0x106c24f866501fa)) (q (w 0x3f633282c5102e 0x105c24f8419100d 0x199407e82b70e3e 0x1f8432e40fd8836) (w 0x1dec2e242798836 0x231c20b83d10ece 0x9e4331849f0832 0x106c07e88210cba))) (q (q (w 0x7ea07ec0fd0596 0x9440fe806902e6 0x144c29c82db028a 0x7c19642798a9a) (w 0x1ac2de401f8052 0x122c0e884308053 0xdac35c41d1891a 0x6de0db81e486db)) (q (w 0x796036820d0e01 0x11741d583790665 0x11342ad8489078a 0xd841b1836906ce) (w 0x14840bc800105fa 0x13cc27585650b22 0x14b42b581ed0396 0x63c11a85370e7e))))) (q (q (q (q (w 0x1c0436c850d0a1e 0x1e406088a5109e 0x1b4c0a14001840a 0xbf603c836082f3) (w 0x12e412d82cb0465 0x2061b980808467 0xb6a1b3c73106dd 0x3ec0a143698ff6)) (q (w 0xe7e373814486f3 0x38c1ad8357027d 0x1df2071c3df05f2 0x1e421adc85106d6) (w 0x25c026801b031e 0x5140a181ef03da 0x63e11a851309f6 0x25c00d804d09e1))) (q (q (w 0x21440a181ef03da 0x6e03c85090dbe 0xb620ccc1990861 0x63e2a682db031e) (w 0x2f406d80950281 0x238c18c880a812b 0x1dbc1df86a4817b 0x61c01843ab8176)) (q (w 0x144c1d585df006a 0x1e242c580bb05f6 0x1a400c84290f16 0x1ae414488d306d6) (w 0x150434b85a30b86 0x23fc084832f01ea 0xbc41e086c30b32 0x239a1d5c399017a)))) (q (q (q (w 0x2f41d083ab0b5e 0x27c1eb40bd8732 0x1eec14743ab8d86 0x144c2b981850ca2) (w 0x64214858b0b02 0xc7419488d306d6 0x20fc19a869705f2 0xcbc1e086c311ce)) (q (w 0x75445b84e4830b 0x27c14a813d059a 0xc6408783910156 0x202419e41d5856e) (w 0x61415b81d507c6 0x61635c86a5017a 0xcbc16688d30c71 0x1ae40c288e30d2e))) (q (q (w 0xcd441f41858782 0xd3c27282b711ce 0x7560c286c307a2 0x202c19ec33507a1) (w 0x1b0c0c281d5119e 0x238c417880a830b 0xf1636183d083ab 0x63c2cf879d0d71)) (q (w 0x1394239869700f2 0x81430d86890d82 0xb3431c82c50cf2 0xb6c45f82d887af) (w 0x1424296854303de 0x1e40a186f30a1e 0xadc1eb43df840a 0x19e21ebc18503aa))))))))) (q (q (q (q (q (q (q (q (w 0x11ec1e84419858a 0xf1423d846c8837 0x16b220ec83f038a 0xf1440482bf113a) (w 0x1f9c1d987b7083a 0xf5c473883f07e6 0x2f605e818503aa 0xa5416586ef09c5)) (q (w 0x42c40582b70386 0x61600587d711ce 0x4f414a823d0755 0x20bc1cc805300b2) (w 0x42c15b83370632 0x614467883f07c6 0xfdc3584053817a 0x6b437980f507d2))) (q (q (w 0xcbc22c86c908da 0xa14268405988e6 0x7b40a1845f07d2 0x165c27d85130036) (w 0x1a2402c848b0b3e 0x212202cc35f0c36 0xc28e40bd854e 0x25c07c80fb003a)) (q (w 0x144c2d8814305fa 0x1fc41b5858b0b02 0x186c344869700f2 0x115c1f084d307f6) (w 0xc42286968007 0x81c368400387f6 0x25e15f84d4803b 0x1e43ce818f0b3d)))) (q (q (q (w 0x1a2436086970217 0xeb209ec6390c36 0xd7a0eac3770ae6 0x9c441b42078ace) (w 0x3d42ba42bf84ee 0x20741fb83ab86ee 0x1f041b143b3869e 0x143c29b856b0762)) (q (w 0xf161bd80c90a1a 0x11ba1ebc3fb084d 0x11f437c85db07d6 0x69c114883911aa) (w 0x125424b823b04ca 0x10ac28f872f093e 0x1324166865884cb 0x234220ec2650d2e))) (q (q (w 0x20e220ec41d059a 0x113c29785db100a 0x2344397849f08a2 0x10c634988b11166) (w 0x12ac15888930969 0x1a34299829288b3 0x28c372871b0a86 0x190c10b86ef04ba)) (q (w 0x113c16582950976 0x138429783ef07d6 0xad40de880308da 0x18ac349866d08fa) (w 0x1964263868f083a 0x10c413286970992 0x243c1e4869087df 0x1f9a22ec5d307f6))))) (q (q (q (q (w 0xec2237c4e508c2 0x150c2b987150922 0x1174237829705aa 0x19b4102868d0186) (w 0x190c34b84c70d1e 0x1cdc17c42d58ba6 0x111c17d82d50602 0x12ec254825d0336)) (q (w 0x1f943cf84230ed2 0x11641f7883908a2 0x131c264868f0cb2 0x18ac21882650d2e) (w 0x502132c693083a 0x1f0a16ac07109ce 0xc6c22043ef840a 0x51e03c8146883b))) (q (q (w 0x50a218c2cd0031 0xb1c08044598052 0x334134445d8206 0xff421242698072) (w 0x11e603187f888df 0xfec353813f00a2 0xf0434e842508de 0x43c34d86a101e6)) (q (w 0x41c01c81670516 0x2ec0a085090b02 0x108a028c45d01ea 0x14613b805101c2) (w 0x16041e0846f0d39 0x134613b80f081c3 0x117408784c10d35 0x18b43ce868c89ab)))) (q (q (q (w 0x1a7228ec07d0d3a 0x16f4290c3c10dd2 0x142439f85810a3a 0x3d403481430a1e) (w 0x139423980f10cde 0x14413b80eb0256 0x135435381070072 0x147622e828b058a)) (q (w 0x1ec2290c5810a41 0x3d42de85210a12 0xe4028827701e2 0x11da290c45d020e) (w 0x147429080890646 0x2cc093812b09ca 0x1a9c13b80eb01e2 0x1a8401c805109aa))) (q (q (w 0xe622e828b020e 0x2c409388cb0c19 0x1204367809080a3 0x2c4093860d03ba) (w 0xf7407141dd8d42 0xe8425981dd01d6 0xd435088750d42 0x130435340e3820e)) (q (w 0x43c34d80e303bb 0x38e22e80390516 0x1a405d805101d9 0x11de07a81430282) (w 0x23c093802501d9 0x217a240c0350122 0x135601a805100fa 0x3cc09f824310cd)))))) (q (q (q (q (q (w 0x109c1fd84e309aa 0xd40fe848106ca 0x94028413f8cde 0xb6c12e80f101e6) (w 0x160426086a7027e 0x38c23b85090a86 0xe4145810f0d36 0x1a7422e8107006a)) (q (w 0x1abc38540518cde 0x1aba071c0bb004a 0x1c140a1842700d2 0xb6c2a1854b0a12) (w 0xff407180f104ba 0x49c09584e50d4e 0xd4087869b01ea 0x1b5416d40e3820e))) (q (q (w 0x3cc076825d0176 0x41c01a80f501c6 0x1a9c382846e81c7 0x12cc16d84e10a96) (w 0x4fe1e0866f04ba 0x224353812f09c9 0x1e2c284836501c2 0x3d405d80250282)) (q (w 0xd4145810f0d36 0x14434e845d020e 0x13940ee42438782 0x4fc12180eb0256) (w 0xa2c087869b01c6 0x1a7422e8107006a 0x217a071c0510cde 0x2c4093860d036e)))) (q (q (q (w 0x1a4435412783fa 0x1a9c07085090286 0x90c07584b309c2 0xd4087869b01ea) (w 0x49c0fe86a1020e 0xe4337805101c6 0x1a9a070c45d0516 0x1c2c09783fd09ca)) (q (w 0x2ec0128365010e 0x49c07080ed0902 0x19bc02880e303fa 0xa2c087869b01ea) (w 0x117408380350072 0xe622e82c50d3a 0xaba028c5430dc9 0x52401c40e18566))) (q (q (w 0x216042813681c7 0x1342079c27701e5 0xfc07980af01ae 0x9426841078292) (w 0x9601f8149020e 0x162c083c36b0851 0x19fc305869f031e 0x404162866f0d3a)) (q (w 0x1a3410281278782 0xb14337807d0c5a 0x11e2095c0690202 0x18b2097c0250d42) (w 0x58c2a6807b1092 0x4ec057858b052e 0xd943fe80850852 0x524350812f0122))))) (q (q (q (q (w 0xb14337803f0d3a 0x4ac1e080e30202 0x49c3464085804a 0x2140fe820f0c5a) (w 0x10a2012c069004a 0x63a042c69d10b6 0x1a7c042858b10c2 0xb14337867f0c16)) (q (w 0x83c31681fd0202 0x123412e8754810b 0x49e33782050dca 0x5f401880df0355) (w 0xbe40b183250636 0x6407980b3015e 0x162c2a686a1024e 0xd9421485850e7e))) (q (q (w 0x18c3fc8101058a 0x214047808700be 0xfc34e81490d42 0x5240794085804a) (w 0x3ce04283c1007e 0x58c17c831b0061 0x66c043805f00c6 0xfc0a480df0342)) (q (w 0x87206fc0af0166 0x1d5c04381ab00c6 0x37c07880d70056 0x9401f81490d42) (w 0x2bc05980850782 0xb419640df81e6 0x18c078816305f2 0x2240d081a300be)))) (q (q (q (w 0x2cc05780df011e 0x9404283c101e6 0x9601f81490d42 0x4e409a83590bc5) (w 0x40201fc60d0162 0x9743834063859a 0x1ff434680f1010b 0xd3417c80410112)) (q (w 0x6ec162805b0cde 0x2bc1fd870301ae 0x18409a813b0166 0x94070869d0d42) (w 0x18c01c862d0202 0xe401f405b8292 0x40401280e10292 0x394056403f80b6))) (q (q (w 0xbe41d1839b048e 0x1c0c112803f0082 0x4e409a835900be 0x1a8402d860d0162) (w 0xe4080802501c2 0x184438403f8292 0x38409c813506b2 0x52401c8101004a)) (q (w 0x1a3202dc03f006a 0x18409d83fb108a 0x2ec02d80b10c1a 0x40401280e10d3a) (w 0x52403180390c5a 0x1a34042866e80b7 0xfec3fe821101e2 0x18409d8089010e))))))) (q (q (q (q (q (q (w 0x52435080b10c1a 0x4d41f280ec80bf 0xd402d805f0272 0x38434e86a1007e) (w 0xe43168101004a 0x21c201cc14900c6 0x4d41ac80610106 0x9407081490272)) (q (w 0xd7a01fc0390202 0x144c2d8814307d2 0x16e213858b0b02 0x109c2c58205031d) (w 0x18b4346805f86d6 0x19fc305869f00fa 0x16e40a1406380d2 0x16c2c58513028a))) (q (q (w 0x191433f860b084e 0x1a341b5810104f6 0x19bc0318703008e 0x18409d83fb058a) (w 0xfc05780b10c1a 0x38401c806901c6 0x45c0a4869d004a 0x10f425a40258202)) (q (w 0x11443ca879e8073 0xad425f86a6807f 0x94202dc6a30c1a 0x1e42ca406183d2) (w 0xd7a031c2050dca 0x157c0638363061a 0x18c00d885108be 0x16c4284820500f2)))) (q (q (q (w 0x18e3fc851e8037 0x1fc2041c0f909cd 0xb14080408587fa 0x98c43086d8810f) (w 0x81432285d50b96 0x2b631680870cde 0x6b43b1852910c5 0x7bc0f680f502e6)) (q (w 0x1a8c21588610286 0x12fc28486df0d36 0x17b405e85430982 0x1a8445e80ad004a) (w 0x18b4043866f040a 0x98c03185d4815b 0x18e33786a10c8a 0x1b942a1801b0d19))) (q (q (w 0x182c33f864500c6 0x1a8c043862d0cde 0x114402d401b911a 0x104441d886d100a) (w 0x6e080888d0036 0x1a6c265888d0d45 0x6e05686a70036 0x1a7202dc8610c59)) (q (w 0x1b62031c3fb0fe2 0x19142ea85cb04c6 0x11cc19787da815f 0x18c34e879d06de) (w 0x167c263869b0d1a 0x16c0c7856d0b16 0x182c34f801b0d4a 0x21c33782050cfe))))) (q (q (q (q (w 0x40405686a70c5a 0x16e05582308037 0xf3a031c373084d 0x12341ca8349062e) (w 0x1ba41b980630916 0x162c2cf80d90d3a 0x16f4014818f015e 0x21c33782050036)) (q (w 0x18b433f860b0d3e 0x1ba400b80808037 0x2fc27384fd0d3a 0x215400e8713009a) (w 0x19fc305802908b2 0x1b7c28482050c8a 0x1c142a484ff0a86 0x6c12e86e50a96))) (q (q (w 0x1a3200bc5bd0c5a 0x13441685651182 0x50c0f68637018e 0x81433f860b0db2) (w 0x150c2d886df0a12 0x152c38285490e7e 0x17b434e88610dca 0x18b400d825d0c8a)) (q (w 0x1a3200bc017004a 0x142400b85cb10a2 0x97431686e50a86 0xb1433740178036) (w 0x4041668101002e 0x5ac25587b8802f 0x514063882c8037 0x2a41c7401d8286)))) (q (q (q (w 0xd7a012c39b07da 0x131c3384029865e 0xf1c2ad40638cf2 0x8dc3a140818786) (w 0x36c0ca8015039e 0x51406e82db012a 0xfcc01983f4810f 0x21e04382d68067)) (q (w 0x1e72056c37b0ca1 0xa423640af89ee 0x22d42a181ad0b62 0xa627282971092) (w 0x152c38287f10d71 0x1ac2058c3fb1092 0xa7c3668415099e 0xa4a059c667053a))) (q (q (w 0x3fc10c84eb04be 0x2b43cb807300ee 0x194430d86c10d12 0x2ec07885de815b) (w 0x16b43c1881b0352 0xaec15c84bb0bea 0xb1c32882dd057a 0x1bd405f8060817b)) (q (w 0x200425d85df04ba 0x1944243848b0896 0x1861648019058e 0x16b437a806903c5) (w 0x31e13a82730bbe 0x31c17083a90975 0x194403083730b86 0x17d2063c473058e)))))) (q (q (q (q (q (w 0x5340a585df1036 0x18406383730b86 0x139427184730956 0x2f2030c2c70ca2) (w 0x6c2030c06105be 0xb6205ec6f30502 0x9fc14280c782f2 0x17d205ec079017a)) (q (w 0x162001c4150006 0x1e41b581430e62 0x11e023833281af 0x154440c81630ac2) (w 0xc3c1ca83f70c46 0x10a4213832f0686 0x15ac2c0835f06c2 0xdac0a1850f0a12))) (q (q (w 0x16b407d869700f2 0xaf415c82bb0bea 0x133426786c10d12 0x20fc16486390006) (w 0x36633388e111ce 0x1dd43a483d10a9d 0x153a06fc6c30016 0xfdc311811500a6)) (q (w 0x165c03040e191ce 0x16c41e085130a72 0xcbc1af88d30ada 0x202427180df01c2) (w 0x1e4473800301b2 0x199c47082c90c72 0x23ca030c36b107e 0x11f427180610956)))) (q (q (q (w 0x18e400180d909ca 0x199c47088e70592 0x452030c697107e 0x154408b8561008e) (w 0xc3c1ca83430816 0xd7c1b08429084e 0x143c284856b0b02 0x3d434b80790286)) (q (w 0x1b0434483f70c46 0xc26684c3099e 0x239c41f82c90c72 0x1841b2866711c2) (w 0x2ec37886a48007 0x15b4289814506f6 0xdd434b807906be 0xd94001832f066a))) (q (q (w 0xb2431c88e700c2 0x1ae41638651107e 0x18e405e86968007 0x7f400186790cce) (w 0x1cc44a8140808f 0xa6c14c826100c3 0xb6416d835f0502 0x165c2a685130b62)) (q (w 0xdb406cc48b0b3e 0x194419784730d2e 0x7cc167847108d6 0x1a2430d81fd008e) (w 0x20fc00186790d82 0xdb434b40478cce 0x3863e687c281bf 0x127425d845511e5))))) (q (q (q (q (w 0x98c2ef87f904de 0x6e40fa80e104ba 0x186c06c847308d6 0x1e1c36186c10d12) (w 0x1944470883f11ce 0x19e405e8639059e 0x139a06cc6670006 0x1840a140e180e6)) (q (w 0xa0414d829904c2 0x153428982d905b6 0x11a4239848b0b3e 0x194406f80d9065e) (w 0x186c05e8639059e 0xc33c86c10d12 0x18634b8667107e 0x2340458041029d))) (q (q (w 0x1054297880f01b3 0xe7408488fe81c7 0x4cc01b804302c6 0x91426f82c311e6) (w 0x11a40fb80e309ca 0x1e1c00186c308d6 0x1ef4473885d008e 0x38e33388e1107e)) (q (w 0xdc0458123011d 0xfdc31181150a82 0x10c04540e591ce 0x39420a840d00ce) (w 0x238441f88e70f0e 0x362072c0470cce 0x19e20a852f00ce 0xfdc31180970229)))) (q (q (q (w 0x7dc07285ad00ce 0x1e1c00186c308ca 0x1ef4473885d008e 0x38c33388e1107e) (w 0xa0c140874480cf 0x25e05f826309f2 0x1042d687f705f1 0x177c0a4808f033a)) (q (w 0x1b0c0fd8173012e 0x106167865111c2 0xfd405683890d49 0x15b408485130a72) (w 0x1a403e835f0a82 0x16b2020c2cf0082 0x203407480e7093a 0x1564034808d0116))) (q (q (w 0x203c07d89070bbe 0x1a5c02385f5053a 0x19c238832f0f7a 0x1e1c167865101be) (w 0x170c33388e711c2 0x81431c883f041a 0x236001867900c2 0xcbc04684150081)) (q (w 0x37c3de806708e2 0x82c2e1863910ba 0x1841068209040a 0x239c3c380030cf2) (w 0x11c33388e1107e 0xd4c20e40418d2e 0x199c470878706ea 0x239c41f846b0082)))))))) (q (q (q (q (q (q (q (w 0x1a94064870a80c3 0x17d418d83b701f6 0x105429783eb0d72 0xd9436183fb0ffa) (w 0x2fc439874480cf 0xafc16b85df0a86 0xc9419381ab04ba 0x91414b88f306ea)) (q (w 0x11940fa806709ca 0x1e1c33c86c300c2 0x1ef44738041008e 0x20fc001824905a2) (w 0x241a023c66711c2 0x177c0a0826304fa 0x1f9c01886eb0176 0x1b0c178831b064e))) (q (q (w 0x15041ba83f701ea 0x19e447386670c46 0x1dc429740318006 0x11c40fa81f70062) (w 0x924168885d008e 0x239c3c380030d86 0x10433388e1107e 0x10610280bc8063)) (q (w 0xc432882cf0c72 0xc33c86670d2e 0xa1c29381b28063 0x1dc062821909de) (w 0x14ec0a1814100e6 0x6e40fd40478a12 0x108c25d85ad087e 0x10a412e83c1093a)))) (q (q (q (w 0x11c2a1858105ae 0x241c2ef86b906d6 0x18e436086890c36 0x186105820903fa) (w 0x42423188850a81 0xa7405984e50fae 0x133407a8061052e 0xc441f88e711c2)) (q (w 0x10431c82cf0ca2 0x199c00186790d2e 0x11841fb406783fa 0x238414b80b309ca) (w 0x19e441f88e70cce 0x23ca046c0310006 0x11840fd824502fe 0x10543db83f708ce))) (q (q (w 0x23403080fb0bea 0x239c47084cd00ce 0xb3c3288031107e 0x19e434b80410c72) (w 0x1860fe86670006 0xbe41e2844f11b9 0xfd41c483850d4a 0x1602033c75f0d86)) (q (w 0xdac21380fb008e 0xfec20a86b90bea 0x1a2430d808d00ce 0x239c47084cd0d82) (w 0x8241678651107e 0x57c0fc80690416 0x170c030807b00fa 0x1a5c0208639041a))))) (q (q (q (q (w 0xc433380030cf2 0xd8418788c2808f 0xbb41b584270852 0x160416b825f0d72) (w 0x143c284856b0a86 0x4240a185f5053a 0x1f40af804701ea 0x170c030806900f6)) (q (w 0x1b04344861b041a 0xb3c328803111ce 0x19e434b80410c72 0x1662023c6670006) (w 0xeec3b583d3066a 0x177c28487970d4a 0xa7416c89070a86 0x1b0c08480a10152))) (q (q (w 0x194441f88e711c2 0x1a5c0208639059e 0x11c33380030cf2 0xc5c2ad406181ea) (w 0x123421483950692 0x1ae41b584270916 0x1cc03b80c509e2 0x1cfc38281430282)) (q (w 0x150c2a4854b0a12 0x1b04344861b05b2 0x144c05d814080cf 0x122c3a4859f0fc6) (w 0x11842a0836d07e6 0x1394086805308e6 0xa5c14e80b309c6 0x238407a806100ce)))) (q (q (q (w 0x1944018883f11ce 0x1a5c0208639059e 0x11c33380030cf2 0x23cc0bf844680a7) (w 0xd74122844b05f6 0xdb41978461091a 0x17d420a87b707ee 0x152407d85b10e7e)) (q (w 0x23416c80670a86 0xb3c328804700a6 0xc434b80410c72 0x239c41f80030cf2) (w 0x122a018c66711c2 0x2bc4244041840e 0x14e01d80ee808f 0x10a425680b51191))) (q (q (w 0x16dc00c820f11e6 0x167403680790e0a 0x19641b5848b0082 0x239c20a8599065e) (w 0x11f423981fd0cc6 0x105443b4041907e 0x5f40fd40618cc6 0x1d3c030406780fa)) (q (w 0x13244738415107e 0xe643b440618062 0x1f647388ff00db 0xdd42db80370121) (w 0x196417a80410f02 0xfc41d283c111ea 0x239438680f5082a 0xfca01bc8e700fa)))))) (q (q (q (q (q (w 0x494096803700da 0x105426d807d0252 0xbd413786b311ce 0x1324030866311ce) (w 0x33c07540378062 0x111c3f581a9034e 0x5f431e8907060e 0x1f9c23681c5059e)) (q (w 0x3d43868129024a 0xbe423d875f066a 0xb0415586b3006e 0x23942698061052e) (w 0x198c4738415107e 0x11b201bc0310992 0xb3c1df81c507e2 0x1fac483863d01a6))) (q (q (w 0x20fc47386eb0606 0x10607a82ef0cc6 0x180433084d307bd 0x227400c40618cb2) (w 0x3b43f5406d80c2 0xb418e871700fb 0x104440806d05f6 0xf647a803d01ea)) (q (w 0x10631e89070fd5 0x1c3409481250079 0xdc3db88e5022e 0xa5c4738415107e) (w 0x132435984d30556 0x241c31e403d8062 0x1bac167804080db 0xbbc33180070722)))) (q (q (q (w 0x241c03e404185e2 0xb3c099863d0646 0x83c1b5855900d2 0x29404f86350086) (w 0x18400c804102c6 0xa5c17882ef022e 0x196419788ff0d66 0xdc47a803d07ee)) (q (w 0x134c15588e7082a 0x1b2021c0310992 0x9ac119406d859e 0x16a431e83c102f6) (w 0x22aa03ec377120e 0x1f43f580450ff2 0x58c1c480a51102 0x4c403080190082))) (q (q (w 0xbbc33181170086 0x134c1558297006e 0x239c01e88ff0d66 0x3ba020c0310992) (w 0x1bf41c880a5013e 0xbbc02287f904ee 0x512021c45505e2 0x1d14284821f1112)) (q (w 0x212c05f82630a86 0x222414440458992 0xf5447a83910126 0x11431e87bf0782) (w 0x239422a80430fd6 0x132430086570cc6 0xdc08b804105e2 0x1acc26982ab052e))))) (q (q (q (q (w 0xfdc32c832f11fe 0x13244738415007a 0x239c20a84e50062 0x13d410d824e807b) (w 0x504483850d0a7e 0x180a020c0bf0992 0xfdc1c4846500ce 0x6402080f511fe)) (q (w 0x5441b482050412 0x97413981a10caa 0x105426981170976 0x18f40c686010cc2) (w 0x1e7a030c4c90f7e 0x18403ec7e708c2 0x23d41b587eb08aa 0xbc43db84ab11e6))) (q (q (w 0xdc26d88e7082a 0x186018883f007a 0xc743f384610881 0x1154030808d87aa) (w 0xbc43db84ab11e6 0x20fc01e88e7082a 0xe2405b4061806e 0x10407a88ff0272)) (q (w 0x9cc32a83690412 0x134c08b84bb04ba 0x6343008661082a 0x1f426487bf0c7a) (w 0x239c20a87b711e6 0x2343f5883f06d6 0x23d432c845500c2 0xbc43db84ab11e6)))) (q (q (q (w 0xdc26d88e7082a 0xc4264883f007a 0x198c25588f310fe 0x105401b87b705de) (w 0xc4264883f11ce 0x10442b88e68083 0x1f617786ea80c3 0xb5c104825f0331)) (q (w 0x1cfc2a1878d05b2 0x1e5c28785090cb2 0x9a431e807d1102 0x3d43868129024a) (w 0xc2c300866311ca 0xaac47a86b3052e 0x10c47f408d89a6 0x239c03086b3011a))) (q (q (w 0xf423980370cc6 0x18f2021c0310992 0x1424167876f008a 0xb6446d85430032) (w 0x196430086570e02 0x222403640458992 0x18f2030c6010cae 0x212c22a83c10f7e)) (q (w 0x142429b8543075a 0xddc03081450a1a 0x58c386809311fe 0x7f4102801900ce) (w 0x19640f285b7008a 0x22043f3884308ca 0xa5c15586b30ece 0x105447284d3022e))))))) (q (q (q (q (q (w 0xf401b82f111ce 0x10401884c9107e 0x105427180430fd6 0x2201bc04111ce) (w 0x17a004c5ad098e 0xfa41b7403d80f2 0x160428985b10286 0x23e403c87f10b16)) (q (w 0x98c05f86d88083 0x63c2b680588087 0x1b04344861b00f2 0x16616688e6808b) (w 0x6435883ff0081 0x4f202fc6b900b2 0x6410284e508e6 0x17d415b86b900b2))) (q (q (w 0x17e473880b00be 0x23e2030c36b11f1 0x18a036c18f00f2 0x17e473805f058a) (w 0xfec35c80410d61 0x239c166805f0032 0x1c04125872a8083 0x23613184d680bf)) (q (w 0x23e1b5820506d1 0x239a048c6e10281 0x1e41b14097858a 0x154441682d4813f) (w 0x230c00e840700ea 0xadc18b85090bde 0x1b941b487c30a86 0x81430786810d56)))) (q (q (q (w 0x201400440a5872a 0x29413188eb0846 0x202c47383fb1006 0x18c02c801907c6) (w 0xf0402084c7012e 0x98418b81d08013 0xb6c424848d04be 0x162c2c2854d0e7e)) (q (w 0x8143078009084e 0x25c02c801900c6 0x162a004c041098e 0x184004842900da) (w 0x81430786810d56 0x16400c809700c6 0x1aa402084c70c8e 0x239a004c041098e))) (q (q (w 0x1a92004c0090596 0x1b0434b85df0002 0x12f42ef40018c36 0x1cfc24440418bc2) (w 0x81433d40598a1e 0x2144398809e80c3 0x1b60df846a80c7 0x25e33483790bed)) (q (w 0x16d2052c3150331 0x29c0ad40a9904e 0x9b43fc8052815b 0x924344800080a7) (w 0x113c37d80190302 0x60b882c711f6 0x1502057c23f0461 0x81420c40b38226))))) (q (w 0x1bac00b40b58e76 0xbbc05f80c90bbe 0x113c22240b78492 0x2d40b9830502e2) (w 0x2d645c883f016e 0x2d405bc0791161 0x5c40c387d8816b 0x5ac0b50032))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8929278091649462231154),(1,133053860495474),(4,1982682),(6,133606435012781),(7,16913350842),(8,1053922586415644778),(11,14362787926),(12,1425454),(13,139103925928117),(14,123623216890473809235386382),(15,8560262142083443318919),(18,121510397894811),(19,1099011915513610422),(20,42041622597262738610845355541239308302),(23,1044959370579132584),(24,16241868914),(25,8117553796211801292946),(27,1139543759115231370),(28,134155654070471),(30,247617327702758439958677413922),(31,15168356521),(32,138554706690072),(33,292764215570276366),(34,4908887855181896435949905880940591),(35,3984933612520189952047),(37,9664061455),(40,226503757856815),(41,564562320547349111927666278535),(44,157787167195184),(45,1089987120515678387),(47,19647258434761987786661902),(48,1135012667535532079),(49,355825057190502422),(50,15369683096),(51,6494042137350382952583),(54,1062978719843836079),(62,1026938926030594183),(64,123314123386405015691821122),(65,117570471175457090050416663),(66,1585335794821455951),(67,3568508561317665567577734331429801237109981194),(70,292764215704494094),(71,76471494503289609018343471),(72,23689642006),(74,10552798666439797186579),(75,10552672619533012271118),(76,133606435119305),(79,1504245711217672239),(82,3874181078388394262562),(84,100065222246415),(86,806238351946498182),(87,9335142493365351112850),(88,73148166061019437283639343),(89,73148092602847702121758834),(90,8929278084498206900279),(91,133056610820111),(99,292766964349353998),(104,986407080079843475),(107,4908887855181896512511098405380122),(112,117570950840354147607437327),(126,133605495619799),(129,117660630597718),(130,1825580289944514897476308764278790),(131,193520556769359),(133,2190747854521603490332999315480610),(163,1288072927291588630),(172,91819019944070),(173,94018043199622),(174,98416089710726),(175,124804368777350),(176,14905419600110310195234),(177,92918531571846),(178,1135036308512653446),(184,16242262243),(187,1324083581899038726),(192,13490380953),(193,8670987639222433071242),(194,1090000317205160075),(197,819750800968704134),(199,1072086299601892661888882589710),(200,1026919683100868776),(203,9335106468968929001672),(204,3874140545991747928098),(207,1017922379652120710),(215,2170465435547780508135207559380998),(216,2398346971951317467150),(218,10994736881380184383498),(226,837765199746654346),(227,1053937981860438154),(234,1860102650487037974),(235,1067478468093370536),(236,139102986313901),(237,515044717463179285298995609736),(245,2398346971951317467174),(265,7121262966551994310710),(266,9335147001362890719400),(272,11289920815357093109778),(273,1139544312159592629),(277,1094498968963309715),(279,950361788171845811),(280,1089971177462849682),(285,1139544312159944886),(287,139102986346675),(290,139104060407989),(299,102266997989527),(306,139102718001230),(311,9335115476168116633800),(316,130872677099357081044443158),(324,436897547668766734),(326,129207784546474),(327,1540279456911474743),(329,1396163716999209010),(334,8929061886975671803965),(351,1026922431410167961),(362,963203791195346241407481495567),(371,15906463915),(373,121510666248348),(382,1504246261309030447),(383,1468220762355195910),(396,990912328639144093),(399,1094502817254269129),(411,990912328303599755),(414,8670996655769617359051),(415,73148646149317537614151818),(421,1026940026280878283),(426,435806883542358030672054009992),(429,436897547668545558),(435,1292586424671485966),(436,76471494503290158774157360),(438,133048558035023),(439,1504255607157899278),(445,157236001693710),(446,819750800968704143),(454,1094495670428459155),(457,133055739748507),(463,216198623455789070),(469,950344739432620054),(471,53332421566489),(473,71636972365960235046330390),(476,68916704763853643288092822),(488,125358889951436),(491,193528878342224),(497,16242262234),(499,1026942225639629000),(503,468418346074177583),(512,391843957598208014),(514,1094495119531794579),(519,1026942225773822109),(523,1139536064882999453),(524,133053457252416),(525,9335119983616638787799),(528,1094495670428213395),(529,14496899225),(534,105557411618831),(536,1531950),(537,13429788191944845393964),(545,15168037033),(550,197919140020264),(558,14362820694),(575,71032730754029767500349595),(577,130307833036971),(578,138554371571884),(585,963853889651286094),(590,139102717935797),(594,1139544311555875029),(595,16913350874),(599,9298249011818089128152),(603,16375947417),(627,14351864157160289263626),(628,129207784136843),(629,14315123789751604543522),(630,2312442300355490579888528234397714),(631,14942159955973048975366),(633,15089887040847405711394),(634,3449143),(636,252231818252861462),(637,3547439),(640,3449113),(641,3547417),(642,138546786983951),(643,3416349),(644,3383583),(648,16980418780),(649,3547423),(650,14499591230488700059682),(651,14647165183078376472610),(652,14794739135668052885538),(653,14499591248083033849922),(655,139104530137272),(658,11031603344631304355874),(661,16624574905800796888285198),(662,3481903),(663,1139536064883155144),(665,3383607),(666,15705260218),(667,3449175),(668,3547447),(672,1089951383434608754),(678,3547457),(680,14315123807345938333762),(681,14942313105852063088706),(682,436896997980028953),(683,133605831188693),(684,360331405865205774),(689,116009685147786),(693,3481935),(696,128657491673142),(697,3383639),(698,396364601467551766),(699,4612122915974116999197),(701,8560266648982343958680),(702,4612122915974116933661),(703,1139544861848600780),(705,133606435012778),(707,486445940870971471),(708,1099011914909311159),(711,102266796220470),(716,9335079442422691348680),(717,117269494144196338226946082),(720,4949509608749678336014362480140310),(722,1139540462862344379),(725,118211594076295),(728,3383631),(729,1504255607157899334),(731,133053390389264),(740,133606435135701),(741,117659959230487),(747,128657491427352),(749,139104597278893),(756,9298023790046486437952),(764,133605830647955),(765,133606435258439),(767,819735405792378934),(769,837749804301860922),(770,864771402066083904),(772,80273610948686),(780,1135036313882042570),(782,1135040712532394186),(784,1135006073687965811),(785,120960977551507),(786,864790096045736000),(787,16912072763),(791,8966176091094164095180),(792,601707171482019217629267410998),(793,133605830910133),(797,9335079442422691332250),(813,7896044216647773003834),(826,133606434980006),(875,986406529451647123),(876,292764765326065678),(877,133606435258566),(878,1094495120471548102),(879,3383599),(881,23689609230),(882,175926222979119),(886,1134992872366907451),(889,216198623455821838),(890,157233853964302),(891,837771247731761298),(892,139104596893867),(894,127557778735257),(895,139104530088114),(896,292766964349321230),(898,3514721),(899,3579082724900442931247),(900,972895730300936330),(901,436899746758737942),(902,707150362641645626),(903,16913219770),(904,1134987379708313724),(905,292764765259087886),(906,2398324455052692103190),(908,252231819058135054),(909,8412701704141543784598),(910,134154848501913),(911,16980418748),(912,16309330098),(914,119859653206080),(915,139104530219186),(916,133606502391978),(918,98416425255046),(919,139104530268376),(921,133606435258534),(922,8966135548799832473746),(923,1139539913039519931),(924,15369650290),(926,1876152),(927,3481969),(928,129206173802669),(931,990912328974688403),(933,139102985756733),(934,1139544860908855483),(936,1094495120404332698),(937,8412710711340798935190),(940,139104529875113),(941,3579082729848245289008),(942,1094495120471548054),(943,1139539913039519898),(944,1094498968963571890),(946,1585320401323089945),(948,16376332457),(949,118211594494102),(950,120410617782426),(951,157236001456153),(952,14027399334),(953,1053941280395296874),(955,1094503917638303944),(956,1094498968963571893),(958,157786428866640),(959,436897547735482382),(962,68916704768357243251392650),(963,1139539913509396685),(964,3579064711052628934726),(967,133605831123154),(969,73450582456316567458594962),(971,157236001693722),(972,118761685926023),(973,73450656243293413999018188),(976,139104530301148),(977,139104530292921),(978,133605830877365),(979,9335151499467107565724),(980,184174707966032),(981,1058466323049701515),(982,1441187618577834009),(983,1062978719844090060),(985,118761685852310),(986,134156727967954),(991,127557845835945),(995,9335147001365575245992),(996,139104530301116),(997,846853145309220565352855535686),(999,176478126571608),(1000,851282595832750218),(1001,8966104026352293486731),(1002,1058466873409495179),(1004,15168250022),(1006,1067481768171782315),(1007,1585335794821431325),(1009,118761685434503),(1011,8929215044004330766538),(1012,120960977158219),(1013,133053390454808),(1014,454634856505781752285016908601761049657410),(1015,972895730502393991),(1016,193520556802127),(1017,127558517194926),(1018,118761685704839),(1020,125358889861273),(1023,100059182391311),(1024,127557845917849),(1025,1139539913106481325),(1026,139102986395829),(1032,9335147005764158841032),(1033,9335147001365508333783),(1034,133606435135689),(1039,119311374590104),(1041,1058448728246075526),(1042,124806650757288),(1044,1099011914909573335),(1045,1094495120471548039),(1047,990912328102273181),(1048,120410617364555),(1049,124806986391724),(1050,1094495120404078731),(1051,1026919682631098536),(1053,139104530268344),(1054,8634062613231090950282),(1055,16242262202),(1056,8966144560948835467414),(1057,963872585039691799),(1058,436899746691801110),(1059,1396163716999208998),(1060,175926223011887),(1061,1441187618913443865),(1062,6442835983),(1063,355810761995763734),(1064,157235464757270),(1065,14942159963120948363279),(1068,1876184),(1074,133606434791593),(1076,157786428899407),(1078,139104530170044),(1079,6493907013966452818001),(1084,128657223270486),(1085,139104529825875),(1086,16242262141),(1088,133055269781590),(1089,1396207697464320050),(1091,1139531666568159420),(1093,14497161400),(1094,139104530292918),(1095,139104060121269),(1096,9335151504965135564988),(1099,9335147001363427688605),(1100,1860035030454779959),(1101,15704498272),(1103,138550679789622),(1104,3210026235790281293849),(1105,1098999819476074648),(1106,1288077327485755417),(1107,139102717911193),(1108,123615100237501438904983567),(1110,16241868878),(1111,15704260699),(1112,16242262094),(1113,15705260110),(1116,16242262245),(1117,3984933619667955097647),(1121,123314123386407213708361757),(1122,842270997188419627),(1126,1053944579467083944),(1127,16913416426),(1128,15704997966),(1129,436897547668766767),(1131,128655343943704),(1132,128655344189494),(1133,102258474082319),(1134,15570616391),(1135,1135009372759752872),(1137,16913416378),(1140,119859250921496),(1142,119859251167286),(1143,1288077326143430681),(1144,1094495670428688586),(1145,1089973376486047912),(1146,16241868896),(1147,15704997984),(1149,133056612008000),(1150,119859653853248),(1152,138550947733519),(1153,8929291605748087439565),(1154,118211593953303),(1155,292766964819116057),(1156,3579082724899771768857),(1157,15369420974),(1158,1441187618913452079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568132,get4 s2568132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x605a80010ca1 0x194400083d10fdd 0x617788b9016a 0x1ae205ac2cd107d) (w 0x3d447d820501ae 0x240c458833f0b4a 0x1c002883f10fa 0xf8c45c80010a5e)) (q (w 0x2d400c8197119e 0xf8c45c80010a5e 0xdbc35c40bd919e 0x1bcc2b6845f1162) (w 0x1a2430d80b7031e 0x23ec10286c90d82 0x6441f80f5058a 0x8141b68044818b))) (q (q (w 0xd3c45885a511f6 0x18ec1fb837f05f2 0x20fc43e8019018a 0xf8c45c80010a5e) (w 0x20fc16680bd119e 0x2f6165883e8003 0x20f4059c1110165 0x20fc000854107c6)) (q (w 0xe7c04182a8818b 0x14f40d686f30362 0x13ac28b829510a6 0x9ec0e482b502c2) (w 0x6ba041c25f04c2 0xa5c02f81eb00ea 0x97c04181c7052a 0x186c43e88cf04c2)))) (q (q (q (w 0x2cc36486c10d12 0x8140f383e3107e 0x150404980bd0ca2 0x2dc389405f8002) (w 0x1d1c184405f80be 0x17c0b987d90a5e 0x5c42a080c5033e 0x233c05e81e71172)) (q (w 0x17e1f1883f0002 0x20e2978337032d 0x67c227831d0fe5 0x20fc45c805f0106) (w 0x40f388cf07c6 0x20fc20c80bd02e2 0x17e0b884428003 0x641f80010861))) (q (q (w 0x20e17884a91121 0x18ea059c079031d 0x1a5205bc2f106fe 0x2d400c80bf10a2) (w 0x98c16b85430a12 0x23ec14b80bd0c9e 0x1314467883f055a 0x1f3c16b40c58002)) (q (w 0xa4c248828e81af 0xad402f877281b3 0x20fc00084c50562 0x22a416a405f919e) (w 0xdc44618551003a 0x101c28487050852 0x1d6c2a1854b0806 0x17c00c82051092))))) (q (q (q (q (w 0xa5c34386170d7a 0xadc2f982ad11f6 0x2f432788cf107e 0x131435b8001098a) (w 0x108c3b9401d8002 0x233c41f82b1056a 0x426280c50bba 0x42a00ec01d0782)) (q (w 0xb3400c88b1040a 0x11cc34386170d7a 0x7441f84e50d6e 0x17e00084c5119e) (w 0x177400b83030771 0x193c05d80bf0192 0x1c2c1b588b0818b 0x10442978393018a))) (q (q (w 0x2f408881130022 0xfec41f80f51172 0x233c1f1805f0d6e 0x6202fc001098a) (w 0x185c35e80b5007a 0x131435b83fb0d0e 0x1f7205ac8b10002 0x2ba062c295059a)) (q (w 0xfd41fb80c50156 0xf8c02f80b509ca 0x2f400e883f119e 0x741628676803b) (w 0x641f8001098a 0x75a00ec0790d29 0x133433b405f8872 0x195c08240ab8caa)))) (q (q (q (w 0x12400a81190c02 0x25406e80db0502 0x144c28182d7028a 0x15d41d685790a9a) (w 0x3c000887b0182 0x56165853507c2 0x40c057c3870dfd 0x3c00080ab002a)) (q (w 0x97416588d70a6a 0x176c227852e802b 0x127c419872f10b2 0x99c00a83c10e4e) (w 0xb2c29a800f0002 0x40c06083b2802b 0x204c22887c70afe 0xf04194852f1022))) (q (q (w 0x147c41d849f0e7a 0x235c29a800f0002 0xeca00ac0150596 0xbe421f825b0176) (w 0xf7443c852f1022 0x1cf438e83c107b6 0x147c41d8727093e 0x14d4007800104da)) (q (w 0x1aa200ac0150596 0x12fc38840b5915e 0xb1400140118022 0x2f624f84948007) (w 0x20a033c20f00cd 0xbdc05b408385ee 0x31642c84ae816f 0x14a03ec2f300f9)))))) (q (q (q (q (q (w 0x80c0634053819a 0x1e5c00b406b80d6 0x150c1e085091056 0x21ba063c2d90eb6) (w 0x47c213806900ba 0x142428387050286 0x1762a185450a96 0x154a06dc2d50285)) (q (w 0x109c1cb8313068e 0x160408e811f084a 0x36c28585090a0e 0xb5c12f81610b36) (w 0x7f40ff820100ba 0x1ac2e08035018e 0xb3400c86b70812 0x177434386bd0c2e))) (q (q (w 0x43c2f982a7120e 0x16aa01ac0f50c9e 0x50400b80bb070e 0x17600a80010f2e) (w 0x1b2a035c3d91055 0x540008677006a 0x3c08981110022 0x18400c4035894e)) (q (w 0xd425f800f059a 0x116c28286f2818f 0x1f2a06dc4bf00b2 0x11341748311062e) (w 0xa3c04086ba81bb 0x5dc1298221013a 0x123402c80db068a 0x9ec000848f01ba)))) (q (q (q (w 0x4400980f507c2 0x13d434581130222 0x143c39f850d0a6e 0x15bc29884f30192) (w 0x14542c685230a32 0x17dc16c82a50542 0x1b14253800f021e 0x150c16d82610c3e)) (q (w 0x31c25f867b0a12 0x194c02e806b002e 0x4400a8035097e 0x3d400781130222) (w 0xb6a02cc001094e 0x1642f08263018e 0x17428485430cf6 0x5401a84bf0ca6))) (q (q (w 0x3c08981110022 0x3a008c4a701ea 0x1660088035858a 0xe7a02ec89f0c9d) (w 0x141438040818a0a 0x6433d80c900c2 0x27600782c5059a 0xa540d680610101)) (q (w 0xb1400c809d052e 0x32402c800f059a 0xe7a040c01500ba 0x3c00e8701118a) (w 0x5402e80c900b2 0x19dc1028081097e 0x3c1628081097e 0x1e6a00ec00f0862))))) (q (q (q (q (w 0x1db41fa83a307a2 0x126439080350022 0x7400b84a7070e 0x1aea008c001002a) (w 0x1c9433b401d9136 0x23dc08388d0806b 0x3241d685730b02 0x9040f088cc80b3)) (q (w 0x1da422788911022 0x1641e0851f0e5e 0x127c390849906ee 0x5400088d90a6a) (w 0xac441240598022 0x120c14a4081856a 0x138c3e4802506ae 0x127c3b48081004b))) (q (q (w 0xe9c00880010e4e 0x48405c409d80b2 0x138c1ab87c88173 0x1144227808105f2) (w 0xe9c01240c7893e 0x40088059093e 0x66c13b857a804b 0x31c41d80250102)) (q (w 0x1c9c04e87210732 0x1641d380110002 0x1661b38144804b 0x4400080250dfd) (w 0x20604084e2804b 0x9400b80af0021 0x21b204ec001002a 0x9400b801101fa)))) (q (q (q (w 0x2d2057c001002a 0x3f43d08473008e 0xab401a82971166 0x5401280170032) (w 0x14d405780110002 0x4604e8535059a 0x5635d84c30cbd 0x1eba04ec3c90f11)) (q (w 0x2fc42840af890a 0xe2c116849a818f 0x1e840f0819081b7 0x1e8206ec72710da) (w 0xda206fc86d03c2 0x127c3a640e3841a 0x179c153866881cb 0x132c35f40e78dda))) (q (q (w 0x1e8425340e98d5a 0x136c3b440eb8012 0x129c15a819101d6 0x14d40048011044e) (w 0x24253886d01d2 0x175a074c00901fa 0x21b41ec82971096 0x441148571094e)) (q (w 0x153400480fd0a6a 0x3a41e081070b16 0xd205ac0b51166 0x14d425380b501ca) (w 0x11c205ac00901fa 0xb0a02fc46900be 0x39612088f304e6 0x3a631e84c90ca1))))))) (q (q (q (q (q (q (w 0x5bc0b4816d11e5 0xb3c452801881d7 0xb0a076c58b0a26 0x91402a81d3006e) (w 0x10443af846d09ca 0x4004833508f6 0x3b408340f391c6 0x1fac1e888810782)) (q (w 0x3ac16380f30ff2 0x15cc06c40ed91ea 0x98c2c585810a72 0x220447a87eb020e) (w 0x195407983d10ff2 0xc426483c101d6 0xda06cc0ed01d2 0x40048415030a))) (q (q (w 0x106c236403791c6 0xfdc1cc80550fce 0x11b207fc33b07e6 0xcd423d84e50fa2) (w 0x1fac061835a8203 0x3ac1e887f91102 0x6407680e90782 0x402076c0d90592)) (q (w 0x23d207fc41101fe 0x36416480ff01da 0x3ac47180010012 0xb2408040d9915a) (w 0x10443af80f300aa 0xcd4471847b08da 0x22b2076c0010012 0x11cc47a83fb0b0e)))) (q (q (q (w 0x904447844b09c6 0x12ac06c849d096a 0x39425c40f391c6 0x9bc254808308fa) (w 0x238c000800905f2 0xdc07680d901d6 0x1bc04585b681ff 0x113c07f406f80d2)) (q (w 0xb1c2e5835a81ff 0x1c1c32a82750cb6 0x12ec018825d0992 0x1952080c0ff01b2) (w 0xa7405841038e0e 0x132408140b18cf2 0x23d41fd80370162 0x3a448487ea8163))) (q (q (w 0x97405882c71002 0xfec07f80d90976 0x6e400c88ad11ea 0x23cc23e81d309ca) (w 0x40e471800101e6 0xdf43b8801f00fd 0x22c01485b6803f 0x77c1b5865500de)) (q (w 0x76427288f50576 0x1324471800108fa 0x40447a40298062 0xc84014806f87f6) (w 0x3b4137831b0602 0x23cc23e88ad01d6 0x2400088e301e6 0xe4403780328053))))) (q (q (q (q (w 0x111c0c58709000e 0x36400c801f0052 0x9bc17880ff006e 0x22b419d80eb01da) (w 0x23cc23e810308da 0x238c000800901e6 0x23d408d87f0803f 0x14cc2c5854305ae)) (q (w 0x324423827909f2 0x111c0b987091102 0x15b42d988f48053 0xc0444080c904f2) (w 0xb2432a802905f6 0xc426485e7003e 0x9bc07f803701b2 0xcec19780eb01da))) (q (q (w 0x11f4081846d115a 0x447180f311e6 0x7e12e80e90012 0xa632a84c90cf1) (w 0x2c427282971219 0x27a019c02911c6 0x22b4197825911ba 0x150c2d8800108da)) (q (w 0xb1c16780190066 0x40c45680ff003e 0x238c07988f308fa 0x36425d825d0002) (w 0x1a41b7401f81fe 0x642c085b103f6 0xcbc45680b10fe2 0x23d41fd800108da)))) (q (q (q (w 0x1be1b980e28067 0x23d41b4836b1159 0x53c1aa407f91c6 0x81400c81f70382) (w 0x16dc01b800100fe 0x238c01488f500de 0xce47184e50066 0x188c1fb80550229)) (q (w 0xcbc02c407f88ca 0x2fc0b188ad0c46 0x7ec033806900f6 0x23c45640678012) (w 0x1bc2db80670032 0x139403f88f511c6 0x3643df80e90002 0x6840cd825d01fe))) (q (q (w 0xdc0b380e50fd6 0x9cc01488e30012 0xca014c01f04ee 0x3fc06c84b509b2) (w 0x9cc13b819b04ba 0x59c07281a50342 0xa44718037003e 0x7e06c80ff0976)) (q (w 0x20a2014c58f0ca5 0xb0a019c52f086a 0x19438f873d04ea 0x14bc019816f02da) (w 0x198a019c49f082a 0x2232032c6ad099e 0x7c0198535058e 0x1be111888c80cf)))))) (q (q (q (q (q (w 0x19420b80670585 0x7c019853500de 0x19c37c872880cf 0x7c24f80330a6a) (w 0xe6c3da406789ba 0x19420b80670f4e 0x7c24f80330a6a 0x1cba033c2eb0067)) (q (w 0x205400f807b889e 0xeb203fc033003e 0x1d942c085730182 0xe1c3a9408f8792) (w 0x95c047845d0163 0xbbc00882f307f6 0x1fc03388f70066 0xc7c451408f803e))) (q (q (w 0x236206cc49f1076 0x14e412a84471106 0x1d94397858b063a 0xddc3a9845d089e) (w 0x36412e8257011e 0xbbc17983fb11ae 0x23dc00882170066 0x19e00f807f00ce)) (q (w 0xcc03383dd00f5 0x1e8c29a4067803e 0x7c0338415112e 0x1682033c03305e6) (w 0x23a447688fd0186 0x9ac13982c3082a 0xa5c00f849f042a 0x1fe26e888f04ba)))) (q (q (q (w 0x109432f88ef0be1 0x150c2a585090e0a 0x23e1ea845d0782 0x23c16b87a30155) (w 0x1762047c25d003e 0xaec04785cf01ae 0xf5422e807f0582 0xbcc1fd83c107ba)) (q (w 0x19c12e82970066 0x19e019801f00f6 0x19c41d83290a3d 0x1732019c01f0066) (w 0x1982033c5e10986 0x19b203dc6c50986 0x17ec00f407f86d6 0xcec3e9408f801e))) (q (q (w 0x35e31386588157 0x3c00f88151115 0x21a404b40d98066 0x130c06b80151202) (w 0xe1c1ec83ba812f 0x2ec064806708ba 0x3ec073870b120e 0xb3c16480290cf6)) (q (w 0x1c3c00f80970032 0x17dc06b801506d6 0x130c363840f0986 0x36404bc70f07f6) (w 0x210422e40e38066 0x50c1bd80bb01ea 0x6401488db108a 0x1c3c00f82c70592))))) (q (q (q (q (w 0x1fc42c585130cc6 0x512072c0d7002a 0x3dc27384ef00ee 0x3840a140eb81f2) (w 0x58427580eb0e16 0x64167802904be 0xf416b820b0412 0x39432a80e705b2)) (q (w 0x195c300836b00f6 0x162c289854d0bce 0x38606b80150fe2 0xfec0718663081e) (w 0x38e06c80330e1e 0xa204bc033012d 0x8ac10b8539049a 0x16cc0ac849b0ada))) (q (q (w 0xcec1f5830502e6 0x23c36d8733065e 0x54227842b0c3a 0xbbc007870f003e) (w 0x35c04b80d904ba 0x1b8c3b240978066 0x16206cc45d1086 0x1e6406b870d1062)) (q (w 0x7c387838707c2 0xe1c3a980bb07aa 0x541fd801f01b2 0x25c331840f0826) (w 0x36601980670e1e 0x1dc04981050e15 0x180c05d836b00e6 0x2ac3a9879901ae)))) (q (q (q (w 0xfec00f83d5070e 0x195c30083e1001e 0x103c2098117002a 0xcc38780970cc6) (w 0x1dbc024808680e7 0x162c2a685130a06 0x1174421865b0eca 0x1ec03380d900e6)) (q (w 0x5412e86570c02 0xcc07180e50caa 0x13b2024c09707f6 0x93c151820b0136) (w 0x153429c82d705b6 0x21e3f8865880ef 0x162c28980770281 0x1cc22e80c9010e))) (q (q (w 0x180403d801f091e 0x195400a825d0cd2 0xa404b83fb01ca 0x9dc46f81c904da) (w 0x38c02482710066 0x117405d80b080e7 0x21a03bc37b028a 0x1cc03b85090b02)) (q (w 0x104c024826d0052 0x198c38783fb003e 0xcc04b801501c6 0xcc04b83fb01c2) (w 0x5a40b688de8067 0x3400f404982de 0x1c3c02487f9066a 0x219400f4073801e)))))))) (q (q (q (q (q (q (q (w 0x160a03bc8df001e 0x3c19a8005038a 0x1542c140058e1e 0x188c00f800502c6) (w 0xcc007833507ee 0x1cc46f80770e1e 0x9a002c0490ff2 0x156007801f0856)) (q (w 0x3c02a842b0f49 0x16002801f0946 0x15625187a5004d 0x18bc00283a7103d) (w 0xe9c024800f003e 0x117419e88f0800b 0x1c3c019801f000a 0x126a002c049001e))) (q (q (w 0xfd439680a102be 0xe1c3cc833b0776 0x2e4078407391e2 0x274033403b8076) (w 0xcbc2d9801480ef 0x10ac00f407b81ae 0xcbc03b4087801e 0xea03bc01501ae)) (q (w 0xee02980cd04da 0x117400a836b00ed 0x7c019800500e6 0x14e387800f01ae) (w 0x14c03bc44f011d 0xbe4251815d0076 0x1e3c24a849b0e6a 0x7c0028049010e)))) (q (q (q (w 0xfd4007833b066a 0x17e201dc70f0066 0xcc1fa803b0856 0xee387800f003e) (w 0x15a429b80c10761 0x14039845d00f6 0xbe403b83770066 0xcd400f803b0706)) (q (w 0x19c387800f0092 0x604064802880a7 0x1ec2b485370762 0xe0c17c807700a6) (w 0x1174024803b06ee 0x7c019800500e6 0xee387800f066a 0x117406b836b0aa9))) (q (q (w 0x1c3c007800500e6 0x19c00a801f0066 0x11240c3815a802b 0x160c30e84e908fe) (w 0xfdc31180538856 0x3c00a82fb0076 0x5600f80330e1e 0x237c251823d092d)) (q (w 0x110c011802d01de 0x13a40c1815b057e 0x10ac006858300a6 0x14024800f003e) (w 0x1c3c31183f7002a 0x17a002c0330076 0x1d640c8400d80aa 0x144406f8011047e))))) (q (q (q (q (w 0x5600f80050066 0x9ac37b84210585 0x8fc0c8801504e6 0x21b406f85350022) (w 0x140198511003e 0xfcc2e583aa802b 0x75437f402d87ee 0x228416b82170a86)) (q (w 0x23a447688fd0186 0x9ac11d8461005a 0x21b414b825d04e6 0xf4422e87f90782) (w 0x1e8400a847b0ed2 0xcc288801f093e 0x7c0028759000a 0xb40378214805b))) (q (q (w 0x1406f8511002a 0xd7a002c01f0066 0x127c3b440158662 0xb610b8010803f) (w 0x852019c75101f9 0x147c00f88590482 0x33c302401f90da 0x37c00f403b8196)) (q (w 0x172440a82f8803f 0x5a40b688cc8093 0x242c4806480a7 0xe601c83b680ab) (w 0x112018c2cd0061 0xdac01e83fb0812 0x1ae436086890c36 0x18e40018679040a)))) (q (q (q (w 0x1fa41b740458d2e 0x2cc01e856d07f6 0xdc087869700f2 0x186c00480450bea) (w 0x81435c86c10d12 0xe31c80030cf2 0xcbc1fd87a906bd 0xfca01bc3f907ea)) (q (w 0x1424197858107ae 0xdc07a81430ab2 0xe0188002806f 0x1d8400140318cea) (w 0x211c0c981ee808b 0x14b428684f502ea 0x1bfc00140678a1e 0x1de07e87a080df))) (q (q (w 0x127203dc88d0005 0x12fc2f0408787a2 0x12fc34a408f8bba 0x54c29540938d32) (w 0xa04bc15502ae 0xe1c001409b8e52 0x2ae24c8002813b 0x8c2058c42b0005)) (q (w 0x127c00140b9891e 0x30e1c080028183 0xa066c3830005 0x1e8400140d78942) (w 0x386252800281b3 0xa071c6db0005 0x26400140e58aae 0x39e36e80028133)))))) (q (q (q (q (q (w 0xa075c48f0fcd 0x1e4c00140ed880a 0x3c63bc800281df 0xa013c0270005) (w 0x18c400140f38c66 0x31624780c481ef 0xa07cc7770005 0x20a400140fb9056)) (q (w 0x3fe3e4800281fb 0xa080c8350005 0x21b400141039082 0x42e1c680028213) (w 0xa086c48f11c5 0x23c400141158bf2 0x4663cd8002822f 0xa05ec0bd0005))) (q (q (w 0x123c004411b8e5e 0x624780008013 0x102035c06b0005 0x1c840014041891e) (w 0x47e3c78002823b 0xa06fc0df0005 0x1cc0014121842a 0xce019800280e7)) (q (w 0x3a206ec0dd0005 0x36c00140e9891e 0x36006800281b7 0xa024c0490005) (w 0x1d74001401f803e 0x16e247805a8247 0x1922001c0770005 0x294244407786d6)))) (q (q (q (w 0xdac3c440a58916 0x2439b8000824b 0x4a60838642824f 0x4a2095c2c501d1) (w 0x814218412d8782 0xb643a5848a825f 0x18fc321836b025e 0x132439f863d058a)) (q (w 0x4b42c585850a9a 0x1044075412d87f6 0x2ca075c2f5066a 0x190c1668019040a) (w 0x3a432085fd0c96 0x4ac31f84250b16 0x2ce324812d0782 0x2ce05984bd0ca5))) (q (q (w 0x3a645283c90ef9 0x40a062c44f0189 0x3bc02281150146 0x3be04e80bc8147) (w 0x3bc32980910fbd 0xc641fa85e501ea 0xf0404e83bf0176 0x193405180e70c92)) (q (w 0x1db41e881188123 0x53a077c64d013a 0x2a4044808b0426 0x2ec03483bf0046) (w 0x160428481410286 0x3ec03583c1084a 0x107c07b835106b2 0x3bc07a810f0226))))) (q (q (q (q (w 0x193405180f1013a 0x192405e80e507f6 0x4943244023813a 0x3dc07d83c10c86) (w 0x244197811305f6 0x28c011811707ea 0x16aa011c09d0c9a 0x1604094406b813a)) (q (w 0x2ec0a085090c92 0x3d407d83c100d6 0x2362035c09d07ea 0xc741d082f9066a) (w 0x29c1df81230156 0x1ac2ff810b0142 0x193408b83f500ae 0x2414385406b813a))) (q (q (w 0xa4076811302be 0x14bc1f3803301ea 0xdac1fd8023013a 0x190c326806b0c92) (w 0x2c4011402987aa 0xc04297805c8047 0x1ac326802901ce 0x124c34840238046)) (q (w 0xce0e681b48053 0x15621d843500a9 0x10d431080fd01f1 0x5a421b843b05e6) (w 0xf2035c16d02de 0x1854217851107f6 0x10d403680190d0a 0x5bc0b486250872)))) (q (q (q (w 0x1ac35a869302da 0x1b4485403d800a 0x10d401e806500aa 0x8143ad403d8872) (w 0xf0416683fb0032 0x3fc08d80d9052e 0x5a43128439086e 0x14c00086b502da)) (q (w 0x1afc25f86c702de 0x8bc39c403d807a 0x1fc2029c16f023a 0x1324029405587f6) (w 0xf41628663058e 0x56c0af8470807b 0x19601e82f880a7 0x14ba035c03d0695))) (q (q (w 0xf43c2406d807a 0x22e01e83d08113 0x1c6a048c03d0ff1 0xf42cc40a1807a) (w 0x2a601e87528147 0x20da055c03d0205 0xf408c40bd807a 0x3be01e812081db)) (q (w 0x12206ec03d01b9 0xf40434049807a 0x21e04f867c807b 0x21a04fc2cb0c81) (w 0x152417282e30ad6 0x21a078c20505b6 0x21e2d882e505c6 0x1234341836b0cf9))))))) (q (q (q (q (q (q (w 0x19f207bc6fd0896 0x3dc33f80c900c6 0x3c43d6825d0ba2 0x150c10282e505c6) (w 0x19ac31480870b2e 0x12031c005058a 0x1404f8063059a 0x21e066811e80c7)) (q (w 0x27e2e9876f0d19 0x15742b582ff0fd9 0xf2c37a851b0a1e 0xd0435d836b079a) (w 0x1b141d384c5098e 0x18c02084bd0d32 0x3c62278064819b 0x111c00c8079019a))) (q (q (w 0x158c32982cd019e 0xc1c3fa87e306fe 0x2438880130f32 0x12f41e08699021a) (w 0x1d0402d82948027 0x434165848502d6 0x1f54000846d06ae 0x44c19d805b8f56)) (q (w 0x43400480130386 0x242435d40138002 0x32c02082cd0032 0x34405083fb0ca6) (w 0x4c08887470712 0x12f408680090d32 0xcd403240138782 0x346165810c819b)))) (q (q (q (w 0x1aea07bc2cd0219 0xcbc00980790512 0x3dc00c84bd0d32 0x4089805a81ef) (w 0x16e004810d01ee 0x31600480c507ed 0x43416287ad0cf5 0x14242a184bd0ca6)) (q (w 0x6406280f5028e 0x10434c80bb059a 0x194181807d077a 0x16c388879906fe) (w 0x3dc36b84bd01a2 0x16e0458009021a 0x1dfc03ec0790861 0x1a6407a86bb06d6))) (q (q (w 0x12f4009835707ee 0x43407b800108da 0x1aea02dc05b0012 0x6400980bb06b6) (w 0x16c000810d037e 0x1b5c0ad87e3097a 0x408681c30012 0x31625e869900b6)) (q (w 0x152c38281070d31 0x4c162867b0f5a 0x6fc00c80d10ca6 0x12f435d8001021a) (w 0x16c06283d90082 0xcbc00988d28083 0x43402d81bf0032 0x12f400080410d32))))) (q (q (q (q (w 0x2a2009c4bd0d76 0x221c032404187d6 0xeec050876b0516 0x2419a808a80b7) (w 0x1e430440a18002 0x2841de83030153 0x643a3805b0112 0x1400982cd0082)) (q (w 0x1060008009066a 0x16e0ed82c5029d 0x76a044c0690096 0x22c3f140a1829e) (w 0x1400480130e6e 0xb3400c80a90002 0x2400280410dae 0x14e36b80528083))) (q (q (w 0x76a03ec07d0c11 0x53c1db806b0656 0x6402582c50602 0x2dc166841500da) (w 0x4443a383890196 0x24029833500fa 0x10403480130002 0x8fc05c4053800a)) (q (w 0xac3b8837480d7 0x43c02d804100a6 0x1a416680190096 0x14c0208021019e) (w 0xcd4236405b8012 0x1f6000800908f6 0x16e148801300b6 0xac01087710141)))) (q (q (q (w 0xb3400c804b019e 0x2dc03280690082 0x24000805b0ebe 0x4c15b82c500a6) (w 0xb9c03582948097 0x1c1fb804b09ca 0x2402d804101a6 0x222003c0530026)) (q (w 0x33c01580210ee2 0x19402082cd0032 0x402d875f016e 0x24003841500a6) (w 0xf2003c0050026 0xb2c14a80b90472 0x1f5403e846d09ba 0xcec00281c30226))) (q (q (w 0x400480070016 0x28c00740078026 0xc1c0ae811300ae 0x2ac3b583bf014e) (w 0x2e05a8011013a 0x2c409187870091 0x19402487b2801f 0x6423d80028033)) (q (w 0x2c05880e1001e 0x62425880268007 0x1f8c18380e30062 0x30c1dd400f8162) (w 0x11200cc0490032 0x8608080ab015a 0xc38780db1045 0x3c00c828d0042)))))) (q (q (q (q (q (w 0xc1c01840038162 0x412007c00f0056 0x18c0c7401980c6 0xae412805e8043) (w 0x662018c36b006d 0xb6c0838235062e 0xf62a1858105b2 0x229a017c0b1005d)) (q (w 0xc04032404187b2 0x2e001800a808b 0x14d201bc079006d 0xdac01b4049858a) (w 0x46c227806c806f 0x12401a401f803e 0x5540a981f0806b 0xdac01e848c8093))) (q (q (w 0x192025c597007b 0x12401040538952 0xdfc022404989f6 0xba022c3bb077a) (w 0x14c25c402f83ce 0x14e04884bb089e 0x237202bc4730149 0x15406c405b82e6)) (q (w 0x11c2a584730e0a 0x11cc45d40479092 0xa5c08480ff07f6 0x16c1b04047808e) (w 0x9ec002405583de 0x17e162800480b7 0x12031c2b10009 0x70c0024069837a)))) (q (q (q (w 0x1b6087800480d7 0x1203ec2cb0009 0x1f540024089856a 0x28e39b80048143) (w 0x12053c8030009 0x3cc00240a9900a 0x6602d8018815b 0x1205bc82f0009)) (q (w 0x20400240b98862 0x30e06d80048103 0x12019c05b0065 0xfec05b4005824e) (w 0x2ec38c405b865e 0x143c39f848c818b 0x13c02685588197 0x7342928032809b))) (q (q (w 0x1b7c2d880548067 0x1b941f785430896 0x1ac236404f840a 0x28c00440558676) (w 0x15623e805480d7 0x72c029804b0bb1 0x21243d6839f04ba 0x14242a182050dca)) (q (w 0x11405d8145012e 0x24002808b04ca 0x2e2025c0b900be 0xf42ec40a3840a) (w 0x9740e580530ba6 0x10c16d82d9073e 0x1cfc2a180eb0146 0x25c28785090012))))) (q (q (q (q (w 0x12c00b80c906f6 0x1892025c0b90002 0x104211803b00aa 0x17c339403b80be) (w 0x1c2422984468083 0x284053802b00ca 0xcbc1bf83b50152 0x242402c803107f6)) (q (w 0x2ec01d85cf0082 0x24002808b008a 0xaa002c05f0172 0x173c05480a70846) (w 0x3a41fd83c1065e 0x1fc422835b00b2 0x1400b80c90082 0x402f804b0cda))) (q (q (w 0x124444c40058172 0x174c3d687150a86 0x5c1e080910192 0x24003826501d6) (w 0x2e40028079085a 0x3c2002c00100be 0x97414b84bb0106 0x1922003c6d90e02)) (q (w 0xe7c28481cb007a 0x842cf88510e02 0x2e432585fd040a 0xbec03b82fc8057) (w 0x2cc01580bb077a 0x18fc10280210ada 0x2e432585fd00be 0x97403b804e8043)))) (q (q (q (w 0x1ac00385cb00a6 0x2cc10280210012 0x2e4321805f0c7e 0x1400080b90ffe) (w 0x12f402f867a800b 0x10cc1a2804c800f 0x145c05285930066 0x21240f6825f0396)) (q (w 0x1b1434c80610dca 0x12f439f852d0a86 0x25c287850900ce 0x2616980c906f6) (w 0x1c0048013002d 0x1e00280b908ae 0x2e403c84bd0d31 0x60008005000e))) (q (q (w 0xcbc1fd80b70bc9 0x15b41b787f10812 0x12432986490b16 0x1e31f864b040a) (w 0x1c32380850c91 0x18fc10280490b16 0x190c02f86530c96 0x405c87ff0172)) (q (w 0x6a000c07d000a 0x1f403d400580c6 0x30c06a40078002 0xe00780b10006) (w 0x19b42e7807f01d1 0x15dc00c40098ce6 0x1a641d7809f012a 0x140430385d30052))))))))) (q (q (q (q (q (w 0x1d403c884d0a12 0x1b642a1854700e2 0x172c00b82050dca 0x1cfc02b809a8027) (w 0x54c0d681cb046a 0x213c1cf87010a1e 0x814000807910a2 0x98c32140198172)) (q (w 0x2400980190ba6 0x172c00b80070172 0x332001c0010006 0xfc017800d089e) (w 0xe03e8002800f 0xbec1e080e70ce1 0x1fc17e8429002a 0x10b400186770002))) (q (q (w 0x14242c0850f0ad6 0x173c336863f018e 0x2400b40138172 0x2605c86730026) (w 0x11c2ec80430c91 0x2e403c8001040a 0x85c06280228027 0x2e00880b50016)) (q (w 0x190c05f802d0e29 0x4e05c80130ba6 0x4a00ac08101b9 0x2a009c0090006) (w 0x1e402e808f04c6 0xc04980010172 0x232005c0130012 0x174012808f042e)))) (q (q (q (w 0x5c05c809300f2 0x2400180130016 0x114407c400380fa 0x1a405780bd05de) (w 0xa004c0b1015a 0xd3430c400380be 0xc1ec807301da 0x1c00080b1010e)) (q (w 0x1f405c807b010e 0x2112003c0010162 0x1a62005c66d0bd2 0xd6c10285eb0afa) (w 0x72c0cc400b8016 0x59419c800c8027 0x3c061842300ca 0x2c400183d90132))) (q (q (w 0x3c4017400d8002 0x2e4004803f051a 0x2c401380d7001a 0x1f4003800100f6) (w 0x12dc2088014800f 0x1400f80c10122 0x19ea004c0030002 0x1c33b8009097e)) (q (w 0x3240558016801b 0xdc05c400f8176 0x24000809d0126 0x32c12f8012802b) (w 0x25c2008701073e 0xf1c03c836b10a2 0x85c064800b0126 0x2405c82050022))))) (q (q (q (w 0x2400e8015002e 0x211402d80588017 0x2405c809300f2 0x1b40078009003a) (w 0x1c006800b0002 0x2c004805c8017 0x14401a4009800e 0x5c10b82930a66)) (q (w 0x3941cd803900de 0x46c12e844f00ca 0x3fc1ab809100a6 0x12dc07780df0112) (w 0x400180050182 0x2400384a70172 0x402386428007 0x22ec32140018172))) (q (w 0x432983fd08ea 0x1c32786470c7e 0x2400186490172 0x5f00fa) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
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
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568132 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1187,Z2341,Z3985⟩,⟨(R Z378 u16 16),(R u61 Z1457 61),Z2799,Z4083⟩,⟨(R u15 Z632 15),(R u115 Z1780 115),Z3434,(R u15 Z632 15)⟩,⟨(R u115 Z952 115),Z2093,Z3758,(R u115 Z952 115)⟩⟩,⟨⟨(R u65 Z116 65),Z1260,Z2446,Z4016⟩,⟨(R u65 Z443 65),Z1512,(R u124 Z2994 124),Z4117⟩,⟨Z698,(R u98 Z1829 98),Z3498,Z698⟩,⟨(R u82 Z1007 82),(R u98 Z2157 98),Z3854,(R u82 Z1007 82)⟩⟩,⟨⟨Z185,(R u82 Z1325 82),(R (R (R u115 Z2641 115) u119 119) u123 123),Z4036⟩,⟨(R u15 Z519 15),Z1546,(R u63 (R u61 Z3127 61) 63),Z4147⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1905,Z3613,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1065,Z2223,Z3913,Z1065⟩⟩,⟨⟨Z287,Z1399,Z2732,Z4057⟩,⟨Z595,(R Z1658 u128 128),(R (R Z3225 u125 125) u128 128),Z595⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1983 u47 47) u55 55),Z3661,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1120 82),Z2276,Z3939,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 Z1197 56),Z2345,(R Z3994 u103 103)⟩,⟨Z401,(R u95 Z1474 95),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4097⟩,⟨Z651,(R (R Z1794 u97 97) u103 103),Z3460,Z651⟩,⟨(R u115 Z963 115),Z2103,Z3763,(R u115 Z963 115)⟩⟩,⟨⟨(R u65 Z127 65),Z1274,(R (R (R Z2460 u16 16) u47 47) u64 64),Z4020⟩,⟨(R u65 Z450 65),Z1525,(R u124 Z3003 124),(R Z4124 u112 112)⟩,⟨Z703,(R u98 Z1839 98),Z3536,Z703⟩,⟨(R u82 Z1012 82),(R (R Z2191 u47 47) u59 59),Z3869,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1341,(R (R (R u115 Z2646 115) u119 119) u123 123),(R Z4041 u112 112)⟩,⟨(R u15 Z531 15),(R u127 (R u95 Z1588 95) 127),(R u63 (R u61 Z3137 61) 63),Z4159⟩,⟨Z814,(R u34 Z1922 34),Z3617,Z814⟩,⟨Z1076,Z2230,Z3922,Z1076⟩⟩,⟨⟨Z300,Z1428,(R (R Z2747 u119 119) u125 125),Z4064⟩,⟨Z609,(R u34 Z1720 34),Z3318,Z609⟩,⟨(R u82 Z909 82),(R u56 Z2017 56),Z3683,(R u82 Z909 82)⟩,⟨Z1135,(R u61 Z2296 61),Z3946,Z1135⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1222,Z2363,Z3998⟩,⟨Z405,(R u95 Z1487 95),(R u61 Z2931 61),(R (R Z4105 u103 103) u112 112)⟩,⟨Z663,(R u34 Z1802 34),Z3465,Z663⟩,⟨(R u18 Z973 18),(R Z2114 u97 97),Z3800,(R u18 Z973 18)⟩⟩,⟨⟨Z139,Z1285,(R u34 (R u18 Z2557 18) 34),(R Z4025 u112 112)⟩,⟨Z497,Z1533,(R u124 Z3111 124),Z4130⟩,⟨Z709,Z1866,Z3559,Z709⟩,⟨Z1039,(R (R Z2196 u47 47) u59 59),Z3881,Z1039⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1366 u31 31) u59 59),(R u124 (R u115 Z2682 115) 124),Z4047⟩,⟨Z554,(R u95 (R Z1600 u79 79) 95),(R u61 Z3149 61),Z554⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1942 98),Z3632,(R (R Z828 u79 79) u112 112)⟩,⟨(R u18 Z1094 18),(R u124 Z2252 124),Z3926,(R u18 Z1094 18)⟩⟩,⟨⟨(R u15 Z314 15),(R u124 Z1436 124),(R (R Z2752 u119 119) u125 125),Z4069⟩,⟨Z616,(R u98 Z1736 98),Z3327,Z616⟩,⟨(R u82 (R Z916 u66 66) 82),(R u56 Z2028 56),Z3706,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2320,(R Z3952 u112 112),(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1236,Z2375,Z4008⟩,⟨(R u1 Z421 1),Z1501,(R (R Z2961 u123 123) u125 125),(R Z4113 u103 103)⟩,⟨Z677,(R u34 Z1814 34),Z3491,Z677⟩,⟨(R u18 Z985 18),(R u98 Z2145 98),Z3829,(R u18 Z985 18)⟩⟩,⟨⟨Z175,(R u82 Z1316 82),(R u98 (R u82 Z2586 82) 98),Z4031⟩,⟨(R Z510 u66 66),Z1539,(R (R u124 (R Z3120 u123 123) 124) u128 128),(R Z4138 u112 112)⟩,⟨Z720,Z1888,Z3579,Z720⟩,⟨Z1053,(R Z2218 u111 111),Z3903,Z1053⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1372 95),(R u61 Z2708 61),(R Z4053 u103 103)⟩,⟨Z565,(R (R (R Z1630 u16 16) u31 31) u64 64),Z3220,Z565⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1949 98),Z3639,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1113 82),(R u124 Z2259 124),(R Z3931 u112 112),(R u82 Z1113 82)⟩⟩,⟨⟨(R u15 Z320 15),Z1441,Z2778,Z4076⟩,⟨(R u15 Z620 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3337,(R u15 Z620 15)⟩,⟨(R Z941 u51 51),Z2065,Z3724,(R Z941 u51 51)⟩,⟨(R u95 Z1172 95),(R (R Z2328 u111 111) u125 125),Z3981,(R u95 Z1172 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1190,Z2342,Z3986⟩,⟨Z380,(R u61 Z1466 61),(R Z2802 u120 120),(R Z4085 u112 112)⟩,⟨(R u15 Z634 15),Z1781,Z3439,(R u15 Z634 15)⟩,⟨(R u115 Z953 115),Z2096,Z3759,(R u115 Z953 115)⟩⟩,⟨⟨(R u65 Z118 65),Z1265,(R (R Z2456 u47 47) u64 64),Z4017⟩,⟨(R u65 Z446 65),Z1513,(R u124 Z2995 124),Z4119⟩,⟨Z699,(R u98 Z1836 98),Z3500,Z699⟩,⟨(R u82 Z1009 82),(R u98 Z2160 98),Z3861,(R u82 Z1009 82)⟩⟩,⟨⟨Z186,(R u82 Z1329 82),(R (R (R u115 Z2642 115) u119 119) u123 123),(R Z4038 u103 103)⟩,⟨Z522,Z1547,(R u63 (R u61 Z3128 61) 63),Z4148⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u34 Z1910 34),Z3614,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1069,Z2224,Z3915,Z1069⟩⟩,⟨⟨Z288,Z1400,Z2733,Z4058⟩,⟨Z598,(R u34 (R u1 Z1663 1) 34),(R (R Z3226 u125 125) u128 128),Z598⟩,⟨(R u82 Z901 82),(R (R Z1984 u47 47) u55 55),Z3665,(R u82 Z901 82)⟩,⟨(R u82 Z1121 82),(R u61 Z2282 61),Z3943,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u56 Z1200 56),Z2354,Z3995⟩,⟨Z402,(R u95 Z1476 95),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4101⟩,⟨Z652,Z1799,Z3462,Z652⟩,⟨Z964,Z2106,Z3764,Z964⟩⟩,⟨⟨(R u65 Z128 65),Z1277,(R u115 Z2525 115),(R Z4022 u103 103)⟩,⟨(R u65 Z452 65),Z1529,(R u124 Z3004 124),Z4125⟩,⟨Z704,(R u98 Z1840 98),Z3539,Z704⟩,⟨Z1021,(R Z2192 u47 47),Z3872,Z1021⟩⟩,⟨⟨(R u1 Z207 1),Z1349,Z2647,Z4042⟩,⟨Z542,(R u127 (R u95 Z1592 95) 127),(R u63 (R u61 Z3138 61) 63),Z4161⟩,⟨Z817,(R u98 Z1932 98),Z3618,Z817⟩,⟨(R u18 Z1081 18),Z2236,Z3923,(R u18 Z1081 18)⟩⟩,⟨⟨(R u15 Z308 15),(R u124 Z1429 124),(R (R Z2748 u119 119) u125 125),Z4065⟩,⟨Z612,(R u34 Z1723 34),Z3321,Z612⟩,⟨(R u82 Z910 82),(R u56 Z2019 56),Z3684,(R u82 Z910 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2307,(R Z3949 u103 103),(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,Z1225,Z2364,(R Z4000 u112 112)⟩,⟨Z406,Z1490,Z2948,(R Z4107 u103 103)⟩,⟨Z664,(R u34 Z1810 34),Z3467,Z664⟩,⟨(R u18 Z981 18),(R Z2115 u97 97),Z3813,(R u18 Z981 18)⟩⟩,⟨⟨(R Z165 u2 2),Z1286,(R u34 (R u18 Z2560 18) 34),Z4026⟩,⟨Z498,Z1534,(R u124 Z3113 124),Z4132⟩,⟨Z711,Z1877,Z3572,Z711⟩,⟨Z1046,Z2198,Z3900,Z1046⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1367 u31 31) u59 59),(R u115 Z2683 115),Z4049⟩,⟨Z558,Z1606,Z3177,Z558⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),Z3633,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1107 82),Z2253,(R Z3928 u103 103),(R u82 Z1107 82)⟩⟩,⟨⟨(R u15 Z315 15),(R u124 Z1438 124),Z2753,(R Z4070 u112 112)⟩,⟨Z617,(R u98 Z1737 98),Z3328,Z617⟩,⟨Z917,(R u56 Z2031 56),Z3716,Z917⟩,⟨(R u95 Z1157 95),(R (R Z2323 u111 111) u125 125),Z3956,(R u95 Z1157 95)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1239,(R Z2376 u112 112),Z4011⟩,⟨(R u1 Z423 1),Z1502,(R (R Z2964 u123 123) u125 125),Z4114⟩,⟨Z681,(R u98 Z1826 98),Z3493,Z681⟩,⟨(R u82 Z998 82),(R u98 Z2148 98),Z3830,(R u82 Z998 82)⟩⟩,⟨⟨Z176,(R u82 Z1319 82),(R u98 (R u82 Z2587 82) 98),Z4033⟩,⟨Z512,Z1541,(R (R u124 (R Z3122 u123 123) 124) u128 128),(R Z4140 u112 112)⟩,⟨Z721,Z1898,Z3589,Z721⟩,⟨Z1057,(R (R Z2219 u111 111) u123 123),(R Z3906 u103 103),Z1057⟩⟩,⟨⟨Z244,(R Z1391 u123 123),(R u61 Z2709 61),Z4054⟩,⟨(R Z588 u16 16),(R (R (R Z1631 u16 16) u31 31) u64 64),Z3221,(R Z588 u16 16)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1950 98),Z3641,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1114 82),(R u124 Z2265 124),Z3933,(R u82 Z1114 82)⟩⟩,⟨⟨Z329,Z1447,Z2787,Z4078⟩,⟨(R u15 Z621 15),Z1746,Z3339,(R u15 Z621 15)⟩,⟨Z948,Z2068,Z3726,Z948⟩,⟨(R Z1178 u119 119),Z2329,Z3982,(R Z1178 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u56 Z1191 56),Z2343,Z3988⟩,⟨Z383,(R u61 Z1467 61),(R Z2805 u120 120),Z4088⟩,⟨Z643,(R u115 Z1782 115),Z3445,Z643⟩,⟨(R u115 Z961 115),Z2097,Z3761,(R u115 Z961 115)⟩⟩,⟨⟨(R u65 Z125 65),Z1267,(R (R (R Z2458 u16 16) u47 47) u64 64),Z4018⟩,⟨(R u65 Z447 65),Z1514,Z2997,Z4121⟩,⟨Z700,(R u98 Z1837 98),Z3517,Z700⟩,⟨(R u82 Z1010 82),Z2166,Z3866,(R u82 Z1010 82)⟩⟩,⟨⟨Z187,(R u82 Z1332 82),(R (R u115 Z2644 115) u123 123),Z4039⟩,⟨(R u15 Z524 15),(R u127 (R u95 Z1583 95) 127),(R u63 (R u61 Z3135 61) 63),Z4151⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u34 Z1917 34),Z3615,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1070,Z2227,Z3917,Z1070⟩⟩,⟨⟨(R Z296 u66 66),(R u124 Z1424 124),Z2736,Z4060⟩,⟨Z599,(R u34 (R u1 Z1666 1) 34),(R (R Z3227 u125 125) u128 128),Z599⟩,⟨(R u82 Z902 82),Z2011,Z3670,(R u82 Z902 82)⟩,⟨Z1126,(R u61 Z2286 61),Z3944,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u56 Z1202 56),Z2361,Z3996⟩,⟨Z403,Z1478,(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z4103 u103 103)⟩,⟨Z653,(R u34 Z1800 34),Z3463,Z653⟩,⟨Z970,Z2109,Z3794,Z970⟩⟩,⟨⟨(R u65 Z129 65),Z1280,(R Z2539 u97 97),Z4023⟩,⟨Z455,Z1530,Z3010,Z4126⟩,⟨Z705,Z1850,Z3540,Z705⟩,⟨Z1023,(R (R Z2193 u47 47) u59 59),Z3874,Z1023⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1363 u31 31) u59 59),(R (R Z2671 u51 51) u60 60),Z4043⟩,⟨Z546,(R u127 (R u95 Z1594 95) 127),(R u63 (R u61 Z3139 61) 63),Z4166⟩,⟨Z820,(R u98 Z1936 98),Z3619,Z820⟩,⟨(R u18 Z1083 18),Z2241,Z3924,(R u18 Z1083 18)⟩⟩,⟨⟨(R u15 Z309 15),(R u124 Z1430 124),(R (R Z2750 u119 119) u125 125),(R Z4067 u103 103)⟩,⟨Z613,(R u34 (R Z1729 u2 2) 34),Z3324,Z613⟩,⟨(R u82 Z912 82),Z2020,Z3688,(R u82 Z912 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2309,Z3950,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1230 u120 120),Z2365,Z4002⟩,⟨(R u1 Z411 1),(R Z1498 u125 125),(R (R Z2959 u123 123) u125 125),(R Z4109 u103 103)⟩,⟨(R Z665 u79 79),(R u34 Z1811 34),Z3488,(R Z665 u79 79)⟩,⟨(R u18 Z982 18),(R u34 Z2128 34),Z3823,(R u18 Z982 18)⟩⟩,⟨⟨Z172,(R u18 Z1299 18),(R u98 (R u82 Z2577 82) 98),Z4027⟩,⟨Z504,Z1535,(R (R u124 (R Z3118 u123 123) 124) u128 128),(R Z4134 u112 112)⟩,⟨Z718,Z1886,Z3575,Z718⟩,⟨Z1048,Z2211,Z3901,Z1048⟩⟩,⟨⟨(R u65 Z237 65),(R u95 Z1368 95),(R u124 Z2693 124),Z4050⟩,⟨(R Z559 u79 79),(R (R Z1628 u31 31) u64 64),(R u61 Z3185 61),(R Z559 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1944 98),Z3635,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1108 82),(R u124 Z2257 124),Z3929,(R u82 Z1108 82)⟩⟩,⟨⟨(R u15 Z317 15),(R u124 Z1439 124),(R u56 Z2755 56),Z4072⟩,⟨Z618,(R u98 Z1739 98),Z3333,Z618⟩,⟨Z922,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3719,Z922⟩,⟨(R u95 Z1166 95),(R (R Z2325 u111 111) u125 125),Z3958,(R u95 Z1166 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1247,(R Z2377 u112 112),Z4012⟩,⟨(R u1 Z426 1),Z1503,Z2965,(R Z4115 u112 112)⟩,⟨(R Z694 u16 16),(R u98 Z1827 98),Z3495,(R Z694 u16 16)⟩,⟨(R u82 Z999 82),(R u98 Z2151 98),Z3831,(R u82 Z999 82)⟩⟩,⟨⟨Z177,(R u82 Z1322 82),(R u115 Z2623 115),Z4034⟩,⟨(R u15 Z513 15),Z1542,(R u63 (R u61 Z3125 61) 63),Z4143⟩,⟨Z722,(R (R Z1900 u97 97) u103 103),Z3601,Z722⟩,⟨Z1058,(R (R Z2221 u111 111) u123 123),Z3907,Z1058⟩⟩,⟨⟨Z247,Z1394,Z2710,Z4055⟩,⟨(R Z590 u16 16),(R u95 Z1633 95),Z3223,(R Z590 u16 16)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1979 u47 47) u55 55),Z3644,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1115 82),(R u124 Z2269 124),Z3935,(R u82 Z1115 82)⟩⟩,⟨⟨Z332,(R u61 Z1454 61),Z2788,(R Z4079 u103 103)⟩,⟨(R u15 Z622 15),Z1764,Z3351,(R u15 Z622 15)⟩,⟨Z949,Z2089,Z3745,Z949⟩,⟨Z1182,Z2332,Z3983,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u56 Z1192 56),Z2344,(R Z3993 u103 103)⟩,⟨Z400,(R Z1468 u31 31),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4093⟩,⟨Z650,(R u115 Z1792 115),Z3452,Z650⟩,⟨(R u115 Z962 115),Z2102,Z3762,(R u115 Z962 115)⟩⟩,⟨⟨(R u65 Z126 65),Z1268,(R (R (R Z2459 u16 16) u47 47) u64 64),Z4019⟩,⟨(R u65 Z449 65),Z1516,Z2998,Z4123⟩,⟨Z702,(R u98 Z1838 98),Z3524,Z702⟩,⟨(R u82 Z1011 82),Z2170,Z3868,(R u82 Z1011 82)⟩⟩,⟨⟨Z194,Z1337,(R (R (R u115 Z2645 115) u119 119) u123 123),Z4040⟩,⟨(R u15 Z529 15),(R u127 (R u95 Z1586 95) 127),(R u63 (R u61 Z3136 61) 63),Z4152⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1918 34),Z3616,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1072,Z2228,Z3921,Z1072⟩⟩,⟨⟨(R Z298 u66 66),(R u124 Z1427 124),Z2745,Z4062⟩,⟨Z608,(R u34 (R u1 Z1668 1) 34),Z3317,Z608⟩,⟨(R u82 Z906 82),(R u56 Z2014 56),Z3680,(R u82 Z906 82)⟩,⟨Z1129,(R u61 Z2295 61),Z3945,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1214,Z2362,Z3997⟩,⟨Z404,(R u95 Z1484 95),Z2912,(R Z4104 u103 103)⟩,⟨Z654,(R u34 Z1801 34),Z3464,Z654⟩,⟨(R u18 Z972 18),(R Z2112 u97 97),Z3799,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1282,Z2541,Z4024⟩,⟨Z486,Z1532,Z3016,Z4128⟩,⟨Z706,Z1852,Z3543,Z706⟩,⟨Z1027,(R (R Z2195 u47 47) u59 59),Z3875,Z1027⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1364 u31 31) u59 59),(R u124 (R u115 Z2681 115) 124),Z4045⟩,⟨Z547,(R u127 (R u95 Z1597 95) 127),(R u63 (R u61 Z3140 61) 63),Z547⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1937 98),Z3620,(R (R Z826 u79 79) u112 112)⟩,⟨(R u18 Z1087 18),(R Z2247 u60 60),Z3925,(R u18 Z1087 18)⟩⟩,⟨⟨Z310,(R u124 Z1433 124),(R Z2751 u125 125),Z4068⟩,⟨Z615,(R u98 Z1735 98),Z3325,Z615⟩,⟨(R u82 Z914 82),(R u56 Z2021 56),Z3703,(R u82 Z914 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2311,Z3951,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1235,Z2374,Z4007⟩,⟨(R u1 Z417 1),Z1500,(R (R Z2960 u123 123) u125 125),(R Z4111 u103 103)⟩,⟨Z671,(R u34 Z1813 34),Z3489,Z671⟩,⟨(R u18 Z983 18),(R u34 Z2132 34),Z3826,(R u18 Z983 18)⟩⟩,⟨⟨Z173,(R u18 Z1305 18),(R u98 (R u82 Z2583 82) 98),Z4029⟩,⟨(R Z509 u66 66),Z1536,(R (R u124 (R Z3119 u123 123) 124) u128 128),(R Z4136 u112 112)⟩,⟨Z719,Z1887,Z3578,Z719⟩,⟨Z1051,(R (R Z2217 u111 111) u123 123),Z3902,Z1051⟩⟩,⟨⟨(R u65 Z238 65),Z1370,Z2700,Z4051⟩,⟨(R Z564 u79 79),(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z3203 u64 64),(R Z564 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),Z3637,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1109 82),Z2258,Z3930,(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 Z318 15),(R u124 Z1440 124),(R u56 Z2767 56),Z4074⟩,⟨(R u15 Z619 15),(R u98 Z1742 98),Z3335,(R u15 Z619 15)⟩,⟨(R Z940 u51 51),Z2064,Z3721,(R Z940 u51 51)⟩,⟨(R u95 Z1169 95),(R (R Z2326 u111 111) u125 125),Z3960,(R u95 Z1169 95)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1251,(R Z2381 u112 112),Z4015⟩,⟨(R u65 Z441 65),Z1504,(R u124 Z2992 124),Z4116⟩,⟨(R Z695 u16 16),(R u98 Z1828 98),Z3496,(R Z695 u16 16)⟩,⟨(R u82 Z1000 82),(R u98 Z2154 98),Z3832,(R u82 Z1000 82)⟩⟩,⟨⟨Z184,(R u82 Z1323 82),(R u115 Z2624 115),Z4035⟩,⟨(R u15 Z518 15),Z1545,(R u63 (R u61 Z3126 61) 63),Z4144⟩,⟨Z723,(R (R Z1901 u97 97) u103 103),Z3602,Z723⟩,⟨Z1064,(R (R Z2222 u111 111) u123 123),(R Z3909 u112 112),Z1064⟩⟩,⟨⟨Z275,Z1395,(R u61 Z2720 61),(R Z4056 u112 112)⟩,⟨Z594,(R u95 Z1635 95),(R (R Z3224 u125 125) u128 128),Z594⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1982 u47 47) u55 55),Z3651,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1119 82),(R Z2271 u112 112),Z3937,(R u82 Z1119 82)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u61 Z1456 61),Z2789,Z4081⟩,⟨(R u15 Z630 15),(R Z1770 u51 51),Z3395,(R u15 Z630 15)⟩,⟨(R u115 Z950 115),Z2091,Z3756,(R u115 Z950 115)⟩,⟨Z1184,Z2333,Z3984,Z1184⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
