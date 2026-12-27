import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2571229 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14362124374) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 16174686383) (lf 66526963769417) (lf 3277077)) (node (lf 82209907429036952849072136) (lf 16711622839) (lf 1089997568963535010) (lf 3440987)) (node (lf 51129237069837) (lf 47834058006599) (lf 110016382146554406048989228) (lf 3539327)) (node (lf 1400875) (lf 62127843434569) (lf 2040023) (lf 102266258800686))) (node (node (node (lf 79187223900077411688054791) (lf 138553095848026) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 63225878470707) (lf 121510733439179) (lf 3457327)) (node (lf 10403094675) (lf 103916399583387) (lf 1612345848116068390) (lf 3359079)) (node (lf 1466531) (lf 5973286921) (lf 62129722695729) (lf 138548129792016)) (node (lf 129205167022219) (lf 50033618214931) (lf 13872528070710125068344) (lf 12214452278))) (node (node (node (lf 2885804043) (lf 16643981413) (lf 2885804043) (lf 2885804043)) (lf 4094074931) (lf 68725987057741) (lf 3277117)) (node (lf 1237127) (lf 12685107381) (lf 108807751488355205353373736) (lf 3342701)) (node (lf 56628003282983) (lf 99740291233316286277107722) (lf 63228563054643) (lf 16241279004)) (node (lf 15906250925) (lf 6241820755) (lf 139104664527069) (lf 12483035194))) (node (node (node (lf 43433863553039) (lf 138554706460786) (lf 43433863553039) (lf 43433863553039)) (lf 30239992635415) (lf 53332690051161) (lf 3408207)) (node (lf 1269787) (lf 1507504) (lf 130307900334283) (lf 3408249)) (node (lf 3288670247) (lf 15906480331) (lf 68727329415253) (lf 1335392)) (node (lf 96768768688270) (lf 48934106587159) (lf 8658034785) (lf 16241279043)))) (node (node (node (node (lf 1204363) (lf 131955757547606) (lf 1204363) (lf 1204363)) (lf 132503030833297) (lf 136903762043081) (lf 3178789)) (node (lf 936845489248256140) (lf 16711622837) (lf 860261) (lf 3318163)) (node (lf 10335993998) (lf 56630151012359) (lf 132507057873101) (lf 100065222246416)) (node (lf 32438747488267) (lf 62128917192781) (lf 1990839) (lf 119858445107246))) (node (node (node (lf 11208351879) (lf 15704342624) (lf 11208351879) (lf 11208351879)) (lf 100617462112403) (lf 120960977617098) (lf 3359031)) (node (lf 14161207443) (lf 103366643826842) (lf 1044962122311188646) (lf 3506535)) (node (lf 1384611) (lf 14564335817) (lf 13577380161131920359472) (lf 12214255644)) (node (lf 8633913991695749628042) (lf 102158438002440724053245970) (lf 16712016057) (lf 12214640694))) (node (node (node (lf 10403029131) (lf 131956831289446) (lf 10403029131) (lf 10403029131)) (lf 12685058227) (lf 139103053766869) (lf 3178821)) (node (lf 12282159251) (lf 139100906021037) (lf 136905372803241) (lf 3441009)) (node (lf 56628003266567) (lf 128656552321162) (lf 1666395090623021106) (lf 11678277678)) (node (lf 1433647) (lf 7852499029) (lf 139104597409980) (lf 128655343566906))) (node (node (lf 96216999387275) (lf 11437260579666835849238) (lf 53332287299617) (lf 3162451)) (node (lf 50031738707987) (lf 680003) (lf 129758144512170) (lf 3187075)) (node (lf 3825606697) (lf 15906611405) (lf 112434528969722038816768052) (lf 15435874339)) (node (lf 62125695688749) (lf 12617996333166656897046) (lf 3260675) (lf 14630469710)))) (node (node (node (node (lf 1105927) (lf 14630518874) (lf 1105927) (lf 1105927)) (lf 16174686353) (lf 16711885001) (lf 3326245)) (node (lf 5570207763) (lf 1531963) (lf 1908965) (lf 3473761)) (node (lf 10335993998) (lf 118210990497927) (lf 139104396091597) (lf 119856431841296)) (node (lf 90067113590792198824411146) (lf 132505178546321) (lf 1117025763931635894) (lf 126455514972206))) (node (node (node (lf 9731907719) (lf 16912449632) (lf 9731907719) (lf 9731907719)) (lf 133603213631667) (lf 1810525) (lf 3277113)) (node (lf 1243039680132456466) (lf 33539064504349) (lf 62129454243881) (lf 3359083)) (node (lf 1482921) (lf 15638012041) (lf 132506990739664) (lf 14362001436)) (node (lf 4094042157) (lf 133605361377491) (lf 70926889558077) (lf 131953610063926))) (node (node (node (lf 11476885643) (lf 131957099724906) (lf 11476885643) (lf 11476885643)) (lf 16443187381) (lf 138553297944780) (lf 3293509)) (node (lf 14429905047) (lf 4228341815) (lf 59930565173323) (lf 3359091)) (node (lf 96218610196615) (lf 5436448843) (lf 134706483716275) (lf 12483584058)) (node (lf 11142112670088899674126) (lf 14295916693) (lf 1056863) (lf 138550948364346))) (node (node (lf 11745222791) (lf 828762948696850582) (lf 106390194929471083827036192) (lf 3359063)) (node (lf 12550627467) (lf 1679561) (lf 1941613) (lf 3416479)) (node (lf 12416524455) (lf 12322848423588720623686) (lf 139104664576181) (lf 16107044899)) (node (lf 11216124826914660876304) (lf 972895731106496662) (lf 3416479) (lf 15435874382)))) (node (node (node (node (lf 4764852231) (lf 128657491050586) (lf 4764852231) (lf 4764852231)) (lf 63225610018867) (lf 12765570287955625001034) (lf 3260715)) (node (lf 3422773267) (lf 11584834534455804051498) (lf 57731273482279) (lf 3162467)) (node (lf 417827) (lf 5436416071) (lf 9298226494919463764140) (lf 128652524994576)) (node (lf 129205167038635) (lf 63227757764691) (lf 66528305946681) (lf 136351119769646))) (node (node (node (lf 13490069641) (lf 16107044965) (lf 13490069641) (lf 13490069641)) (lf 8929043885775664726162) (lf 53332555816989) (lf 3473723)) (node (lf 47832446984199) (lf 68723570860061) (lf 66528037642281) (lf 3539307)) (node (lf 1876149) (lf 58829979639883) (lf 1085497268139327664) (lf 1875996)) (node (lf 12684992683) (lf 1089988771796639890) (lf 14020102025498824900700) (lf 12482797626))) (node (node (node (lf 1171471) (lf 133057014022256) (lf 1171471) (lf 1171471)) (lf 34638441930803) (lf 6510338127) (lf 3424585)) (node (lf 118757323341960) (lf 12617973936) (lf 1630362445917470794) (lf 3277173)) (node (lf 127005338427527) (lf 7315529805) (lf 2007157) (lf 14362632278)) (node (lf 97318524477583) (lf 16443482325) (lf 8658067577) (lf 1876035))) (node (node (lf 44532435656719) (lf 1405189058262892584) (lf 106994141352965631956762658) (lf 3490135)) (node (lf 120409073868939) (lf 1876173) (lf 68726792478765) (lf 3408255)) (node (lf 15637815465) (lf 1712209) (lf 9298276040563618513076) (lf 16643981347)) (node (lf 11879702697) (lf 53332287348809) (lf 3547567) (lf 16643981390))))) (node (node (node (node (node (lf 1138823) (lf 15369683030) (lf 1138823) (lf 1138823)) (lf 132503030849681) (lf 12691900407449987481672) (lf 3162391)) (node (lf 97316511015049) (lf 16711622839) (lf 1089999767986790562) (lf 3490139)) (node (lf 51131384602653) (lf 56630151028807) (lf 110016824868412175078228012) (lf 9663905808)) (node (lf 32438747504683) (lf 62128917192783) (lf 2039991) (lf 11677491246))) (node (node (node (lf 9597689991) (lf 827488) (lf 9597689991) (lf 9597689991)) (lf 63225610002451) (lf 121510733439131) (lf 3506479)) (node (lf 12013707411) (lf 102816351084699) (lf 1612345298024710182) (lf 3408231)) (node (lf 1859747) (lf 99135754527527676485877768) (lf 13577380161132188991568) (lf 286748)) (node (lf 6862972516324592599178) (lf 63227757748243) (lf 13872528070709319761976) (lf 117659958689846))) (node (node (node (lf 5033287691) (lf 16644874360) (lf 5033287691) (lf 5033287691)) (lf 4094107701) (lf 53332555702301) (lf 3326269)) (node (lf 1499287) (lf 12685107373) (lf 136905372803303) (lf 3285391)) (node (lf 56628540153895) (lf 129207314784459) (lf 1666395641519816786) (lf 16643981340)) (node (lf 12684992653) (lf 7852433491) (lf 139104664527037) (lf 12483076154))) (node (node (node (lf 43433863536651) (lf 138555109113976) (lf 43433863536651) (lf 43433863536651)) (lf 34638307581975) (lf 53332555800657) (lf 3440975)) (node (lf 32437539397651) (lf 12617973936) (lf 130307900334251) (lf 3424633)) (node (lf 3825541159) (lf 14832771277) (lf 68727329415221) (lf 1876003)) (node (lf 96768768655502) (lf 48934106488855) (lf 8657969249) (lf 16643981379)))) (node (node (node (node (lf 1335435) (lf 133055269191766) (lf 1335435) (lf 1335435)) (lf 11879653521) (lf 14564384969) (lf 3227941)) (node (lf 936845489248256136) (lf 1515689) (lf 893029) (lf 3375457)) (node (lf 1261718) (lf 56630687883271) (lf 132507057873069) (lf 102264245534736)) (node (lf 58827831894059) (lf 62128917192777) (lf 1892567) (lf 11677728814))) (node (node (node (lf 13355835527) (lf 16107044960) (lf 13355835527) (lf 13355835527)) (lf 102816485367955) (lf 120960977617050) (lf 3408183)) (node (lf 12013756563) (lf 103366643761306) (lf 1908841) (lf 3539303)) (node (lf 1417379) (lf 15638077641) (lf 132507057856721) (lf 12482723868)) (node (lf 1417261) (lf 102158438020455122562727954) (lf 136905641238745) (lf 15369420854))) (node (node (node (lf 10403045515) (lf 133056342933606) (lf 10403045515) (lf 10403045515)) (lf 16443154611) (lf 139103053766861) (lf 3195205)) (node (lf 14429642899) (lf 16980091061) (lf 132506789159081) (lf 3457393)) (node (lf 56628540137479) (lf 1053962173263995018) (lf 16443662563) (lf 12214255651)) (node (lf 34637904994343) (lf 14564368595) (lf 139104597278908) (lf 131953878499386))) (node (node (lf 9731956871) (lf 11437260579116744491030) (lf 106390194929471084095537232) (lf 3277139)) (node (lf 50031738707979) (lf 811075) (lf 129758144315562) (lf 3219847)) (node (lf 7046832169) (lf 44535523139655) (lf 112434676543674628493180980) (lf 15436374118)) (node (lf 26941189333009) (lf 12617996333166656798742) (lf 3293443) (lf 786510)))) (node (node (node (node (lf 1006706695) (lf 14630559834) (lf 1006706695) (lf 1006706695)) (lf 8855234388183685070992) (lf 1117012018962530504) (lf 3260711)) (node (lf 1812127763) (lf 33539064487979) (lf 1941733) (lf 3490145)) (node (lf 53328528777233) (lf 117661167575174) (lf 139104396091565) (lf 9664462864)) (node (lf 90068884478223274941366282) (lf 114912656949392) (lf 2039929) (lf 128654538260526))) (node (node (node (lf 110510650499207) (lf 15436914790) (lf 110510650499207) (lf 110510650499207)) (lf 133603213598867) (lf 53332555817045) (lf 3359035)) (node (lf 116560313360530) (lf 68723570860085) (lf 66527500755017) (lf 3391851)) (node (lf 1876137) (lf 1663051) (lf 132506990739632) (lf 14630469660)) (node (lf 7315267629) (lf 120410953375891) (lf 68727329366109) (lf 133053121708086))) (node (node (node (lf 13624369291) (lf 133056611369066) (lf 13624369291) (lf 13624369291)) (lf 12685058197) (lf 138553297895628) (lf 3342661)) (node (lf 12416376969) (lf 4228341807) (lf 59930565173291) (lf 3391859)) (node (lf 127005338443943) (lf 6241755211) (lf 16309313715) (lf 639011)) (node (lf 11142112670088899641358) (lf 14832836821) (lf 1056831) (lf 639043))) (node (node (lf 783705509597364358) (lf 1515577) (lf 1859683) (lf 3408215)) (node (lf 14698111115) (lf 1745097) (lf 68727060930667) (lf 3441021)) (node (lf 15637749927) (lf 12322848423588720623630) (lf 134706483601589) (lf 16107462768)) (node (lf 11879702701) (lf 1777753) (lf 3449251) (lf 15704342606)))) (node (node (node (node (lf 2617434119) (lf 131956025983066) (lf 2617434119) (lf 2617434119)) (lf 63225878454323) (lf 12765570287955625000986) (lf 3359023)) (node (lf 5570256915) (lf 11584834534455804051482) (lf 57731273252903) (lf 3260771)) (node (lf 811043) (lf 7047028807) (lf 9298240007367613317292) (lf 131951059927056)) (node (lf 102816082649227) (lf 63228026200147) (lf 66527500640313) (lf 138550143057966))) (node (node (node (lf 900812294115631238) (lf 16108003440) (lf 900812294115631238) (lf 900812294115631238)) (lf 8929061900174174208146) (lf 68725718605853) (lf 3506491)) (node (lf 1252047976952643590) (lf 11658617006051033448476) (lf 62129453998121) (lf 3178861)) (node (lf 1026919682631073954) (lf 50033081278475) (lf 1990771) (lf 15435874332)) (node (lf 11611234445) (lf 1089990970819895442) (lf 14020102025498824900668) (lf 12482887738))) (node (node (node (lf 25839664226315) (lf 136355548954736) (lf 25839664226315) (lf 25839664226315)) (lf 31339772796951) (lf 6376087639) (lf 3162443)) (node (lf 118759605059732) (lf 12617973936) (lf 1630362445917470762) (lf 3309941)) (node (lf 8486285992611741450374) (lf 7315628109) (lf 68727597867123) (lf 14630469667)) (node (lf 96218744414351) (lf 14832803989) (lf 8658067569) (lf 15435874371))) (node (node (lf 44533509398537) (lf 12416639157) (lf 106994141370980030466244642) (lf 3178841)) (node (lf 981886983751221386) (lf 1876181) (lf 59930564993069) (lf 3441023)) (node (lf 12416524425) (lf 53331750412365) (lf 9150688575524852891828) (lf 16644333688)) (node (lf 97318524493969) (lf 66526963769431) (lf 3383707) (lf 16912449614))))) (node (node (node (node (node (lf 1204359) (lf 126458199326806) (lf 1204359) (lf 1204359)) (lf 11879686289) (lf 136903762043093) (lf 3277079)) (node (lf 792713258540826760) (lf 1515701) (lf 1876069) (lf 3244381)) (node (lf 85837127663781805736280084) (lf 56630687948871) (lf 110016824881924623227781164) (lf 10939924496)) (node (lf 58827026571307) (lf 53331750412305) (lf 1990887) (lf 11677581358))) (node (node (node (lf 11208302727) (lf 1876064) (lf 11208302727) (lf 11208302727)) (lf 63225878437907) (lf 121510733373595) (lf 3522863)) (node (lf 10403111059) (lf 846779546229620890) (lf 128108608643239) (lf 3424615)) (node (lf 434217) (lf 14027399367) (lf 13577380161132188991536) (lf 1335324)) (node (lf 8633859947400709554314) (lf 63228026183699) (lf 16712114409) (lf 119858981978166))) (node (node (node (lf 2885902347) (lf 16913309820) (lf 2885902347) (lf 2885902347)) (lf 7852204085) (lf 68725987057693) (lf 3350935)) (node (lf 1761431) (lf 16980091067) (lf 132506789404841) (lf 3375473)) (node (lf 30239724199943) (lf 129207314768011) (lf 1666395641519816754) (lf 16912449564)) (node (lf 15906349229) (lf 6241853525) (lf 139104127525053) (lf 15369453626))) (node (node (lf 43433863536647) (lf 11437260579666835947558) (lf 53332555800609) (lf 3457359)) (node (lf 32437539397643) (lf 581699) (lf 130307900137643) (lf 3449251)) (node (lf 2751782921) (lf 15906513101) (lf 68727597867093) (lf 1335397)) (node (lf 96218677297294) (lf 47834326425623) (lf 3162371) (lf 16912449603)))) (node (node (node (node (lf 1335443) (lf 136353804124246) (lf 1335443) (lf 1335443)) (lf 16174686377) (lf 16711885015) (lf 3260709)) (node (lf 936845489248239752) (lf 16711622825) (lf 958565) (lf 3408225)) (node (lf 1261710) (lf 98530627489893313900199942) (lf 139104127639757) (lf 9664315408)) (node (lf 58827026554891) (lf 62128917192721) (lf 1892535) (lf 11677769774))) (node (node (node (lf 11208417415) (lf 16241279072) (lf 11208417415) (lf 11208417415)) (lf 133603213615283) (lf 120960977551514) (lf 3424567)) (node (lf 14161240211) (lf 102816283967642) (lf 66528037642343) (lf 3211625)) (node (lf 1482915) (lf 15638143177) (lf 132507057856689) (lf 548892)) (node (lf 3288703019) (lf 120410953392339) (lf 1121530463204868280) (lf 126456051843126))) (node (node (node (lf 11476787339) (lf 136354877866086) (lf 11476787339) (lf 11476787339)) (lf 12685090997) (lf 121510666338508) (lf 3227973)) (node (lf 12282159239) (lf 16980091053) (lf 9150634525732254580904) (lf 3482023)) (node (lf 88858040197222780681601030) (lf 128657491845258) (lf 16443662515) (lf 12215148598)) (node (lf 25841409253391) (lf 14832804051) (lf 139104060407996) (lf 133053390143546))) (node (node (lf 11745239183) (lf 12282388647) (lf 106390194929471084095537184) (lf 3293523)) (node (lf 12550627475) (lf 630857) (lf 1062978719843958954) (lf 3375485)) (node (lf 7046897705) (lf 44535523139599) (lf 139104933028083) (lf 15704342563)) (node (lf 62125695688745) (lf 12617996332616565440534) (lf 3326211) (lf 827470)))) (node (node (node (node (lf 1543626759) (lf 15369715802) (lf 1543626759) (lf 1543626759)) (lf 1466419) (lf 1794139) (lf 3162411)) (node (lf 3422740499) (lf 33539064422427) (lf 2007269) (lf 3514795)) (node (lf 319523) (lf 126457260597382) (lf 139104127393965) (lf 15369109520)) (node (lf 102816082665643) (lf 1728595) (lf 66528306077785) (lf 131953073193006))) (node (node (node (lf 11342520455) (lf 15704342629) (lf 11342520455) (lf 11342520455)) (lf 6863008549520194945170) (lf 53332555817037) (lf 3391803)) (node (lf 1237015) (lf 33539064438813) (lf 66527500754985) (lf 3441003)) (node (lf 1482925) (lf 50033081294923) (lf 132506990543024) (lf 786460)) (node (lf 7315365933) (lf 133605361344659) (lf 68727329235005) (lf 136351656640566))) (node (node (node (lf 13624500363) (lf 136355146301546) (lf 13624500363) (lf 13624500363)) (lf 16443220149) (lf 6510338139) (lf 3162439)) (node (lf 14564139159) (lf 4228309039) (lf 59930564976683) (lf 3424627)) (node (lf 100617059360903) (lf 7315497035) (lf 16309182643) (lf 1335374)) (node (lf 11142112669538808283150) (lf 16443449557) (lf 778303) (lf 14362001475))) (node (node (lf 1187857) (lf 66524279136309) (lf 63229100089443) (lf 3424599)) (node (lf 14698373275) (lf 1876169) (lf 62129722712141) (lf 3359103)) (node (lf 12416589993) (lf 12322848423588720590862) (lf 139104933028053) (lf 16241279011)) (node (lf 97318524526737) (lf 53332287348821) (lf 3482023) (lf 16107044942)))) (node (node (node (node (lf 4764917767) (lf 133055537627226) (lf 4764917767) (lf 4764917767)) (lf 63225475784723) (lf 12765570287955624935450) (lf 3408175)) (node (lf 5570453523) (lf 11584834534455803985946) (lf 1612345848116297798) (lf 3309923)) (node (lf 1368227) (lf 5973352521) (lf 1974385) (lf 133050571571216)) (node (lf 129205167055019) (lf 63227623530515) (lf 13872528070710125199448) (lf 102266795671606))) (node (node (node (lf 1138699) (lf 16241279077) (lf 1138699) (lf 1138699)) (lf 1482805) (lf 68725987057749) (lf 3522875)) (node (lf 1237139) (lf 95509714816837451367415836) (lf 108807456308923179341512744) (lf 3244397)) (node (lf 1368103) (lf 58829174300683) (lf 64329148555347) (lf 15704342556)) (node (lf 15906218155) (lf 1744981) (lf 14020102025498824769596) (lf 117660227125306))) (node (node (node (lf 43431850270731) (lf 138554572243056) (lf 43431850270731) (lf 43431850270731)) (lf 34638441930775) (lf 6376087631) (lf 3342667)) (node (lf 118759605059720) (lf 1540280) (lf 1630362445917274154) (lf 3252619)) (node (lf 8486322021408760414342) (lf 14027432139) (lf 66528306159701) (lf 14631067738)) (node (lf 792729753094504590) (lf 16443416725) (lf 8658067553) (lf 15704342595))) (node (node (lf 44533509529617) (lf 12416639145) (lf 133606435250403) (lf 3359067)) (node (lf 33537319477275) (lf 125358554317000) (lf 68727060930637) (lf 3473791)) (node (lf 15637881001) (lf 62127843434573) (lf 2040051) (lf 16912769148)) (node (lf 132503030849705) (lf 66526426882121) (lf 3522823) (lf 119861129461846))))) (node (node (node (node (node (lf 1335431) (lf 128657222615126) (lf 1335431) (lf 1335431)) (lf 16174686381) (lf 14564384981) (lf 3522845)) (node (lf 7674638247921714299016) (lf 16711622837) (lf 827491) (lf 3342685)) (node (lf 10403111055) (lf 47834057990151) (lf 139104396091627) (lf 95667175669776)) (node (lf 58827831877675) (lf 62127843434513) (lf 1990871) (lf 117659421818926))) (node (node (node (lf 10134610055) (lf 15435874400) (lf 10134610055) (lf 10134610055)) (lf 102816619602099) (lf 120410684874907) (lf 3244337)) (node (lf 12013723795) (lf 103366643826858) (lf 15638257831) (lf 3457383)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 13577380161132188794928) (lf 11677319196)) (node (lf 8633913990596238000266) (lf 102157552558725185994768402) (lf 16712114361) (lf 12214599734))) (node (node (node (lf 5033385995) (lf 128658296356966) (lf 5033385995) (lf 5033385995)) (lf 12416622771) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 14429642887) (lf 139100906021045) (lf 136905372803273) (lf 3408241)) (node (lf 56628540203047) (lf 119860459298954) (lf 1666395641519685682) (lf 11677319203)) (node (lf 8707709976289488486540) (lf 7852466261) (lf 139104597410012) (lf 126456320278586))) (node (node (lf 9731956875) (lf 11437260579666835947542) (lf 53332555735073) (lf 3490127)) (node (lf 50031738724379) (lf 614467) (lf 129758144512202) (lf 3506553)) (node (lf 7046766631) (lf 14027432077) (lf 68727597867061) (lf 1876131)) (node (lf 1450033) (lf 12617996333166656897094) (lf 3187075) (lf 14362001486)))) (node (node (node (node (lf 89070240874630) (lf 138552827412566) (lf 89070240874630) (lf 89070240874630)) (lf 132503030800529) (lf 16711885013) (lf 3309861)) (node (lf 1204243) (lf 2039993) (lf 1876195) (lf 3440993)) (node (lf 1228942) (lf 98531217785703672605851654) (lf 139104127639725) (lf 117657408552976)) (node (lf 58827831861259) (lf 132505178579089) (lf 1761463) (lf 15369355310))) (node (node (node (lf 7305658333200028598407) (lf 16643981408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102816619585683) (lf 120410617757850) (lf 3522871)) (node (lf 14161436819) (lf 1548349) (lf 62129454243913) (lf 3309929)) (node (lf 1417385) (lf 14564270217) (lf 132507057660081) (lf 639004)) (node (lf 7315234859) (lf 133605361361107) (lf 2072701) (lf 128655075131446))) (node (node (node (lf 13624270987) (lf 138553901154406) (lf 13624270987) (lf 13624270987)) (lf 12416622741) (lf 138553297944788) (lf 3260741)) (node (lf 14429642887) (lf 1135011022429913260) (lf 1925227) (lf 3506545)) (node (lf 100617059377319) (lf 1679437) (lf 134706483716307) (lf 12482723875)) (node (lf 11142112670088899674150) (lf 16443416787) (lf 1139544861982818492) (lf 136351925076026))) (node (node (lf 11745222795) (lf 12282290327) (lf 106390194929471084095471648) (lf 3342675)) (node (lf 14698111123) (lf 11953940565911115726914) (lf 129207784521898) (lf 3391869)) (node (lf 11879653543) (lf 44535523106831) (lf 139104664576213) (lf 15704809578)) (node (lf 62125695688721) (lf 14430134423) (lf 3350935) (lf 1876046)))) (node (node (node (node (lf 2617368583) (lf 126458467762266) (lf 2617368583) (lf 2617368583)) (lf 32439284441139) (lf 52233044189267) (lf 3244331)) (node (lf 5570224147) (lf 32439015923739) (lf 1892455) (lf 3539297)) (node (lf 352291) (lf 1646665) (lf 8855504637150434525356) (lf 126453501706256)) (node (lf 129204361732267) (lf 50033618231379) (lf 66528306077753) (lf 133052584837166))) (node (node (node (lf 13490004103) (lf 15705350250) (lf 13490004103) (lf 13490004103)) (lf 8929061901273753084066) (lf 68725987057755) (lf 3440955)) (node (lf 47832446984211) (lf 68723570860077) (lf 66528037642313) (lf 3457387)) (node (lf 1876141) (lf 58829174317131) (lf 132506722107568) (lf 827420)) (node (lf 11879686315) (lf 981902380739747986) (lf 68726792364093) (lf 138550679928886))) (node (node (node (lf 112161729912970) (lf 138554169589866) (lf 112161729912970) (lf 112161729912970)) (lf 1499191) (lf 6510338135) (lf 3211591)) (node (lf 101165137297544) (lf 12685090993) (lf 58830516477995) (lf 3506547)) (node (lf 127005875364007) (lf 6241787981) (lf 1099011914909499570) (lf 14362001443)) (node (lf 97318524510351) (lf 14564368533) (lf 210015311609918) (lf 786499))) (node (node (lf 26940249612303) (lf 66524279136297) (lf 106993846205060452603936802) (lf 3473751)) (node (lf 120409073868947) (lf 1745101) (lf 62129722712109) (lf 3383707)) (node (lf 11879653513) (lf 12322848423038629232654) (lf 139104933028021) (lf 16241680498)) (node (lf 132503030849709) (lf 66526426882133) (lf 3514795) (lf 16241279054)))) (node (node (node (node (lf 4765048839) (lf 136354072559706) (lf 4765048839) (lf 4765048839)) (lf 32439284424723) (lf 12765570287405265141786) (lf 3440943)) (node (lf 10134659219) (lf 11584834533905444192282) (lf 1612345848116297766) (lf 3342691)) (node (lf 1400995) (lf 7047159881) (lf 62129722695761) (lf 136349106503696)) (node (lf 129204361715851) (lf 63228026216531) (lf 13872528070710125199416) (lf 12214362166))) (node (node (node (lf 1812062219) (lf 16242221170) (lf 1812062219) (lf 1812062219)) (lf 3825639475) (lf 53332555767837) (lf 3244349)) (node (lf 14429642899) (lf 11658900734476825231388) (lf 108807751456828358694338600) (lf 3309933)) (node (lf 30239724216359) (lf 99740291179273090748661770) (lf 64329148424243) (lf 16107044892)) (node (lf 12685025453) (lf 5973385299) (lf 14020102025498287898684) (lf 119859250413626))) (node (node (node (lf 43431850270727) (lf 136355683172466) (lf 43431850270727) (lf 43431850270727)) (lf 31339772698647) (lf 6376054863) (lf 3359055)) (node (lf 118759605043336) (lf 1540272) (lf 1630361895557480490) (lf 3375481)) (node (lf 1384489) (lf 14832738507) (lf 66528306159669) (lf 786467)) (node (lf 96768768688294) (lf 1761367) (lf 8658034801) (lf 16107044931))) (node (node (lf 82209907429036952849072140) (lf 1515703) (lf 1053968771944571042) (lf 3391835)) (node (lf 51129505521691) (lf 1630279) (lf 68727060930605) (lf 3506559)) (node (lf 15637749897) (lf 53331750412361) (lf 2040039) (lf 100067235512366)) (node (lf 11879702673) (lf 66526963769429) (lf 3490065) (lf 14362083414))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219638981ef0f15 0xdc2433c48b0a05 0xbf2434c38308b2 0x1bdc350486b8652) (w 0x209c256882e90db 0x21c637286e290df 0xbf2439c6e50d91 0x1bdc30d48758816)) (q (w 0x21e6372868e90ef 0x175a43dc4ad0b39 0x1a2a43ec5fb0dea 0x1bdc37a487f8dee) (w 0x220e2eb868b1103 0x1bdc319488588e2 0x22262fa86a6910f 0x220436f488b8946))) (q (q (w 0x167a446c5d71103 0x13c007488f8dbe 0x1bdc3624891804e 0x1b9a44ac6f51127) (w 0x1b7435e48978bee 0x140e17785030c9a 0x1b3c2ffc6950bfd 0x226e0ce81e49133)) (q (w 0x1b1244ec147039d 0x10e439f487790ee 0x1bfc2eb489f9036 0x115422b87fc9143) (w 0x1ffc22d88109147 0x62c0e848a39146 0x484119800e914b 0x159c15985ba914f)))) (q (q (q (w 0x12e429248a98bb2 0x224c35048ab83da 0x6e40de85c88d43 0x22be2838530915b) (w 0x4ea458c50709cd 0x1bc434648b3850a 0x31408748b58dde 0x22e6062810a916f)) (q (w 0x3143d148bb8f0e 0x3a45ec10b0186 0x1bc00748bf8eb2 0x230e3bf874d1183) (w 0x23063be88c10f35 0x1a4a462c5fb0dd9 0x1b3433248c78d2a 0x232e10682e09193))) (q (q (w 0x188c466c6950ccd 0x23462f9862c919f 0x1a2c33ec6f70cf9 0x18ee2fb863a91a7) (w 0x1a0a46ac6f10c69 0x1d74007463b8c76 0x236633e86ec91af 0x3a46dc77d001d)) (q (w 0x1d4400748dd8ec2 0x23860df82ce91bf 0x194a471c2dd05c2 0x239630882ef0bde) (w 0xb7a473c6fb0bad 0x23a616685cd0382 0x21d2459c28b1165 0x17d43104407880e))))) (q (q (q (q (w 0x23ae22b87e690eb 0x117c3ff48ed8fd6 0x23b647688ef88b2 0x3a478c10b018a) (w 0x23ce17e87678ece 0x3bc47ac0f3001d 0x209422a881491ef 0x225e44b85a091f3)) (q (w 0x23ee24984950b8d 0x19c247ec6e50ce9 0x240636f88ff8dee 0x1bf2481c74d001d) (w 0x175c31089058d9a 0x35a483c1d30c43 0x1892484c27f0186 0x225c33c46258bf2))) (q (q (w 0x242e47e8662912f 0xb7a486c37507d6 0xbf2487c2cd03e6 0xfec3da49118896) (w 0x1a2a489c7a70f46 0x1bc4377491591fe 0x17dc349846e922f 0xb040fc813a8bef)) (q (w 0x1ef440187590f0e 0x1df44594919837e 0x246e16182c5108a 0x1e6c48ec1f30275) (w 0x22ca48fc8450efa 0x1e743d5874d0586 0xb540f987808e9b 0x1d443e2879d1166)))) (q (q (q (w 0x247c0fc879a9243 0x200c3ac813a923f 0x248e32482ee8eb3 0x249608f8121054d) (w 0x249e24984950b91 0x4ea492c9251166 0x24943bec8450efa 0xb7a494c2850516)) (q (w 0x1f4409d892b859a 0xa2c3a887c51242 0x17bc308492d850a 0x1bc08645ef824e) (w 0x24be05e810a8c23 0x7e448e493181da 0x24ce0db82a6923b 0xb7249ac2c50551))) (q (q (w 0x3d40884937858a 0x24ee03787849273 0x3d407880ed11ad 0x24fe0ce81de927b) (w 0x2506078806f0221 0x250e07880ed001d 0x42a4a2c20105b5 0x115c237494781de)) (q (w 0x252e37b865e9293 0x1bc433f494d8d16 0x106c4a7c6730cff 0x17742ec882e92a3) (w 0x177c2f1882e92a7 0x1e9c2f087b492ab 0x4ec48e892a92af 0x1d8441288310f16)))))) (q (q (q (q (q (w 0x256610382de923b 0xf6c059495b859a 0x257604f825307b7 0x205a4afc6e50cc5) (w 0x258e4258961873e 0x3a4b2c4ad0941 0x2841ed49678e92 0x25a63aa800e87b7)) (q (w 0x21324b5c4751051 0x56a4b6c8270bc2 0xcac266415b823a 0x1bfa4b7c5350a66) (w 0x178442d46ff8d2a 0xa9a4aac9551056 0x1b2a4b8c2c1044e 0xfec3cc45f58bea))) (q (q (w 0x10ec40846cb8f0e 0x13aa4b9c7351062 0x1ac24bac1b9038a 0x2f447a46b18dee) (w 0x25de087810d0182 0x25e615c818b0539 0x38407a87c10e6a 0xaa43e0497b8baa)) (q (w 0x1faa4bec2150442 0x1b524bfc45f08ae 0x6f428c49818dca 0x14dc29981df06ca) (w 0x4f40a3882b0f16 0x167c13284ab10de 0x17ec2f886df0c56 0x17442a286d10da6)))) (q (q (q (w 0x209c23a88250baa 0x20bc418855b1052 0x20ac100878a9307 0x167c132886f028e) (w 0x17ec2f886df0c56 0x15144c186d10da6 0x209c23a85d50ba2 0x20bc418855b1052)) (q (w 0x260e299882a8c57 0x22cc161893305bd 0x18ac10a82210f82 0x162c412876104e6) (w 0x161c416858f0f4e 0x1b42315c97f0ffe 0x13c429949338dee 0x167c23084ab0b72))) (q (q (w 0x1bb436f85d10b42 0x14cc1b2851888c3 0x2616099817d0a6e 0x10bc4c3c35f0691) (w 0x262e3f489898856 0x26363d28147102d 0x15142de88c50da1 0x11142e882210572)) (q (w 0x263e12682ce918b 0x261a4c8c6df0b45 0xab4217842b009a 0x8841ca87bb01ea) (w 0x261e2a28543042a 0x1fd4459820708c1 0x17ec36f859f095a 0x156c23a89870da2))))) (q (q (q (q (w 0x161c3d087f10fee 0x1fbc3f9858f0b16 0x17443aa87e70fd2 0x116422a897f04e6) (w 0x25dc3f444618c56 0x1b4622c84550eaa 0x22ce06780cb001d 0x212a28cc4930a31)) (q (w 0x202a4bfc58b0b0e 0x25fe4bf88050b0a 0x43405280cf11e9 0x118436848f5821e) (w 0x18ac22c87fb0c56 0xa3c31584590ff2 0x1340dc81a488c3 0x2042315c2a9055a))) (q (q (w 0x1792368c7eb08ba 0x430489878dd2 0x6140c68993824e 0x63630280ba830b) (w 0x1fca302c4590f75 0x23aa4cac82908b2 0x23bc3f548eb91de 0x26664168587132f)) (q (w 0x26224cdc6f10da5 0x204446e80ef0766 0x1174477806f00e2 0x262a4cec7eb0f16) (w 0x1c44b480ef0766 0x24ee49d87e90f0a 0x1e824c5c58b0fe1 0x62c0ea499f8b1e)))) (q (q (q (w 0x150c20b88109343 0x18d436985bd12f6 0x18742fd85f10dda 0xabc0f381d30c36) (w 0x51c16e82e10216 0x17542e8899d018a 0x156c2c787a700b2 0x209c23a8581105e)) (q (w 0x20a42c3882d0b16 0x186e15785ba882f 0x11844188417132d 0x1814462872e882f) (w 0x2ca230c45901ea 0x37416083d787ae 0x105a302c2dd01ae 0xcbc01d446188c2))) (q (q (w 0x35c06d8177065f 0x115423087e88da7 0x42a230c41708b2 0x118447848c58196) (w 0x105c22c87fb08ea 0x11844c587e688c3 0x118620b845708b2 0x25ee426858b1019)) (q (w 0x25ec2bf85811009 0x262e2ad87fa92f7 0x16043f349a38ff2 0x115c3f984611346) (w 0x202a230c41708b2 0x20324d1c57d0b02 0x26964d1885f0b0e 0x1f9c4d3c5870fed))))))) (q (q (q (q (q (q (w 0x105c22b845908c2 0x1e8c2c4880a88c3 0x163c2c387b29353 0x267c3f349a99352) (w 0x116422b8461133f 0x17940004417882e 0x6dc16d44618bce 0x17960d481a50586)) (q (w 0x151a2f3c9170d8d 0x3bc46e46c78ab6 0x26b60db81a69357 0x18d44d7c6f10c39) (w 0x7944d681e29363 0x47408f81e4935b 0xb3c16d49ad935a 0x4bc098820d1367))) (q (q (w 0x1f3c0c58798936b 0x20b422c87f6936f 0x1e9c22c87a09373 0x20bc22c87f89377) (w 0x1fec22c8830937b 0x270602a842e937f 0x105e4768417116d 0x1b4422a84590fd1)) (q (w 0x1754110829e8da3 0x27160a381d49387 0x16f22fcc5f90c79 0xae44de863d8ab6) (w 0x26fc3978581088a 0x115c22c85d10fce 0x111415c85bc938f 0x1bb44e349c98ba2)))) (q (q (q (w 0x42a4e3c6330bf6 0xae439749cb816a 0x3a4e6c459137e 0xa624e0c3ef1382) (w 0x175411089c7139a 0x231447549c78302 0x42c06789c0939b 0x270608f88eb139a)) (q (w 0x11644e080f50f75 0x1e924e0c6d1138e 0x267a4e3c8a30b1e 0x267e22b84591382) (w 0x269e22c89a711d5 0x161c40e499f933e 0x51c25149c19146 0x48c2478480939f))) (q (q (w 0x2734448810a93a3 0x274427784590eaa 0x267c29d88eb0b16 0x22cc08889a7082e) (w 0x13bc1a284590eaa 0x269c29d858b13a2 0x22464758417133e 0xa6c443c8870dd9)) (q (w 0x1cbc11082b91392 0x224407080f50f76 0x26ec4df87f90ab6 0x1754475858f0b02) (w 0x16e2448c9a708b2 0x224436848eb888a 0x14402984ee9123 0xfc401588f4933f))))) (q (q (q (q (w 0xd0c3f588ef080e 0x151c21883950852 0x17cc37686d50b7a 0xa6c31986370bf6) (w 0x105c2ea85d10442 0x224441888250ec2 0x18ce44889990da2 0x1b56448858f132d)) (q (w 0x3cc46e80cf132d 0x23be44886d101de 0x161c417855b1059 0x23bc31989970b02) (w 0x237415c86d50f4e 0x3bc07987c10e6a 0x1b44448883101ea 0xcac1c9463381c2))) (q (q (w 0x42a36ac5330a6a 0x26663b088ef9166 0x13ba4d3c8910c66 0x269c4dfc04d009e) (w 0x105c2c5858713a2 0x265a4d3c891132e 0x269c448811107de 0x27263688633085e)) (q (w 0x27241a288b3132d 0x1b4431989a70222 0x105e20b88910ec2 0xd1422c875511dd) (w 0x141c274463391da 0x224e449865e9123 0x23b41a286331331 0x101c1f846338da2)))) (q (q (q (w 0x1d8445988250056 0x3bc46e84270686 0x23be476863300a6 0x23d24cbc5590b8d) (w 0x23be476876111de 0x1b424ccc19d03c1 0x101c06e48ef91de 0xd0c077800f0046)) (q (w 0x22cc08786d10fde 0x1164319805311da 0x1fd24d3c27311de 0x13a42d18507095a) (w 0x23a42fd81a30dbe 0x51c1f982650c52 0x1c4015878507e2 0x3bc3dd800f0442))) (q (q (w 0x1fc4213842501ea 0x1b444dd89bd1372 0x17542e889a7021e 0x27442c0858f082e) (w 0x1d54459858b0b0e 0x18cc02988ef08b2 0xabc2e545d191da 0x141c2e345fb8ab2)) (q (w 0x18ce19885ac8c53 0x1d563d38583105d 0x23be2c185810f45 0x3bc0d18071001d) (w 0x134459810b01ea 0x139c08f850f11ea 0x161c2c589d109de 0x269e11085489167)))))) (q (q (q (q (q (w 0x1444dec04d0219 0x15fc2be84809393 0x16242c68480939b 0x2446224891093a7) (w 0x27124eac8f7085d 0x22cc47649c58baa 0x174636885d1082e 0x22b2459c0a90215)) (q (w 0xfc24ebc1350af6 0x172a4ecc407017e 0x13c44cb49db8496 0x275c0d249978a86) (w 0xaac163823893bb 0x3dc21549df8c56 0x1ade36686b693c3 0x171a4f1c4df0c72))) (q (q (w 0x7824f2c5cd04aa 0x7824f3c1b9037e 0x11543ae49e982de 0x1440f2475d8ec2) (w 0x9542bd49eb935a 0x27b61b085cd0b8e 0xd243f7842505ee 0x16042e884170da2)) (q (w 0x27b24f7c0530b0e 0x23e41a582f706be 0x161c2c085d1082e 0x27b622c89ee91f3) (w 0xa6a3b0c76111e9 0x62c26e49ef8442 0x23e44f6876093e3 0x11544e3476180a6)))) (q (q (q (w 0x271e37886b291f3 0x1d863b080c50221 0x27b608883ef085d 0x27ce46e845912d1) (w 0x23d24fac5590b91 0x3cc07789f3000e 0x1d863b086d113da 0x23d622483af0851)) (q (w 0x23b24f6c27d05b5 0x17e414c47618ec2 0x21de43b81d093e7 0x1aca4fbc13d0951) (w 0x18b413246b3935e 0x1fc22f9c2150be6 0xaaa316c82708b2 0x1eec20b89af858a))) (q (q (w 0x24f43df49f988b2 0x1422a89f901de 0x1f044a1810a93f3 0x32c006800513f2) (w 0x163c4ef49f991da 0x11643e049df8b0e 0x3d415649fb8f76 0x4843ae875113fb)) (q (w 0x27ec07a89de8ea3 0x1d842e884170da2 0x72446287518ea2 0x27e43a8475d91da) (w 0x1f024efc8ed0392 0x3bc07687bf08aa 0x6040c589de93f3 0x205a4cac5d1132a))))) (q (q (q (q (w 0x1e9a4efc82708aa 0x231447648f991f2 0x20b422a89c093f7 0x18742f886351386) (w 0x3bc4ef88f9138a 0x1d8402c89fb01c2 0x23b42c3858b0b1e 0x27e43ae48f9932a)) (q (w 0xf642e6475d91f2 0x22b40de89d711f3 0x1d740d281370372 0x174420b8009001a) (w 0x72447685870b02 0x18ac09a8238882f 0x1340d481a501ea 0x6a62c3858f023e))) (q (q (w 0x17c430e89c50c59 0x18ae4dc89c30c6a 0x18ac316c0e10215 0x162c02c800f019e) (w 0x1d442c789bb0b0e 0x17443b086d10352 0xfbc085462b8392 0x1d84025804f085e)) (q (w 0x23c407089c287df 0x271430e85f10c6a 0xfbc315876b0eee 0x26ec36881a90ea2) (w 0x17440e48995082e 0x162c2c7876100b2 0x19a20d4c8ed0b0e 0x105e32483ef8dd2)))) (q (q (q (w 0x267422a84591275 0x1d842e888ed0352 0x1746374865a8353 0x3bc3c2807112d1) (w 0x43c085804b0fd2 0x18ae16285ca8be3 0x16fa31ac1e70a4d 0x23fc362465b89e6)) (q (w 0xec61d8842e8cd3 0x1a92368c4f30a4d 0x5e426647518dca 0x19ca3aec5310a6a) (w 0x265c26c47618de2 0x23c60cf81e491db 0xb8249dc6b709b9 0x93416f499583ce))) (q (q (w 0x4d4109899785c2 0x261c324499d8262 0x264a4c3c2ef0002 0x3a4dcc217043e) (w 0x19c08641298252 0x239647281269377 0x10a24e0c3d50b8d 0x117c3c349c38796)) (q (w 0x116c3c449c58f0a 0x123c23f49d78f0e 0x113c17b845088ff 0x11461c68470889f) (w 0x10aa4efc6950d9d 0x16824fcc42f06be 0x156c440c5d71102 0x220e441846c93f7)))))))) (q (q (q (q (q (q (q (w 0x10644ffc67f0df1 0x177421b8a018bae 0x162c2404a0388aa 0xcec4c344818b0e) (w 0x14c1a44a05866a 0xaa2503c42b0852 0x8342994a0981ea 0x28364a6846a9417)) (q (w 0x11c2507c4f309b1 0x261a508c3eb122a 0xa9a509c3a1072e 0x107250ac24b04aa) (w 0x234c2364a17886e 0x191432e4a198836 0x1976000833f0bda 0x1a4a50dc50d09cd))) (q (q (w 0x25341b849df93be 0x287e21c8726943b 0x1e6a510c1130e4d 0x1764511c7950a0e) (w 0x21e42364a258bbe 0x177451148798cea 0xe0c2914a278bc6 0x28ae1bf84709453)) (q (w 0x422516c20b05c1 0x11ec24e4a2f80b2 0x289c3c54a318d3a 0x175c37f8678944f) (w 0x28ce37c85d68dff 0x28d645381bd0345 0x220a51bc4451105 0x1bc437c4a39886e)))) (q (q (q (w 0x28f62eb8a3b8dde 0x194c1774a3f8b72 0x168413980da8ca7 0x16e437786f10dc2) (w 0x15bc1ee879b086e 0x288a520c55907aa 0x11b423884370706 0x1bbc3b083ea9447)) (q (w 0x10dc52085b9016a 0x1d862ac856f0f36 0x98e251826307d5 0x1a5437b86a90ce2) (w 0x16ea520c6930d16 0x11cc2774a438dda 0x175c48286a6948b 0x1a9e3ca84ad093a))) (q (q (w 0x2912069c0d30109 0x22d42dc4905837a 0x15bc3cd843708d6 0x13451a4a458ab2) (w 0x11aa51ac55309de 0x127243fc6f510fe 0x12b41c185230d42 0x291e34a86788d43)) (q (w 0x28ee2eb8a3b0b7d 0x43c33a80b507d5 0x11742eb86fb0dca 0x1e040d088a69493) (w 0x13bc51a8a4905a2 0x16243bf87490aae 0xcec05c8a12946b 0xfac1f3837b06fe))))) (q (q (q (q (w 0x199c33c837506ee 0x292445080590d2a 0xc143c687470f06 0xab2524c45d0ccf) (w 0x292416887811286 0x1dfc51a855309c6 0x1d2436587610b12 0x1e1c182845d09e2)) (q (w 0x17e438047618f32 0xa7e2eb829f1287 0x161c2be87610f15 0x27543c887890f0a) (w 0x1b2c3c547618e92 0x37c0bb813a93ab 0x9cc255850b0a6e 0x21ec2d0859d0f2a))) (q (q (w 0x16e437786f10dc2 0x1d24522843706f2 0x15cc2ac84f10f1e 0x15bc3cd83dd07aa) (w 0x15f43cc87910f16 0x27542c389d70f12 0x42a1eac57d0b0e 0x3c0558573814e)) (q (w 0x43251ac7490dc3 0x28d44cf8a45809e 0x292e13982e0946b 0xb143c04a4d83ce) (w 0xf5451a8556949f 0x18ba51ac76109c2 0x99c380862f8c8e 0x1d2447b4a518bae)))) (q (q (q (w 0xb4415c8a3a91ef 0x1c9c2ab88a70f02 0x10aa529c43107b2 0x294e4e28a5311ee) (w 0x15bc21580ab0aad 0x3c529879b0892 0x161c3bf8a35068a 0x1d243b084e10b12)) (q (w 0xc1435044e189e2 0x1a863c587950f0a 0x1c9a3b0c2b90535 0x1bd437b86ed11d6) (w 0x3d43c082d10bae 0x27143c5879b09e2 0x15bc1ec83d50856 0x161c2c4877f0ab2))) (q (q (w 0x28d64ef846a87ab 0xe0c3c24a538a46 0x12b450f8a5314ab 0x1e2c3c884f10f2a) (w 0x2966060810a94af 0x154c27781a30546 0x296e28580030e92 0x1ac52ec0570111)) (q (w 0xde41c287070422 0x11cc5248a4108d6 0x1e141828a5b0aae 0x16243bf80030f22) (w 0x141c3cd84370a16 0xf544eb86cb14ae 0x161c3c3857d0f32 0x1e243c582f709c2)))))) (q (q (q (q (q (w 0x295e0be82e09493 0x292252dc20d0a6e 0x138400182f7068e 0x19cc35182629493) (w 0x43c01180d884c7 0x241428d4a5f8182 0x1e44278878f0d42 0x13bc15181a28d43)) (q (w 0xa9c3c042a38aa6 0x175a482c2af0572 0x1bbc37886f904c6 0x24143c283050b7e) (w 0xa8c2ab847309c6 0x6a436586a10a16 0x10c43cd87270f16 0x1d24217842911ea))) (q (q (w 0xc3c882f709e2 0x161c3c385890efe 0x13841ea857d0f32 0x3d452c42639492) (w 0xddc02c89768547 0x175c37e86cd0cca 0x1d24151878105a2 0x271418282a38efe)) (q (w 0x292413183330f0a 0x13842c485870f0e 0x18bc13542638f22 0x98e2c2826287ab) (w 0x13863cd85dd0f15 0x21ea131ca2704c5 0xe0c52946a1911a 0x1e2c2ed84370d96)))) (q (q (q (w 0x1e643c48785095a 0x161c2be842913ae 0xda41b084f10f22 0x14343cd85090f2a) (w 0x16143c7826305fa 0x1bbe469846e84c7 0xc14291866907cd 0x1b2c3c285e30706)) (q (w 0x106c07e87268cd3 0x1bb43408a230b7e 0x19d437b86e50d16 0x1e1418283e70ce2) (w 0x1be607a87808de3 0x1922446c8950bad 0x11ec17786990dd2 0x21ec24e83810aca))) (q (q (w 0x1b1436f86a90a46 0x19c433c86f70d2a 0xe0618284ad07ce 0x148a324c4ad0939) (w 0xf9c1be867510e6 0xe0625683050702 0xbba141c2830efd 0x2954235464d8c9a)) (q (w 0x21ce22287268cf3 0x1e144e289d50701 0x1d1c3c1850d0f36 0x1e4427884cf0f1a) (w 0x1e543cc8a250f0e 0x1e1c27886688703 0x1e443cc8795095a 0xbf41d789d70f16))))) (q (q (q (q (w 0xe5429d878f0702 0x15f42c3858504c6 0x1b2c21b86f08703 0x28943c3879109e2) (w 0x1e244eb878b0f32 0x14243cd82fd075e 0x161c2be83810a0e 0x1e3c13183950b0a)) (q (w 0xe0619984ea84c7 0xb4437c450d8302 0x1bc605a810e8cd3 0x1a2451846f980b2) (w 0x450985eb095e 0xfac19d83a1002a 0x19c4434837507ce 0x1a5437b86a90cbe))) (q (q (w 0x115c23586930d16 0x22563c28383060a 0x234e1f5891508d5 0x140a328c65105dd) (w 0x59c26045038366 0x175a0b3c49d0946 0x84438344c190fe 0xe841cb8a0490ff)) (q (w 0xdc41f384b30036 0x197c338849d0946 0x1a2c34a86f70d52 0x178423588d30d26) (w 0x105c1774671860a 0x1a0a349c3ab082f 0x3e421746838d2a 0x23d64a185d68d2b)))) (q (q (q (w 0x1e42482ca0d10d1 0xb443c046a78d4e 0x25de22485c69287 0x13a42738055068d) (w 0x23d647a829a938b 0x25c259837b0d25 0xfac1f3849d06e2 0x1b3433a86a50cca)) (q (w 0xc1437d86fd0dca 0x19d64af86a48ccb 0x1e6a349c5e10f15 0x10c421b86a58b8e) (w 0x1d1c3c186710d9b 0x27fc20d46718f1a 0x11cc33846fb8bae 0x1e144e2838312bf))) (q (q (w 0x1e441318795082a 0x1b2c17b87990f0e 0x27562c3857d0f16 0x10543c2895f1389) (w 0x275e255853292bf 0x27543ae837912bd 0x1e1c3c882630f1e 0x1e2c36582f70f32)) (q (w 0x24124afc5870afa 0x10c43c283050706 0x2416217842b0666 0xc142be86a70f31) (w 0x27563c885870f0e 0xccc05582a3001d 0x11cc2738557133e 0x19a43a4830513aa))))))) (q (q (q (q (q (q (w 0x15f43658795120a 0x1dfc3c885870f0e 0x1e2c13187850b12 0x2872482c95f0f12) (w 0x10c43c2846b060a 0x19a4217842b0666 0x10a4218846a93ab 0x199437b83330d16)) (q (w 0x1e0c23985d70dea 0xef43cc853b0f1a 0x15f4365878913aa 0x16243bf85870f0e) (w 0xccc15186e0877b 0x13a4273855700aa 0x1e242c48749077a 0x1e442c38787060a))) (q (q (w 0x24143ae83790f0a 0x98c3c7878b12be 0x1b3444a42a38afa 0x133c3c687470f06) (w 0x1e443ca834f0f0e 0x1e1418286a6869f 0x27e4273866908e6 0x1e441a787890686)) (q (w 0x19c43c4434f8f0e 0x1e14273842908e6 0x1d741bc835d06c6 0xbf43c586cb069e) (w 0x98c29d878f0546 0x1e1c2c4877f0f22 0xa8e2be87990b0e 0x21a21a7c30506e1)))) (q (q (q (w 0x198c3c283bd860a 0x156443d86e30dca 0x111423546658666 0x197c37b868b0e4e) (w 0xccc3c2830506e2 0xd7417e856f0f36 0x19943ca875d06f2 0x152c273878b0d96)) (q (w 0x1e44131878f0546 0x6a42be87990f0e 0x15f43cc86930b0e 0x12c08742a38b0a) (w 0x24041f3465f8216 0x11fe091847e8ccb 0x15ea11dc1210475 0x48c241457b892a))) (q (q (w 0x8e609082388907 0x69a0d1c11f0345 0x47c0d241a7823e 0x57608e815c834b) (w 0x8da2bcc4950af1 0x48411a42378242 0x145e2498516846b 0x133228dc4930a35)) (q (w 0x48c4e644cd8922 0x19c609189d28cd3 0x64a240c1230901 0x177c43d4193822e) (w 0x12f624484bc8d4f 0xd022b5c48d0ad5 0xb9c19f434185ce 0x12fe24484be867f))))) (q (q (q (q (w 0x5322b4c48d0ad1 0x122c282414d822a 0x140624585008a0b 0xe9a1d5c2e90755) (w 0xba41d443a785d2 0x64608b81908753 0xc32187c2e5061d 0x46c23c430d85ca)) (q (w 0x11de08d847688f3 0x1d3223dc11b08f5 0x1bc47846cd84fe 0x1b8e22a8a168dc3) (w 0x24a237ac5df1155 0x9fc49046f79236 0x179608f85e48e93 0x1972228c5e308a1))) (q (q (w 0x9fc496465d85ce 0x45e08b81848e9b 0x28120c2c4571421 0x115451c487b85ce) (w 0x22ae1748a12912b 0x2862469c45711a5 0x47c4ee48f188aa 0x24162ea8a409203)) (q (w 0x22f5c5eb0001 0x17a400045ed8bda 0x862fe80208003 0x49a2f4c609024d) (w 0x183409345fd8c16 0x49e30781268c13 0xbba305c64b05dd 0x196419142ef8c9e)))) (q (q (q (w 0x183638085d68647 0xc8a2ebc6fd0bad 0x191c30343238dca 0x8632380208c0f) (w 0x1952307c6e90d31 0x1ba430146478dd2 0x185637486148c07 0x17f2305c6eb0c15)) (q (w 0x1b7432645fd8dba 0x1936361869a8c97 0x1862309c6c30c25 0x1b0c00046198d86) (w 0x182636186088003 0x19b2177c6c305dd 0x1a242f5464f8d12 0x194634486508bd7))) (q (q (w 0x17b2321c6450c85 0x47400745ed8c8a 0x4b6096800e823b 0x3a091c123001d) (w 0x484007411f823e 0x4ae095800e8243 0x3a322c765001d 0x1ddc00746558ed6)) (q (w 0x19b63b9800e8cb3 0x3a344c725001d 0x1dbc00746998ef6 0x3e382800e8d37) (w 0x4ea003c0070275 0x3409d400b8016 0x4ee1758478801b 0x11ea23bc2eb08ed)))))) (q (q (q (q (q (w 0x121c09d447985d6 0x11de24384768277 0x120a23cc48708f1 0xb14492447b891e) (w 0x1b0e16989788907 0x194236ec5dd1129 0x1a9a372c3fd07ee 0xce41a746658cca)) (q (w 0x1ba633f8660869f 0x1d82141c2d10505 0x1c09046eb81ce 0xc7447246fd8016) (w 0x1c1602881a48e03 0xab415481b90349 0x1d9644685268e4b 0x175a3aec5110eb9))) (q (q (w 0x1e4c3ca8a0f0d6e 0x172c0e285168ed7 0xc1c18089868edf 0x1dde02681a48ee7) (w 0x2c006800712cd 0xa2c14282070ef7 0x22563c782dd05be 0x28ea48dc00501f5)) (q (w 0x24863c9879509e6 0xb7a3b2c4f30ec9 0xc241ba4925855e 0x21ea496c05f1253) (w 0x106c20e895f874a 0x1ba420c497988ba 0x274e48b86a2939b 0xfa246cc8d90835)))) (q (q (q (w 0x16f24a7c41b129e 0x2d41f649d58dda 0x27e613982dc93bb 0x1e3c143828d0ef5) (w 0x39c46c85bc93ff 0x13442dc48d98572 0x134648b84190a86 0x106a141c2830f01)) (q (w 0x14fe2de86eb0a7e 0x146a502c6f705b9 0x9cc16d4a0d837a 0x12e40d888e49423) (w 0x149c2dd88a9096e 0x284e36286ed0a46 0x1afa50bc0290239 0x6d450cc5010ca2))) (q (q (w 0x288e2c58790943b 0xf9c26c86b70ced 0xe7c19c830508ea 0x2896035810e8cef) (w 0x27664ec80c712cd 0x239246cc43b11b1 0x14a2472c4ff09fa 0x9cc2cb82e103ce)) (q (w 0xb740df82128b2f 0x165c2d14a2785c2 0x1b7c2ce86c50dbe 0x28c607089ca8b2f) (w 0x16ea51cc2af05b9 0xb0c16f4a3b922e 0x148a524c2071483 0x13cc291488d911a))))) (q (q (q (q (w 0x1dbe3b785c694a7 0xa840d14a618aea 0x2996285853294c7 0x14fe21d80e70a7d) (w 0x1a962ac855b0d49 0x15ea533c2550b99 0x79c16f4a6984aa 0x171c53485cc94d7)) (q (w 0x29b61af84e694d3 0x137c26c81af0a09 0x1dee3c7877a94df 0x105c1d44a718596) (w 0x1e4433387868753 0x16242c285870efe 0x199e3c487850f2e 0x2802539ca1f0f15))) (q (q (w 0xdac2354a018672 0x19fc46383e70832 0x239c51988a111fa 0x13061c184c094eb) (w 0x167453bc16d0979 0x11d429e888114f3 0x1af453788e710e2 0xe6c305864b0d5a)) (q (w 0x28cc4e383391402 0x141c108853494df 0x1c1c537879314f7 0xde41bf837b070a) (w 0x1e3445088c708d6 0x13043ca879b0f06 0x21fc29a4a6f8f32 0xe4a53ec379070a)))) (q (q (q (w 0x29cc5374a7f8422 0x1362537c7850f16 0x141c3c9833908ea 0xe7c53a4a8189e2) (w 0x1e2c53786669507 0x29f423746678f12 0xb84145877a94df 0xb7c1668a7d8596)) (q (w 0xe0c256852903ce 0x1644948978950b 0x11a445d88b701c2 0x2a143ca8a8114de) (w 0x231c362858b0f22 0x21f433f89c7119a 0x1d1c3c68a331142 0xffc1fd84010f0a))) (q (q (w 0x1e643658789143e 0x1e5c2c386ca9253 0x199c3cd892912f3 0x17bc36046678f16) (w 0x24a61e989c08d83 0x83e10782090ef5 0x167a4e0c92914d1 0x29be25c852902d2)) (q (w 0x15142cf84ad08ed 0x29bc09382410486 0x13fc27e86510d3a 0x10041ff85b90b7a) (w 0x260443889170bea 0x239c51985d70982 0x16e2540c3830ab6 0x156c5408a8789e6))))))))) (q (q (q (q (q (q (q (q (w 0x2a265198917086e 0x1e6454484150ccd 0x2a263c687830e8e 0x156c2de82af1129) (w 0x28cc48b86671517 0x6d428046678f32 0x1e52280c5b90b7a 0x199e54484150cce)) (q (w 0x1512544c21105bd 0x287c3334a8d88ee 0x2a1654287908ccf 0x1e5a4bcc66712f1) (w 0xa143bd4a8f8b0e 0xc942984a918516 0xcac2994325864e 0x84429b43278a6a))) (q (q (w 0x2a3a54ac4ab1527 0xfc1bb4a978cce 0x6c43d8461083a 0x1a7423c83eb0946) (w 0x11ac1bd86511246 0x1d4433f88cd118e 0x239c51988a111fa 0xc1453a83970742)) (q (w 0xc5c2c287911533 0x1e0c3c684cf04c6 0x1e1c33387970e8e 0xdda131c979152e) (w 0xc1e18383eb002a 0x1141bf837b1156 0x231c20e84dd08d6 0x23f433f89c7119a)))) (q (q (q (w 0xce44738a331142 0x1e3427882630f26 0x2a5c3c38a750e8e 0x11f43c8426392f2) (w 0xbc418b89c51532 0x1e0c3c684cf0546 0xe543cb84150e8e 0xc1409d42a394ea)) (q (w 0xfc022837709be 0x248c34e830708c2 0x11ac1bf837b0ca2 0x271c46688c7083a) (w 0x28cc45088fd0cfe 0xa8c3c9833911ce 0x29d41d0839704c6 0x1e0c3c68a970f0e))) (q (q (w 0x98e4bc86670e8e 0x16742d182450ad5 0x98e50f82628547 0x141c183c511140d) (w 0x4c12f814c8743 0xdd425085a302ca 0xbbc1bf84b30646 0x1d443c1878d0c26)) (q (w 0x21cc3cd401390e2 0x10c43c483a1029b 0x239c47e83e7072a 0xd4c1b84165860a) (w 0x83c1c9425f86ae 0xbcc17b85310a66 0x9542ce84ab14d2 0x1e642e685c70ab2))))) (q (q (q (q (w 0xe1443f8538841f 0x542f6432386f2 0xe861ba83710086 0xfac1f380970646) (w 0x1d1c3c383050d96 0x12ac25986530f06 0x83c3cd855b0b3a 0x4c33583ab0a76)) (q (w 0xf0404b816504be 0x21c446683e707d6 0xc1447388a111fa 0x98c3cc87830f1a) (w 0x4e36587870862 0x4940b6856b1101 0x1ab436d82a3097a 0x239c438860b0ca2))) (q (q (w 0x156416585ca824b 0x12ac262859d0ef6 0x1c1c21882110a6e 0x239c43887910a26) (w 0x25c1d5416586f2 0x1e5a191c3e707d6 0x12ce3c8847d8b0a 0x12cc2ad8a7913f5)) (q (w 0x1e6c21e860b0d5a 0xdfc1bd838502ca 0x1b2c3cc87830f1a 0x239c43880130a3a) (w 0x84453e889482cb 0xe8225ec1130e0e 0xc041f383eb0746 0x111c34286870c96)))) (q (q (q (w 0x144c25e87268c27 0x199e45088c708e2 0x25c1d583a10cdd 0x28e21d5c3e707d6) (w 0x27ec2dd866f84e6 0x199c3cd84b30ab6 0x4c365879902ca 0x5962788a33122e)) (q (w 0xc061bf83010755 0x14743c688730249 0x23f445088cd0602 0x4963c1874711ce) (w 0x4941d5c4430e4d 0x14ec107814c824b 0x10c41318799024a 0x21c400986cb0f0e))) (q (q (w 0x1c9a009c16511ce 0x4e0098125887e 0x16820a6c4170645 0x16ea0b2c59d14ee) (w 0x49c27f85270362 0x1a7423b8545047e 0x29bc2ce84b70ca2 0x21c44c0855b13f6)) (q (w 0x17d4519891711ce 0x16cc2ce44178bae 0x105c23e46678a46 0x1d1c3c1878d099e) (w 0x6c415d44178f22 0x27ec2dd8a130486 0x22a40c8447d8ab6 0x136c19e81ad024e)))))) (q (q (q (q (q (w 0x149c23e813b0ed6 0x1e3420b879309e6 0x271c43e87470f06 0x175c2fa8a33122e) (w 0x18fc256869d0f2a 0x12dc32586510c2e 0x110421e86670972 0x21c43c1878d088a)) (q (w 0xe0c2eb85f511ce 0x82c3bd41ad8f2a 0x23a416e82e10596 0x1c9c20bc1130e0e) (w 0x1e6c218847d84e6 0x49c0d58a908c2f 0x1e343098651082e 0x1e6c21887470f06))) (q (q (w 0x157c25c83ab096e 0x23f430b88810b46 0x11c446688e710e2 0x184e1c188a1118e) (w 0x111e3258685088d 0x8f414588e90ef5 0x111c36d84170ad6 0x10c43c1878d0ca2)) (q (w 0x185c44083ab0f36 0x1d1c3c186130602 0x11c446688e711fa 0x1e541c188a1118e) (w 0x1e1c3658013035a 0x4e09282630f32 0x15142a1809d074d 0x14241a184e6813b)))) (q (q (q (w 0xdc40218340824b 0xcc01741ad86ea 0x23dc067806b0622 0xdac38384a3027a) (w 0x111c25e8471070a 0x15741998337085a 0x1e4423a854309b2 0xeb417e83170b16)) (q (w 0x14443c98a07072a 0x83c27885070a26 0x1e643c1878d0f1e 0x26043a880130862) (w 0x28cc4e388e710e2 0x21cc3cd88a1118e 0xbe29d82630f12 0x1e6c218847d1101))) (q (q (w 0xce45088c708e2 0xc063938a91082d 0x156435285cb038a 0x11c43cd84310066) (w 0x1e5445088c70706 0x2a3c4398799005e 0x288c009402f8026 0x14a41ad85028067)) (q (w 0x10aa188c4ad0a46 0xf3c0dc834514c6 0x29a42e684e709d2 0xc443ca85070c52) (w 0x1e643c1878d099e 0x125c4e8879b0862 0x49c0c38a4e862f 0x127c278814309b6))))) (q (q (q (q (w 0x157c2ca86a50b96 0x248c1f7809d0ab2 0x1d1c3c1878d0ca2 0xd4c26c434188ea) (w 0x163c3bf43ab86b6 0x1d441ef87990682 0x28cc4e388e71302 0x1e4c23a83ab0f26)) (q (w 0x271c2fa8033062e 0x21cc3cd8a330bae 0x1e2400984310a76 0x118c1ff840104c6) (w 0x161c3cb8799005e 0x84417140138026 0xbe2de8273055e 0x24aa019c9fb0ab6))) (q (q (w 0x1e6c39384bd0412 0x11ac1c287070066 0x22844418917118e 0x13043ca87991466) (w 0x82625980338026 0x28cc48b802f1101 0xbc2b2814c805f 0x1e0c3c68209060a)) (q (w 0x1e543c382630f32 0x239c47e80330982 0xe14383837b06fe 0x4c45088c708d6) (w 0x12f416688948067 0x220c019879b0e4e 0xce00984c10f2a 0xbe017855b151d)))) (q (q (q (w 0x3720a6c307041d 0x244401c840b018a 0x11d42a18395029a 0x9cc25588af0f26) (w 0x1e643c788810b3a 0x1e4447388711302 0x17220a6c53b0b16 0x1c9c25e8513059a)) (q (w 0x1e6c547814d0ab2 0xde41c28707005e 0x228444188c708d6 0x4c3cc84c10f2a) (w 0xbe13187890066 0xce2de88b508d9 0x53632886bf0a01 0x1e5c51989171515))) (q (q (w 0xbc36580130b0e 0x6e40d142098f32 0x83e21585cd0542 0x244419289d907e1) (w 0x29a2107c78f041e 0xd1410783ad0842 0x274427384e90686 0x1362107c5070b16)) (q (w 0xc1e2f4833709f6 0x137c27d80410321 0xdec19b837309b2 0x884335861905de) (w 0x1e0c3c68545013a 0x64618389228083 0x259c111803d08c1 0x2d405f80c714a2))))))) (q (q (q (q (q (q (w 0x29a205fc7470f06 0x136415684f10846 0x1e0401e833d1202 0x854111822108c2) (w 0xfc41ca83ad0a92 0xc240a18191017e 0x157c24e849f05fe 0x1dfc02085950b32)) (q (w 0x162c3c884750b1e 0x1d444c089c7119a 0x1e4c4738a331142 0x1e343c78797041e) (w 0x10041f987470f06 0xbc36583ff07f6 0x1e6c13187890f32 0xbc36585870412))) (q (q (w 0x2fe2c586ca8083 0x133c540879b150a 0xbc3a387830f1a 0x4c2eb85f50f32) (w 0x31e3cb80410f2a 0xba0c8c55b150d 0x6443cd8a85017e 0x1e643cb80c70f26)) (q (w 0x175c2fa8a33122e 0x161c02087950026 0x10b2009c02f0d96 0x2f44b3402f868a) (w 0x2fe07a842c8083 0x31e17882f30899 0xaac104c2490471 0xcb4457420f855a)))) (q (q (q (w 0x2b41dc42638652 0x18d416f4307885a 0xc9618283e6862f 0xd0615481b70e09) (w 0x248427982af062d 0x175c2fa87950f26 0x3744ae80de862f 0x13f429143ad85ba)) (q (w 0x10b21bec37d079f 0x2405684178692 0x2ca210ca070772 0x27e06e80df013e) (w 0x2522009c0130f15 0xe544ee4447918e 0x1d8223ec42b0216 0x3d43c087270442))) (q (q (w 0x160c3bf847d01c2 0x239c51988fd11aa 0x1e4223ec013060a 0x1e5c009847d0afe) (w 0x1ac47b447d8f36 0xfb405a810b021e 0x1c1c35781670a7a 0xdec1c28651029a)) (q (w 0x231c1fa83f908de 0x220c47e8751122e 0xc144738a331142 0x1e3428e857f0f22) (w 0x133c00985930f06 0xe0c22388a0829b 0xb820a6c14d0f2a 0x1c1c14781678422))))) (q (q (q (q (w 0x1c9c259c113088f 0x10c40a68013097b 0x28320a6c7970f36 0x13ee27384ef06d2) (w 0x43408780c111ed 0x1e44182837500b2 0xe0c2eb88c90afe 0x4c23e814d0f2a)) (q (w 0x15fc009414d8f16 0x14062c0878688fb 0x282a0a6c013029a 0x6e417e877b098e) (w 0x13a42ba85770686 0x141c31485cd09ce 0x174449145038f1e 0xc141a981ad835a))) (q (q (w 0xf141c183bd07f2 0xe0c23784710a02 0x232446385030f2a 0x1e444e885d71142) (w 0x1e243c1878d08fa 0xc02281c013099e 0x2282180c50311d2 0x131c45745038bee)) (q (w 0x14f61bc83830f2a 0x1c1c01c828f0759 0x17de235811307e6 0x2284463853d08de) (w 0xc0421889110e4e 0x1e2c009878f029a 0xa3c170414d8f12 0x4c1c284468603)))) (q (q (q (w 0x21cc23783830f2a 0x111e3cd88a1118e 0xae423788b50b7d 0x19c020453d888a) (w 0x1c1c085810d004e 0x111c3c54041870a 0xe0c25e8794888f 0xc5a309c013097b)) (q (w 0x184c43987270966 0xdd218bc79b0026 0xc5c22344b380b2 0x23b218bc14d0f16) (w 0x10ac21683950666 0x184e2c1877e888f 0x17ec2a246178442 0x3d43c086170536))) (q (q (w 0x23544e3844701c2 0x11d44738a331302 0x1e4c3cb847d0f22 0x53418b87890026) (w 0x1c9c30b8760829b 0xc5e07080f50f02 0x1e6c009846f0082 0x22844638a3311aa)) (q (w 0x43418284b28083 0x10425e83171176 0x28cc2eb88d51192 0x4c3cd847d0f22) (w 0x131c54940418862 0xe0c1c287950e0e 0x4c218846f06f2 0x17da18bc8a1118e)))))) (q (q (q (q (q (w 0x22844638317097a 0x10c402089110e4e 0x1e5c009878f029a 0xbf2020c7890f16) (w 0x11aa0a6c409080a 0xbf218bc43d07ea 0x21aa202c411081e 0x10a2204c3d306c6)) (q (w 0xd0c50d4307860e 0x143c16485cc881f 0xaac0558238888f 0x26042a144b3854e) (w 0x272c1f644bd91ce 0x3842bf8791060a 0x228452386830836 0x10421b839f0026))) (q (q (w 0x17de3c5879b0f2e 0x17dc3c385810025 0x185e53980408bef 0x12843ca84ab115d) (w 0xe8400d83790706 0x24c19a865310f6 0x10641f683f907ea 0xe7c1828a830836)) (q (w 0x23343a387830f1a 0x1d444508683148e 0x6e3cb804111ce 0x140230cc5770ef5) (w 0x11f43c886170036 0x6e009878b0bee 0x185c500839f0a01 0x6c3c987970026)))) (q (q (q (w 0xe6c4af401b8082 0x2d407081088083 0xe7c192447d80b2 0x294a280c6ff064b) (w 0x3d415545f78706 0x4c2be801a8c2f 0x6e0f382e28027 0xb6a171c5130b91)) (q (w 0xae429f46358586 0x18fe0de81a28a7f 0xcfe49185d1067d 0x17222e8c57505f9) (w 0x298417e46678a1e 0x1a162ac85ac8cd7 0x27a343c9df0a4d 0x7418746a582ee))) (q (q (w 0x104a187c3e907ce 0x98e28382631252 0x29c2305c60b0cad 0x50c24f4657859a) (w 0x195c2e546ad896a 0xa0614082dc8d7f 0x15a632886db0ad1 0xb7416f82050ded)) (q (w 0x1a0c20e46ff858a 0x9cc13247619142 0x8d612482348ed7 0x282a435c25505b9) (w 0x8cc156487f898a 0x1b6e32886da916b 0xea476c3fb08e1 0x63c26f48f78106))))) (q (q (q (q (w 0x248636f859c9203 0x29a2494ca470dad 0x145a495c2f70a22 0xe7c1f4494985ee) (w 0x257e1cf83e692bb 0xa724bcc0c90215 0x4c3c2463b8c76 0x276632b82dc8027)) (q (w 0x13242d586570b91 0x1afa4eec8af0a0e 0x172a35fc4c90b56 0x8343bd86570aee) (w 0x1afc29885370a26 0x195c1b485c88d7f 0xcb426485ab05fa 0x1e42196c3d30f1e))) (q (q (w 0x5343c3857f0cee 0xcb429884f10a22 0xfcc4ee87930d7e 0x1e542f087990f1e) (w 0xcb62ee879b0bc6 0x17342e585110ba1 0x1e3c26384c90cae 0x1dec2bb85ac898f)) (q (w 0x14dc289820d13fe 0x81c30c45ab8a62 0x174632b85350b92 0x144c29689ff05b5) (w 0x16ac26486570ba2 0xcb42be87968b57 0x1e542f087990b56 0xcb62ee879b0bc6)))) (q (q (q (w 0x17462e68a0b0cad 0x1e442be86770f2d 0x5343c987870afe 0x174427885110a0e) (w 0x1e3c1f98409098e 0x178c3ca85e10f32 0x53619685dd0f36 0xd8c2e483d905f9)) (q (w 0x14ac26484c70cae 0x1722195c78f0656 0x81c32b877b0aee 0xb6a263c5331416) (w 0x144c4ff85ad0b86 0x53419584c70a5e 0x17843cc8785065a 0x17743cd85e30f2a))) (q (q (w 0x1e020a6c7890f16 0x27fc2d6432d8582 0x15c42e4452b8b82 0x170e2fc829c8b83) (w 0x195a0a6c14d0025 0xcac2e585ad051a 0x178420887988c33 0x1e643c786bf1222)) (q (w 0x1e6c2f187950bc2 0xf2c50344118bba 0x131c288850705fa 0x104419484090656) (w 0x17743cc87950f36 0x4c3c785e10bc6 0x1e6a194c78b029a 0x17743cc87950b56)))))))) (q (q (q (q (q (q (q (w 0x4c3c585e10bc6 0x138400944118652 0x141c2c0842089c3 0x15b42ba85d10a22) (w 0x14aa210c32b0c32 0xcac21084c70a26 0x4c3c585e30f2a 0x53427084110652)) (q (w 0x5343498798829b 0x94416e40138026 0xca60e085c8829b 0x1142195ca350a51) (w 0xef2208c38d0d0e 0xb4430944218666 0x2392263c2c10f02 0x158c2b08791095e))) (q (q (w 0x245c29485bd0afe 0x1044348868d0bea 0x1c9c222811308da 0x57c1058707071a) (w 0xb840f381bf0ef6 0x1d1c3c1878d0f2e 0xfcc3cd87950ba6 0x104600984c7055e)) (q (w 0xca263c4450065 0x1042019c4450226 0xa3c3c582dd0afa 0x1634168877e8823) (w 0x1a9c16087910f02 0x1bcc10588710ef6 0x111401985bd0e0e 0x4c2e9855b0e4e)))) (q (q (q (w 0xcaa270c1bf055e 0x82c2228707071a 0x1e04160877b0e4e 0x1e443bf84ad05a2) (w 0x13843cb85850b12 0x6fc0f380130ba6 0x138652a85268657 0xb741f9832b05c1)) (q (w 0xcae3ca87990f16 0x1382288ca550a51 0x12dc2b3856511ca 0x21c42d185a10972) (w 0x1e34348868f0bea 0x4c2e987470f06 0x4c2e9867889c3 0x1c9c22284e10a57))) (q (q (w 0x9cc1f982df03ce 0x14842d145758f2a 0x245c43884e10b7e 0x14ae295868d0d1e) (w 0x174c1578727088a 0xcac2ba82730026 0x1e6c3ca84110f32 0x2392195c3f30f16)) (q (w 0x1442208c5670aca 0x12e42d181690ba6 0xb4419645118ba6 0x160c0bc877f0ef6) (w 0xb7417081bf0b5a 0xe2c25b8528865b 0x144420845758ba6 0x156419687990aea))))) (q (q (q (q (w 0x245c43885bd0b7e 0x1a44346868f0bea 0x174c3a387830f1a 0xb7415782e103ce) (w 0x4c2e986790026 0x31412980da8a23 0x15d4208815f0ef6 0x156419687990d96)) (q (w 0x17d448b85bd0b7e 0x1e0c3c686910d1a 0x6fc0f385d30e8e 0xb7443982af05c2) (w 0xe34510846e82bf 0x9543bd820b0e0e 0xb840df85d3065a 0x289a196c01305ba))) (q (q (w 0x37408781770106 0xcb436580c50107 0xb84439851102be 0x106a0afc7950026) (w 0x57c3cd432d81ce 0x19e20afc32b0f16 0x79c147879909c2 0x9cc00985d305be)) (q (w 0xa0c16189fe89c3 0xa0c29587988507 0x4c2e984e1055e 0xa0e3ca887304e6) (w 0xfc406c83d10165 0x3c44b3802b0046 0x31445d8931021e 0x9fc3bf82d10f02)))) (q (q (q (w 0x1e6436583fb050a 0x57c0098283051e 0x57e195878b0f36 0xaaa141c4390e51) (w 0x44c394432b8336 0x14460ce82ac89c3 0x78a295c0c51225 0x304481457583fe)) (q (w 0x174615c85be8b57 0x184e25b84b911c9 0x1ca430cc1130f4d 0x6860d082ac8caf) (w 0xab233bc0f5085d 0x240a33cc2ab0492 0x1a1e3d5800d0016 0x1c22347c55b0a85))) (q (q (w 0x8040ef4693870a 0x1b2e21c88f08d7f 0x77a343c0070d0d 0x80429b44a7894e) (w 0x1e1603681e28e8f 0x3bc088c0bd0221 0x257c1cf89508f13 0x1e4e438859c8f1b)) (q (w 0x21ce086806d0e11 0x22ee23f85570b21 0x254607880ed1205 0x13bc2748361068d) (w 0xa8e36d82a293bb 0xb82343c7ab0d0d 0x277e10586db8516 0xaa24ffc28505b9)))))) (q (q (q (q (q (w 0x162c4894a0d8466 0x57250dc57f1427 0x21c43534a1f82e6 0x288e0a981de9443) (w 0x28d616182c10d0d 0x28e615580ab054d 0x1dfc3d0806d0d25 0x293e1c187a08d27)) (q (w 0x294e3d883870e11 0x2956142828b0d0d 0x8e2530c2210a89 0x9c0904a638496) (w 0x7dc4b74a69814e 0x18940e84a71825e 0x1b440c5887694e7 0x29d61ae839290ef))) (q (q (w 0x43a4a3c0cb128d 0x33c46e4a77819e 0x29f60cd820e94f3 0x2a0608f811d03c9) (w 0x26aa541c18b1051 0x2a0c3e049ab81e6 0x26c64d882989507 0x18fe277863f09cd)) (q (w 0x5060a481411325 0x151a0a4c1ef0e15 0x13c42754a858442 0xb94305830c950f) (w 0x2a2e4cd85468c17 0x992547c625039d 0x81c31a4a918442 0x2a6603081d2952f)))) (q (q (q (w 0x1faa4d8c9b103a9 0xe3442c4a9b870e 0x33406488be953b 0xee41e6842c953f) (w 0xf341dc46958d2a 0x2a8e0a388269543 0xa62552c0c111b9 0x2a9e16882170566)) (q (w 0x1722554c4750a89 0xd842774aab858a 0x2a8c3d3436189d2 0x2ab6222846c9547) (w 0xdca557c50b09d1 0x178c5144ab18706 0x27ce4f9860c9453 0x174c21c86ef0839))) (q (q (w 0x7fc38e46ef8baa 0x2c00386589567 0x7cc0034ab5907e 0x1c46f4ab783f2) (w 0x237a55cc7c50016 0x1bc4618abb85a2 0x724085810d0182 0x2afe038810e957b)) (q (w 0x2aec4814ac18182 0x1efc16887a49577 0x2b040798aba9587 0x3bc4974ac5957a) (w 0x250e16a8942958f 0x250c36682d30efd 0x14d43d84ac984fe 0xdca565c379070e))))) (q (q (q (q (w 0x1ba62ea841d0dd2 0xccc19c89750f5d 0x1640e28acb0dd2 0x10ec07381b903c2) (w 0x1ca43db87a10e12 0x78403682cd0d9a 0xb0c564827f0372 0x4740ef497585be)) (q (w 0x2b2e0058007023e 0x2b360cd806f03c1 0x2b0456687671595 0xfec4784acd9262) (w 0x77c0258a1691e3 0x29045664a1783c2 0x1dea520c28b050a 0x2b3651a82c305aa))) (q (q (w 0xa1413f8a4105be 0x2b2416f4a418516 0x24bc55e4ac99482 0x2af40dc8a16957b) (w 0x290456482df14aa 0x25d45614acf84fe 0x295455e8acf01de 0x25d613f8a411592)) (q (w 0x161448b863d0f99 0x11bc0ef868d02ba 0x1eec38583850226 0x174c00281e100da) (w 0x2af450b84450baa 0xb7c15781b90e56 0x2b3e0068ab8957b 0x1f043a687cf157a)))) (q (q (q (w 0x2b244ba82d10f8a 0xa3c142827f1482 0x7cc3bf474d8516 0x9fc16882d314aa) (w 0x4240eb8a3892eb 0xa92520c0bd01da 0x4340eb806f0242 0xa9a152ca411582)) (q (w 0x2b04078811f0242 0x1d2416b8a41054a 0x1722152c74d12ea 0xa9c11c815f0a9a) (w 0x70451c88950baa 0x1eda44ac77b036e 0x2906218843b0b9a 0xccc19c84eb0f5d))) (q (q (w 0xe1c16a80610dd2 0x1e943948a410f42 0x1c2415580e101ea 0x70452482050f62) (w 0x225416a8a55036e 0xb5c4ba8749054a 0xa2c142827f0e9a 0x1ba60cd811e854b)) (q (w 0x2b2a3a4ca39142d 0x1d24155474d801a 0x108c1e683ba8e93 0x1b444498372912b) (w 0x15ea449c3870672 0x17344bac5c907b2 0x17542e988929483 0x14dc1b285189127))))))) (q (q (q (q (q (q (w 0xe1437743658a66 0x1c409646ef8672 0x2bc2174abd80de 0x2b2e12682a69593) (w 0x2b460ba817103bd 0xb242878975088d 0x174c1cf88f0888f 0x25d616484b291e3)) (q (w 0x15ea1dbc3cd076d 0x144c53848f991f2 0x6544f382aa95a7 0x2b2e1238aca95ab) (w 0x2b5e0ba817103b9 0x1fd22bcc8f90af1 0x1d1247cc385071a 0x237256cc4370872))) (q (q (w 0x2b6e3e080f101da 0x2b7607687c50019 0x2aea365c5d30d95 0x1a1a56fc07100de) (w 0x1caa55ccab905a2 0x1f12570c7c10872 0x2b8e006868705a2 0x14ca572c94b06e5)) (q (w 0x5c40ae4ae78a0e 0x2ba60f081df00e2 0x4ee2f7869f0275 0x432575c33906e1) (w 0x1440d34aed93d6 0x231256bc10d15ae 0x1bc00748c581da 0xdda577c07100da)))) (q (q (q (w 0x240a4e6c5d5139a 0x1e9a4b3c96705aa 0x2082578c78b05aa 0x2bce56c8733088a) (w 0x3c4086804d0555 0x253e2ea894e95eb 0x2bde3d882d50f29 0x2be63d182d50f0d)) (q (w 0x29a60868a690551 0xc141c380611219 0x21e44ae490d8baa 0x2bee23a87ac90f3) (w 0x214045836700ad 0x22e57a8a68810b 0x82c1b3c2c11599 0x44417082dd00e6))) (q (q (w 0x244a534c2a512ce 0x27c06f83dd0b5a 0x22f41ef890d07e6 0xab411c85850f5a) (w 0x243bf87090f42 0x2bdc0bc8177016a 0x834105810d009a 0xa9417082c106ce)) (q (w 0x57a04fca5914d2 0xb84106809f05aa 0xd9c16282a50baa 0x27e08582a505ba) (w 0xd406e83d701ad 0xb041b380358182 0x3c40768967054a 0x27e15282dd013e))))) (q (q (q (q (w 0x22aa1b3c2c105b9 0x27a19dc33b066a 0xda428b43d79582 0x172c2e4819d07bb) (w 0x22ae1288acb0a2f 0x432486c17701ad 0x259e04f8a8101e2 0x4464b380ed0221)) (q (w 0x75c4b3c1210559 0x1a6a52cc2e100de 0x23744ee81130dde 0x25a409182d90542) (w 0x24dc46042d981c2 0x19b44ee869b1126 0xb640f3820103ae 0x25a452c80f5127a))) (q (q (w 0x72457786890246 0x27c0378059054a 0xab405186d285b3 0x3b405e82e103ae) (w 0xa94088806d05b2 0x277204fc3d7013e 0x67427740a3833a 0xb662c288ba8223)) (q (w 0xb0c1608ad10e99 0x24459898887af 0x1bbe57989728da7 0x11fa449c28d05c1) (w 0x28e42ab819d0b0a 0x172a459ca0d015a 0xb721eec5c907ba 0xeda455c2c11156)))) (q (q (q (w 0x244422643b78846 0x2aba1b1c3d906c6 0xd5c38043d9832e 0x148c0d881690486) (w 0x176c29285bb0b72 0xe4e17b839282d3 0x69a211c38308dd 0x2b44380c1e3009a)) (q (w 0x22ee0ba8171025e 0x2742460c4ad0a49 0xe406c49738aa2 0x283616282da8073) (w 0x29662838a670c51 0xd8e2e483630b99 0x1522261c4c30a65 0x141c2e44a679302))) (q (q (w 0x2b362bb85c694d3 0xbf257bc3390839 0x13cc44643918722 0x62c26d488d8bb6) (w 0x233e46781d295fb 0x254c41885e110c5 0x11d444585d692a7 0xb4c07387609117)) (q (w 0x2bfe15280da8ec3 0x2c0609b81c512dd 0x472581c27d05c1 0x148a582c0ef01e6) (w 0x274c24f4b078d8a 0x7cc16682da93a7 0x94c0bb877a9613 0x37416e82e1037e)))))) (q (q (w 0xfcc3bf80c315fe 0x18cc01d4b0b854a 0x95457f80df0a56 0xa941f9868704a6) (w 0x28417980b28c67 0x37408582530076 0x2b0431980c315fe 0xb840fc81f303fe)) (w 0xb4c1f98b0b05ba 0x78a319c2a505a2 0xb9c17902e6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,95663820357678),(13,12617973809),(16,130868802688602808906743815),(23,1058466873409224843),(25,2596457949339663019895266176376849),(26,828761298825265287),(28,972888030498160785),(32,2332724719933924086383570313297926),(65,8855410034067046252694),(66,6494028612805793497224),(69,103366643630231),(78,916177787583101432530488442964),(79,12550848575),(81,8670987648018593210506),(95,120960977551547),(99,14832845001),(105,6826088023829811150988),(136,1058470170803527855),(139,2170465435547780508135207559380998),(142,91819019944070),(143,94018043199622),(144,98416089710726),(145,124804368777350),(146,1085496717980950733),(147,14905419600110310195234),(148,92918531571846),(149,95117554827398),(150,99515601338502),(157,282281160255261575416230772770),(160,17115838850114959986196219847254360074),(164,6862837375892594237487),(166,16443211957),(173,1035923583082487942),(174,1035927981128999046),(175,1135039059170410542),(178,7627077366491404415415201427030088),(179,16174743697),(180,34714767393885933500583382057903757640672481845282),(185,128104850071694),(194,316941969755201819257287737366),(198,1801487131491844102),(200,940873120095347694268727517276),(201,10994736874783114616842),(208,1058448728715903115),(209,837765199746654346),(210,1053937981860438154),(211,1053944578930204810),(212,95),(214,3724368744495445259213762556098501381221564482),(260,1089975025887764626),(263,8929066404872709161106),(282,851282596369686674),(283,1089973376620331187),(284,1089971177462849682),(285,1089973376486105234),(303,12322848430735546228806),(305,9335169526511544508630),(320,16711647415),(321,819708464737247286),(335,38689094494809606832078874),(337,4192714342501109059612010883309064809450373186),(338,1515583),(364,614092012926716688527107997874),(369,1139544862318100653),(375,14794739153262386675778),(384,2039984),(387,8929215044004330766538),(390,12027664488512367419398),(391,6937391252185562137352696987500616),(392,33615965075103633936962293803352315611877976113218),(395,871548477895258300936702566480),(401,6937420966373282454330931436748870),(402,846785747288966696202599587919),(403,132506990485680),(404,1139544858761240749),(405,846779546028163211),(406,104575551798932480008347677),(407,977373487780929670),(413,2028466291749516073564784185065478),(415,2150183031385254387290908018622474),(416,70729097265498520244568235),(423,826976288808761382545797021775),(432,129207784546474),(433,9335115476167445512380),(434,9298244509318241452204),(435,12550865077),(446,111225898334040836526432333),(448,129758144053323),(456,8892357580805304320145),(457,117112015749264),(464,67963555842068352477073370509482319890),(467,12470404365078758055954),(468,2312442308819152052944432278290450),(469,1630361895557636173),(470,121510531891336),(472,1094495120404332698),(475,995413179554291858),(478,100949475365906288218857546),(487,111225898334040836526440525),(490,15975159621249294188566),(491,68915745429568572125208746),(492,1085496717980590253),(493,121508115734677),(494,9335151511563211866284),(503,3187027),(514,136904500256972),(515,125358889951436),(516,125359158403281),(519,1139539913509396685),(520,20771641895413477735266988153133924386),(523,8634067138824306376842),(528,100952795824878851417890895),(529,871548477452536443168008822816),(547,76473708765686170228523181),(551,16913244378),(552,106389641527148872540094481),(560,14351864145614343323654),(571,194620672491619),(572,194621209395299),(573,16242262243),(574,1812127759),(575,15705358563),(576,15302680791),(577,139100771786924),(595,1049465718582927530),(601,8929070911221921120426),(606,38689906390261073732845630),(607,13282196222757367775272),(608,316946805790553202896428195902),(609,1121528814205984944),(611,2596457949339663019895266176401437),(614,1117020816129196200),(616,4650209049288385189583074884517069763633700946),(624,819708462119526417),(637,9298240006267967611082),(640,2596433186609757704566984049025086),(641,38689205319407381120532512),(642,13429788193594314162220),(646,129758143275051),(648,1058448728716075162),(651,626471413208682846405227020459),(652,1135037413930401964),(653,1135039063399170220),(661,1116992773280178230),(670,2596457946921811380661609713369117),(671,517286693199637728055689100903967705489437),(692,2434178864865468816033824912195636),(693,13724936101522781667380),(697,12013748371),(698,96218408689806),(700,9150688575525389566132),(701,1117027414004367540),(715,124524082331787358938792016),(725,819738155108352054),(736,1139544312226742453),(737,15975159623998677270554),(744,114852675792881974466011165),(747,233105055793214),(754,1053943479552794762),(755,3121521),(756,14315123789751604543522),(757,14942159955973048975366),(758,15089733908562725388294),(759,15089887040847405711394),(760,82469412519982),(761,15532964688485360787494),(762,3481969),(763,911162559152462534475478999119),(764,3547451),(765,139102985822269),(766,14647165183078376472610),(767,3514641),(769,3186967),(770,842274295455563912),(771,3547421),(772,14794739135668052885538),(773,247614002861602096447494873094),(774,237503102304318),(775,3187043),(776,11745312907),(777,20771641885508748347590385332159676450),(778,3186987),(779,120409141239978),(780,819684821210210321),(781,14020376746725965987948),(784,166584602312766),(786,3547439),(788,1139544862318485724),(789,139104597278907),(790,1228827),(791,3547447),(793,5973205051),(794,102816686669997),(797,12802319643320634392602),(798,114852675792889122835365948),(799,8670987639222433071242),(801,3350845),(802,80273610948709),(803,3187015),(804,13208413754460270772294),(805,14647165200672710262850),(806,3285347),(807,3318099),(808,14942313105852063088706),(809,15052993570294320398402),(810,1035908187906162790),(811,100059182276625),(812,1089951383434608754),(813,114852675792884724251983932),(814,262466865186225991416331452422),(815,1228939),(818,2454458798286921186300601679102022),(819,1139544861915447469),(820,16711975139),(821,626472924366164552817562976456),(822,1080944184179867760),(823,499769),(824,15302680759),(826,2941263),(827,120410617757883),(828,102816485294234),(830,3383643),(831,3416411),(833,3514715),(834,1121523865061097589),(835,819754099772031030),(836,80273610948636),(839,13651153631026661310546),(841,6715258910908740976686),(842,599229175598864247485581377675),(844,1116972981198831736),(845,1053922586415644778),(848,316949224343254281396377288766),(850,7969948304130679644329),(851,13872496542763753201752),(854,13208413748962376736809),(856,3383659),(857,2973999),(859,3481963),(863,132502896591014),(864,13466573562360965169186),(865,94905289007684416478355482),(867,13651153631026661179442),(869,240187873930756292923244126234),(870,103916264439862),(872,111225898334040836727767088),(873,128657558552723),(874,1085497266260017296),(877,1441961),(878,4612122917624927993888),(880,129204361674891),(881,12765709902292852490266),(882,122408203798455938494070850),(884,842269349062525062),(885,94905288935628472513347613),(887,16913219677),(888,1163287),(890,13577348635934796931113),(891,102816753746044),(892,188431),(893,38689094629935189986885658),(894,8412526043962317013138),(895,139100771459196),(896,70729023428980979902275750),(898,1053937981860438171),(914,8633918497494601515146),(931,132506722107567),(932,846779546095444138),(934,8412526042313250930856),(936,3449191),(938,8053850166),(940,963869287847886934),(942,626472622171585122908373622984),(944,316941063208429071974319644701),(946,316950433158366405036788400176),(947,125903880405126),(949,11437814525719537401894),(951,9335151511563212128460),(953,16617114724944771795730637837180223498),(955,1053937981860438159),(957,810743601982406702),(958,1135006073687965820),(962,96768768655505),(964,14698045582),(966,284754622187009192525403045914),(969,15532735037343984844888),(1074,783705507583754289),(1075,13429788191944845393964),(1076,12322934001327489499206),(1077,16443179189),(1078,3383655),(1079,1117019159009239136),(1080,3449209),(1081,819751349784068112),(1082,3481903),(1083,21270183513565901021192847237761589262),(1084,21269980649851854681295169527417667606),(1085,2028466290842674116885172300431366),(1086,227057741840446),(1087,132506990731433),(1088,38690090862203211029659704),(1089,38689205319407381657403424),(1090,38689205319405182097276960),(1091,3121467),(1092,3481959),(1093,316947410622438425180156444710),(1094,37783101309060161110409278),(1095,15200693644017212915768),(1096,1139543212648317098),(1097,16711549097),(1098,1089992620019769490),(1099,12655042961845294661688),(1100,3023121),(1101,1058448728514674830),(1102,91277699689437103546294314),(1103,1080983764853334109),(1104,235304079048766),(1105,14631485535),(1106,91277847263391892245962766),(1107,1094477525801844870),(1108,14020088512500382261301),(1109,9335133468024087371948),(1110,139104596893867),(1111,1139543212648366288),(1112,1139543212648317130),(1113,73753440960891748728823955),(1114,1094477525197996179),(1115,1761422),(1116,1761434),(1117,1053944579802652841),(1118,10335469622),(1119,963850593868234838),(1120,111225898316026438285582384),(1121,6715272446999947296814),(1122,14429937811),(1123,3514721),(1124,3481935),(1125,16174743721),(1126,3514703),(1127,12359597778953730048014),(1128,3449143),(1129,316941969902780279295553617942),(1130,3416379),(1131,981864992377716826),(1132,316950433268988321034756644893),(1133,1134987379708313724),(1134,80273610948704),(1135,837749804301860922),(1136,1135011022429913265),(1137,138550948855988),(1138,20771479616325677961960456857401491490),(1139,230906032537662),(1140,16980345005),(1141,114852675792886373586575389),(1142,871548477747684348347026112544),(1143,16710811702),(1144,2454456317570733495200563322945562),(1145,7822338331537795268742),(1146,38689094494810157191938074),(1147,7379494858986439647366),(1148,131947905556497),(1149,16980418780),(1150,3449175),(1151,3383639),(1152,13355924648406880313355),(1153,819735405792378934),(1154,874016801191291753827765051447),(1155,38689094494803559316766734),(1156,12282134664),(1157,2810191),(1158,828759649557856404),(1159,16979976365),(1160,1139536064883155144),(1161,1117010367546597430),(1162,2892119),(1163,3416445),(1164,7896057741189812011054),(1165,981886983751155847),(1166,810740300225708078),(1167,1135006074023149614),(1168,15200693644017212915800),(1169,14315123807345938333762),(1170,1441853),(1171,16980418748),(1172,3039575),(1173,9335169527061703000269),(1174,100949106390483070995275783),(1175,1261715),(1176,1532051),(1177,3383667),(1178,139100771729562),(1179,16980074680),(1180,120409073827982),(1181,1914089222441615402),(1182,102814740168794),(1183,1058448728581857446),(1184,102816082477195),(1185,102266258841655),(1186,132503769120943),(1187,14698602643),(1188,1080994218402029740),(1189,3383631),(1190,2892111),(1191,227808473537925018619830550550),(1192,842273196279382070),(1193,16913465473),(1194,16644964481),(1195,136351656714294),(1196,16174776493),(1197,16980517037),(1198,103367400751576146292432918),(1199,103367400751576146292432966),(1200,8486484121853924925523),(1201,8929260079443331440723),(1202,13208413754460270542886),(1203,6899847980176219652230),(1204,80273610948686),(1205,1053905541636317280),(1206,136354877939814),(1207,74962293209726508034556072),(1208,102816619602090),(1209,134705611301043),(1210,76473487157030168680571050),(1211,1139544861982810325),(1212,12282183827),(1213,8053899350),(1214,6936669389285767962675),(1215,7651246166),(1216,3449203),(1217,1062977067220336736),(1218,76171219020309195453202601),(1219,2028448957264014187361744988487686),(1220,1053962723422060682),(1221,1134973634403524686),(1222,8486484158686758821927),(1223,1135011022429954220),(1224,15200693644016407478328),(1225,2028404384168011861222355525255174),(1226,1507377),(1227,1482928),(1228,1058448728581857422),(1229,3416435),(1230,131953543463056),(1231,129207784136843),(1232,91277847263391892178780174),(1233,16711041110),(1234,8053997654),(1235,13651108582383788974135),(1236,7651115062),(1237,120406926213216),(1238,8633913992245169733770),(1239,139100771664026),(1240,153522700935622380045549748238),(1241,9297996783847455719596),(1242,1135039609732268201),(1243,9150422825756194070571),(1244,16616688732438838669006218255830958086),(1245,10335953035),(1246,11476877451),(1247,129207784038539),(1248,9335169527061367455961),(1249,990912329109119178),(1250,1062978719844090060),(1251,3416427),(1252,1400971),(1253,1261591),(1254,227808473316528056540720521230),(1255,13208332681418425950255),(1256,16242229475),(1257,1715928639545819174),(1258,15200693646216236073020),(1259,132506990280809),(1260,1139511872472809518),(1261,1139531664621740211),(1262,1058470171877130378),(1263,1384593),(1264,990912328639144083),(1265,1418692713071067178),(1266,139104060407989),(1267,103915594293390),(1268,788223404620963982),(1269,8633913992245169840270),(1270,103366375375017),(1271,94904919870141509616984090),(1272,13355929156954310008879),(1273,38689094494810157191938090),(1274,139104060145781),(1275,1044962122311188519),(1276,1540153),(1277,316950433453550339013697060920),(1278,120409074057386),(1279,1540277),(1280,316944992291134308760995618878),(1281,4612122917624525439038),(1282,103366643777660),(1283,1053963273782313164),(1284,120409141239986),(1285,132506990739625),(1286,139100771778736),(1287,13356005721448725102666),(1288,12617908281),(1289,1117019713395433526),(1290,134702725243050),(1291,792729753094414482),(1292,2271899778577775247328590166507564),(1293,127005807550518),(1294,2271899778577775247328590166507581),(1295,1049465169229701254),(1296,15532703509397612847192),(1297,1040428282691272873),(1298,10067517575),(1299,1080965077316993168),(1300,13577312604388730871887),(1301,871548476862227118711013711904),(1302,12349415569),(1303,10335993871),(1304,221207),(1305,228707009282110),(1306,851283146125410358),(1307,316950432568012044583183843357),(1308,103366643761299),(1309,15385161086953331720252),(1310,209465555796030),(1311,38690238436163497690366014),(1312,9335169527061367193780),(1313,15200693646216236204092),(1314,13624361099),(1315,3514711),(1316,16174768301),(1317,1441849),(1318,466993),(1319,819717261098623030),(1320,38689094494807957900247062),(1321,8855256889683039871030),(1322,101717040791606),(1323,15637807273),(1324,1139543212648267957),(1325,16174940329),(1326,62871669684270892730925194),(1327,14496727175),(1328,13651113095330338922551),(1329,1103514961828012178),(1330,1085496718383251629),(1331,1896078671618916402),(1332,1139544862318485692),(1333,1540145),(1334,1062978719844114637),(1335,931042135440921994812029796393),(1336,74962293209726508034547885),(1337,15975159617400802197518),(1338,114912589840528),(1339,14429569159),(1340,968356942811578464),(1341,1139543212648169617),(1342,73146911988719982226849931),(1343,1085482422853238961),(1344,788210208669253766),(1345,1053944573828915243),(1346,13651113095329265180727),(1347,129206173646957),(1348,16174776465),(1349,1878064824006098994),(1350,111838699131638170830815282),(1351,15975159617400802197542),(1352,93695994050526330485137446),(1353,132506722107537),(1354,132505110978665),(1355,132503702012077),(1356,91276814245717717129936913),(1357,62128850083857),(1358,8929305058264664907793),(1359,963870935705796694),(1360,1089992620221554834),(1361,1035927976296177703),(1362,83022926921824),(1363,11585118260682304167978),(1364,13651113095330943262770),(1365,139104597409979),(1366,871548477895258300936769241117),(1367,1085496717980573866),(1368,100949475338883040650280974),(1369,1089968428347703312),(1370,8929034874177625145458),(1371,1026919682966675591),(1372,56221766037665589102788671),(1373,6863008530825745580095),(1374,99517547561103),(1375,11745280135),(1376,1433735),(1377,981886985562701887),(1378,8080511673882777894975),(1379,1794195),(1380,986399381082292371),(1381,102816753819818),(1382,1139547610761887925),(1383,8412553066109837049914),(1384,101716571013289),(1385,76473708761179824573505709),(1386,842269349196808334),(1387,70729023469513376548593806),(1388,138544975421531),(1389,85221144526906),(1390,6641602578040726118458),(1391,6863008546769201127487),(1392,102260823253050),(1393,56221766037665589102796863),(1394,15237433987234829778958),(1395,1139543212648366256),(1396,8486335539904828006570),(1397,100949253964441708053258310),(1398,1053944579131490446),(1399,96217066496016),(1400,100067235856447),(1401,138553095626845),(1402,12617998475),(1403,104576031423286146071388186),(1404,963870387493060671),(1405,8486321992267675230262),(1406,13355929156955920621615),(1408,74962293182682366792278184),(1409,12282364073),(1410,120407731691654),(1411,15200693639618629533776),(1412,139100570378413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2571229,get4 s2571229 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2571229 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec257fc4c906c9 0x82c3434b0b949e 0x2f42d54b0d840a 0x19a624786688b57) (w 0x1202338c48f0ce1 0x2b444a4481891e 0x3460688a9e912b 0x286a52ac27f14a9)) (q (w 0x30c2d54a1b8b1a 0x25de2b789768b57 0x1bf2368c5db0da1 0x176431e46fd801a) (w 0x196e2ed865a8c7b 0x28924aec45b12b9 0x4dc5694a9f8182 0x2ae65718ab895a7))) (q (q (w 0xc5a1a7c45d069d 0x1174192431788ae 0x57e0d4815e864b 0x111a211c5e30845) (w 0xba41d44447826a 0x15a624685688753 0xcfa2fbc5e30bed 0x1174280433f85ce)) (q (w 0x22ae09a88aa8a03 0x1b4a01ac1310069 0x4bc57f46d381de 0x1a862ef86a095c7) (w 0x13024fdc5d913f5 0x177c53744c18bc6 0x239624588e494df 0xca309c4890c25)))) (q (q (q (w 0x122c20840338bba 0x50608a81408823 0xc5a2cbc5df0b2d 0x176c1be43178bba) (w 0x257e22d895e86fb 0x108a558c4591561 0x8cc459442388b2 0x6462ef81908467)) (q (w 0x29f2459c13714e1 0x1401a4a718012 0x130622c84c0806b 0x14f2500c45d1401) (w 0x116c3c6453d8bba 0x21de2ed88768f1b 0xdd2188c5df0621 0x115c182838500c2))) (q (q (w 0x14c212834a94fb 0x2b3e3e28ace8697 0x225e4af855b112d 0x182257fc4ad0b2d) (w 0x2c430082ef0976 0x1b2c08280910786 0x1d2c3cf863301ce 0x8f410087b10f52)) (q (w 0x44c0f981f91572 0x1dfc14881ff0e12 0x2b12048c2d105a6 0x14a40488ac3158e) (w 0x1a5c34886070bea 0x111427f84fd08e2 0x1edc01981130a7a 0xb7415782cb0e52))))) (q (q (q (q (w 0x18cc2ea85d3054a 0x1ec40ff870903ce 0x7cc0fc8ab90402 0xa4416882d30efe) (w 0x2c61cf86ca8123 0x244082c2a505c1 0x10aa048c2d10f4e 0x11d424f42ef8862)) (q (w 0x14f6001891a8977 0x18060ff820114a5 0xb4404883830f4d 0x5cc4cb8ab88c0f) (w 0x14d429b81e1037a 0x1dfc30086070f62 0xde4168829105a6 0x180616887a10122))) (q (q (w 0x24430086930f4d 0xb6a048c2d105a6 0xe1439046018596 0xe1439746078ff6) (w 0x6f40d346978e06 0x1462272c4e500aa 0xc14250451985e2 0x246e34f84788d97)) (q (w 0x294e13e827b0ef5 0x2b1624884930a65 0x2c3e3fd8305109d 0x55e0ab814f12dd) (w 0x131a28cc5190999 0x285a263c5d50ba6 0x32408f4b1180a2 0xfac18289689627)))) (q (q (q (w 0x34605a80c901a2 0x2c5642784ad10c5 0x175415c855b0065 0x30c0854b178c66) (w 0x139c02a81a29633 0x16340484b1b89d2 0x2c7e52982dc963b 0x160c3cb8b170f31)) (q (w 0x1c1c4ec879b0b12 0x294c10687270422 0x1e2c0488105040e 0x294c4ec479b85a6) (w 0x1e624ecc20b040a 0x17d429484ad0b06 0x1c9c08984510d22 0x57c4ec8707071a))) (q (q (w 0x18cc2ea85d30f16 0x1e4408281e70122 0xb4c3cd8795163a 0x3240668a8088a3) (w 0x7fc3864707821e 0x1144082838d0706 0x1e4654d87128e4f 0x114408281ff0e4e)) (q (w 0x1e5613d82708e4f 0x1b223ccc2b90c79 0x20c4294855b0f26 0x174c4378755105a) (w 0x4140f382d10c66 0x160c2c4858d0e4e 0x2c5c39d42d18122 0x163425687171096)))))) (q (q (q (q (q (w 0x1c1a3c9c0910b12 0x146a383c1d7033e 0x1c1c28dc4e906c2 0x9bc576479b8ce2) (w 0x1b4c55e426f821e 0x4d4377879b04de 0x12c425788e484df 0x1f8c426885f0ac2)) (q (w 0x2c543c985bd0ef2 0x17d448b85290a4e 0x9bc23586910d1a 0xb7415782cb05a2) (w 0x18cc14885d50ba6 0x1634393851d03ce 0x8f404885830b12 0x9be228810503fe))) (q (q (w 0xb4642584ad10bd 0x158642384ad10a9 0x1c40ec80d104e1 0x24431985d500de) (w 0x2a02068c451020a 0x2adc005868d801a 0x165a348c1f303f2 0x1a6406884ad11fe)) (q (w 0x1bf400686910caa 0x1c9c3198ab70016 0x9bc04885830b1a 0x41422881f903e6) (w 0x10c4235882481a3 0x1a9c2ad891f11f6 0x1b3c36488c710e2 0x20fc42184ad0a52)))) (q (q (q (w 0x17542e980d11066 0x4140f3863305a6 0x160c2c4858d0e4e 0x9c2068c26f0122) (w 0x3432a426f8156 0x7e40f98ab70016 0x34615280d085a7 0x1c005800d0d31)) (q (w 0x3cc08646c99086 0x203a393c06f0d9f 0x137a3c9c80b0ab6 0x1844228479b8672) (w 0x34114879493b3 0x76433680c90453 0x2444ec810d00e2 0x80441d81f903e6))) (q (q (w 0x326068810508a2 0x76408382290cd9 0x20ec0fc81f300e2 0x10e43c641078402) (w 0x1cfc42c882b060a 0x3bc2c488091036 0x2124319866d0b1e 0x32407087f5163a)) (q (w 0x41422880d10402 0x1c1c4d641d98122 0x41c0ec815503ca 0x41422880910522) (w 0x43a064c0c901a2 0x30c22880c900de 0xb043a640918122 0x1c1415440c98586))))) (q (q (q (q (w 0xb0409a897101a3 0x41e10689ec820b 0xb8a0ecc39f0a85 0x16ea114c5130af2) (w 0x174c279847513a6 0x11460ca874885c7 0x210c41f855b1089 0x236c2ad8ab48a87)) (q (w 0x1c005800d0d32 0x226404045438a86 0x2c00681228103 0x1bf2319c48f000e) (w 0x3408e4705844e 0x1e560f986348f1b 0x211642e855b10b1 0x1ed244cc6090c81))) (q (q (w 0x12b42cf49718ab6 0x3dc56482a893a7 0x27b60ce874893b3 0x179e32d85e70da1) (w 0xa9a529c20303c1 0x66422382318462 0x72c29244478586 0x72e2e984ad093e)) (q (w 0xf7452089490af5 0x179e1c385e69293 0xb8e2ad84ad05c5 0x2a6e4a481c11481) (w 0x2b2628d81c109d1 0xbba28cc51906c9 0x28f431e42ef872a 0x7e45114a3d8bb2)))) (q (q (q (w 0x3de07b8a1695db 0x2bb24eac87d13a9 0x8841334aed833a 0x2b2c5688632962b) (w 0xb1e16382a8962f 0x2c7645088cd06ed 0x3400580070d35 0x1c08f4837906e)) (q (w 0x1c4b44b21801a 0x2c8e3f7800d0016 0x2c963f881470f41 0x1e0600980910f01) (w 0x128c13583e50a91 0x22244688981164f 0x51c14c86390c6e 0x11d435f877b0316))) (q (q (w 0x47c32a8891106e 0x24431982af023a 0xb141668acf0442 0x29fc298411d8596) (w 0xbe42488493158a 0xb2c0038a7f85ea 0x2a594c2dd059a 0x15f455a811d14fe)) (q (w 0x1a1c2c087590afe 0xb7416682cb0b06 0x2b1c226411d9652 0x3417c82fb11f6) (w 0xb7416582cd023a 0x1fac19c8810823b 0x24416a879c9653 0x2cb610688929657))))))) (q (q (q (q (q (q (w 0xa9a08ec28f023a 0x2b143a64b2f858a 0x4f40c081de9663 0x2cd603087f69667) (w 0x2cde3ce818b0f5d 0x235a59cc5e10a05 0x2cee34488dd0872 0x2cf6005800d000e)) (q (w 0x2c006800711b9 0x1a24089800e967f 0x2c00680071683 0x2d162f088849687) (w 0x3a548c0911521 0x209459f4b478016 0x340038654967f 0xb725a4c8330016))) (q (q (w 0x3455a4b4b8596 0x2a3e547860c956b 0x2d363da81471099 0x175a5a7c09b0a91) (w 0x23d25a8c0910bb6 0x87c13548f58122 0x2d56048809316a7 0xa6414d80450325)) (q (w 0x91409341938122 0x21aa0b1c48d02c6 0xe7c542424584a2 0x167c24c8a9090d7) (w 0x21f430686df0c5e 0xce44234a858122 0x2d5e1ba8373060a 0x1ebc5acc147108d)))) (q (q (q (w 0x2bf25adc1d3114a 0x7fc16f4b5d89e6 0x24404f87ba96bf 0x294e0368a5296c3) (w 0xdd25b1c20505bd 0xe1c3b24b65860a 0x18ec20e4b678bb6 0x2da621e86508c77)) (q (w 0xf3a045c08b0215 0x111439843cf8712 0x2db60e2874896d7 0x2dbe220843d0ca5) (w 0x28aa5b8c34509dd 0x11045b44a2b8802 0x156c2b3813a96d3 0xe240d7886696e7))) (q (q (w 0x17ba433c5290a4a 0x1f9a5bac27704ea 0x1e4c2cf4b779562 0x24404f87bc96f3) (w 0x202c3c98a6096f7 0x2df6036810c94c3 0x1cc25bfc19f03c1 0x10dc2374b818572)) (q (w 0x2e165ba86529707 0x2e1e1578b6b0cb5 0x18325c4c3ef0139 0x7dc3ac45c38b86) (w 0x2b1c45f4b8b83fa 0x10725c6c07100de 0x1d6226ac5bf09aa 0x4f40ef4b8f8516))))) (q (q (q (q (w 0xb844f3898e9723 0x6e45c84b9385be 0xb84139898f04ca 0x1114281498f85be) (w 0x2e560d487ff071a 0x20242ed81ff0e1e 0x1ef439880910402 0x176c1c68b82972f)) (q (w 0x1cc42ed8b949707 0x6e42c28ae8972b 0x16bc16f82e1059e 0x1832574cb97132e) (w 0x263c3178b8d1146 0x8842d780911726 0x20342ec87bd1016 0x1e8c5cb8ae90602))) (q (q (w 0x263e10088089147 0x1cc4574c1130ffd 0x7fc38788a3171b 0x2e365c6870e972f) (w 0x1cc40368ae90e1d 0x228c5cb85af1726 0x7cc12387589147 0x2ba616f82dd03f2)) (q (w 0x36c06b8025065d 0x2442197c24d04a6 0xa450f4b93864e 0xcb621c832c943f) (w 0xa7a5cbc05903c1 0x2444f74b9981d6 0x2e6e15a85e893df 0x2e760be8ae71175)))) (q (q (q (w 0xb345cfc6db0eb1 0x177c4e94ba1932e 0x2e965d082de9747 0x1d645d3c2cb13fd) (w 0x203c5d281f903e6 0xa1c16e48a39146 0x24421c8502974b 0x2eae16687589753)) (q (w 0x18bc10f8b5511e9 0x1c3a5aac0910c1a 0x15645464bad8422 0x9dc09f8264951b) (w 0x7ae0f5870e975f 0x26e25d8c479093d 0x60c0c48145027e 0x2ed60a3897e9767))) (q (q (w 0x2ede29d809103aa 0x4325dcc40108d5 0xa725ddc05901c2 0x23545db8bbb1702) (w 0x6a430686251466 0x2ede04887ff0bba 0x201405a814704d5 0x38414b85850216)) (q (w 0x17740d4860d0c5e 0x2a1a5dec0910ffe 0x10dc37185bf0666 0x28cc48b88a10d06) (w 0x7ac4dc46e38bba 0x3bc45f801100d6 0x1f54085810f0096 0x1b8c3fe87571002)))))) (q (q (q (q (q (w 0xb841398269016a 0x23d45d981d303ce 0x18943ab88010faa 0x17740d4860d0c5e) (w 0x6240c080910ffe 0x7ae0c588070306 0xb7c0f38bb503a5 0x14ec3d181eb055e)) (q (w 0x17740d4860d0c4a 0x1ef4048880f0ffe 0x22fa0f5c8a30f0e 0x43405280f30182) (w 0x2443714bb5821e 0xa4c3b582dc8dc7 0x2ed43fe86e3055e 0x2ef40f58059039a))) (q (q (w 0x2edc0c0818b100e 0x1e8c048860d0c5e 0x6a43de88a30f0e 0x73640787ff0bba) (w 0x73c52881450175 0x17a40f382730c06 0xabc15b82df05ba 0x28cc46a8aa70532)) (q (w 0x2ee048860d0c4a 0x10c421b842b0ff9 0x26c05d8295147a 0x2ebc3ab880101c2) (w 0x17740d4860d0c5e 0xe5404882210ffe 0x183c54284768137 0xacc16e85e904e6)))) (q (q (q (w 0x27bc0c58183055e 0x151c5d7809b053e 0x23544cd862f14c2 0x1e4c1108a330c1a) (w 0x200440681cd1016 0x1e1c3d180910eae 0x17740d487bd1146 0x27ca04dc80f0ffe)) (q (w 0x183205dc0910316 0x2d4402814707aa 0x244070810b0afe 0x1ffc2ee880b0442) (w 0x17740d488f50352 0x2e0440582210ffe 0x1e8c3de809b039a 0x26e40788a30f0e))) (q (q (w 0x1ab20e6c1ed0821 0x87c4dc85ed1236 0x87e573880883d7 0xe9c2f581891731) (w 0x15142a4855d012e 0x193c0488a331336 0xf565d082da852b 0x79c23e826904e6)) (q (w 0x157614e81cf03aa 0x87a301c1470122 0x12840f384ab095a 0x87e00a801d03a6) (w 0x20240e981e715cd 0x128c25584ad0032 0x2dd434f8479093e 0x60c0f5821f04d2))))) (q (q (q (q (w 0x1f5440386030312 0x51c04887571002 0x2440c5855c83d7 0x9d410f89928abb) (w 0x99413581890306 0x20043ea8299175e 0x87e0a380910eae 0x201c10f822103d5)) (q (w 0x189431787510aba 0x18344738b5511aa 0x7ae04881471466 0xf5210fc2cb1755) (w 0x9cc23e81d303ce 0x161440243d584d6 0x180e2f081eb0abb 0x24411083d51521))) (q (q (w 0x11dc2af854487ab 0x1cc2356c69d024e 0x51435685eb01c6 0x2ebc0c4818307aa) (w 0x8844f780bb0532 0x189431786031016 0x28cc30688d51336 0x1d5c40087d503d6)) (q (w 0x1e1c3d187bd0122 0x17840d4809b1146 0x2ed20f5c7ff101a 0x83457343d580b2) (w 0x180e25584ad1012 0x87c3ac85070b81 0x180e25686031012 0xffc32686d90ad5)))) (q (q (q (w 0x127c2cf85a308f2 0x81c573456b8bc2 0x12ac25686031012 0x21c43a8856a8b47) (w 0x13bc1998b768ad7 0x9ac23e88070302 0x8844f780bb0532 0x18bc2be880b13a2)) (q (w 0x28cc30688cd11aa 0x24424b81471142 0x47440485e30f46 0x164c0d487bd12f6) (w 0x26c0f588a30f0e 0x6c45ba41eb8ffe 0x85c149856b039e 0x127c23c869f0122))) (q (q (w 0x73a2b5c751028e 0x180e04881b10306 0x200426785a30ad5 0x15ae29d85af0eae) (w 0x155c1b483cd0899 0x167c2ac85cb0b92 0xda63ff880d0bc2 0x26e4313805b03e1)) (q (w 0xda425684b50bfa 0x20043ea8269002a 0x20340a380910eae 0x28441ea8217042a) (w 0x73c0f3856b08fe 0xabc048829303aa 0x21c43ff880d092e 0x2ec20e7c1470c06)))))))) (q (q (q (q (q (q (q (w 0x7c629d84cf0b46 0xa4e14f847d03a9 0x1a7c0f888070316 0x73c132826b16ea) (w 0x189431787510c06 0x20342f0860d11ce 0x6a404887571002 0x1ef42be81470ffe)) (q (w 0x1e1c3d181eb0136 0x189414941cf9146 0x2a420f8c0910c1a 0x1784306862f13f2) (w 0xa4e1578091101a 0xe2c35d86470619 0x128429488670706 0x18c413c430d8bc6))) (q (q (w 0x5418684b10c12 0x6c121814703a6 0x9ac13981f10316 0x1d4436286031522) (w 0x239c43e86250c5e 0x47440485e30c1a 0x202c11082930b26 0x1d5c4008147039e)) (q (w 0x1e1c3d187bd0122 0x6a404d85af1146 0x560f582af0ffe 0x7ac00a829312fd) (w 0x1ef43d181a90ffe 0x73e07287308037 0xafa0f8c2b50e61 0x1824230864101c6)))) (q (q (q (w 0x7c613a81f10bd2 0x2c5404980010319 0x183431787570faa 0x73c0f880910bc2) (w 0x1d5c40087d5053e 0x88404885e10b5e 0x157c2f740019016 0x25c23b85470d3e)) (q (w 0x28cc4cd86ad052a 0x27e452840938122 0x60c35685eb0126 0x884000818b0312) (w 0x51409f855d1016 0x1784519899b0036 0x1d5c40087d5101a 0x1e1c3d187bd0122))) (q (q (w 0x1ffc0d4809b1146 0x15fc00a81eb055e 0x14d2000c015100a 0x70427540158a0e) (w 0xe3c1c8401b836e 0x26e0c582988127 0x2e720c6c24d0b91 0x55c0ef41cf83fa)) (q (w 0x636128818c83d7 0xdca0f8c4750a91 0x1b04282425180c2 0x229402c810e84f3) (w 0x27c2149c6250122 0xcbc13842958672 0x2d8a15ac2490262 0x9ec13e8759043e))))) (q (q (q (q (w 0x82c10f42bf8002 0x87e15f82dd05c2 0xafe4318437103d 0x1fe2186c19506c9) (w 0x11b423783fb070a 0xb9417483ec865f 0xaf644c82bc86d3 0x273a1c7c4370b79)) (q (w 0x6fc2614391860a 0xfec38f43d5838a 0x23b2197c32f08da 0x23b223ec7430d2e) (w 0x11f422288630c0e 0xcc401d432f865e 0x1c341c1871a8077 0x176c415433191f2))) (q (q (w 0x12864f481e488fb 0x782261c43713a9 0x151e0ca81f583ea 0x241a2aec00b1641) (w 0xc14445455f828e 0x344153456b828e 0x168e41f8ab481a3 0x17f6221843f0ca5)) (q (w 0x180e0a388cf16c9 0x182624684890b39 0x2872313c18103a9 0x16e62dc85bd06b2) (w 0x1072318c1990965 0x28cc281867f06a2 0x10e43a04641886a 0x1c0068b468c9b)))) (q (q (q (w 0x1b6622287408d83 0x2152371c24b0df9 0x9142bc4757936e 0x1dae11088f4848b) (w 0x106a433c37f1771 0x1b2a020c41d0082 0xc1425146cb828e 0x1fcc27987f49133)) (q (w 0x1c00686889147 0x3433648cf8016 0x1522476c00b000e 0xd9247cc221073e) (w 0x17aa483c533038a 0x9142e4491b81d6 0x246e074891a848b 0x24c9c399130d))) (q (q (w 0x6dc2ae4937926e 0x9124eac179136f 0x51c25d4245858a 0x252410686fc93d3) (w 0x8a24f8c2c5124e 0x39c39a49f3859a 0x214408e88549423 0x274c3e74a1d90ae)) (q (w 0x18ca530c7c70f96 0xf72542c2cd0596 0x217255ac1350596 0x2142573c5e30bba) (w 0x27fa590c7cb0316 0x9fc1704b478582 0x26c60c589b096ab 0x1c320a4c1490f95)))))) (q (q (q (q (q (w 0x1e025bbc7f503de 0x1c3a595c09f1656 0xd140944b8180c2 0x2e761618b629733) (w 0x34005800711ad 0x2eae283887e9743 0x2122476c83b11d9 0x20545d04baf860a)) (q (w 0x2ec62ae8b2e9743 0x1b025dac9270e0a 0xb345b146c18e2a 0x2ee62228742976f) (w 0x2ef639784450ff5 0x2efe42e84450e7d 0x2f06102821111d9 0x232a5dccbb910c5))) (q (q (w 0xf2415148cb84fa 0xf2609a89f28547 0x22124f9c5071635 0xe1438e4bc38706) (w 0x62c42b4bc58fee 0x89c0824bc78fa2 0x1a2c1c28ae4820b 0x2c003878c844f)) (q (w 0x264643e89908f1b 0x199a194c32907b9 0x12b44c84667859a 0x8ec16589da95cb) (w 0x143c2bc86668477 0x2b843df4667859a 0x21f42d98b0693b7 0xe0c25686a10982)))) (q (q (q (w 0x2f262628364960f 0xa8a5e5c12f041a 0x1a8436f83890716 0x12b443e8b451106) (w 0x4bc10589b28547 0x211455449b38262 0x233a422c85910a2 0x13cc51f4b458416)) (q (w 0x233e39c88ce979b 0xbdc1a184fb060d 0xb041618b448687 0x13ee39c82dd05c2) (w 0x1a5e30384450d2d 0x2d16381838d0e7d 0x2d120d1c9c90345 0x27264418885088a))) (q (q (w 0x28925e7c0670d9d 0x111451e4bd1819a 0x236c34486990122 0x1a2415c865911be) (w 0x23825e9c8df11b6 0x30c16e82e1056a 0x56c1378bd291c3 0x16244d985830b1a)) (q (w 0x43c02588e1153e 0x9fc0e480c30216 0x9be59a871c82b7 0x58a1a5c35f0695) (w 0x82c5e04163822a 0xa6e048829a9367 0xa6214ec0910539 0x24437542998122))))) (q (q (q (q (w 0x229604888a48dd7 0x2d92169c83305a5 0x1174575483388be 0xcb622a832c95d7) (w 0x199a1e4c11d0791 0x176c1e74667826a 0x28ae22c8a2a879f 0x2302475c5dd11d5)) (q (w 0x11545c148c18bbe 0x219e2f08866966b 0x8a24b7cac512dd 0x24443b4229826a) (w 0x28662458a1890ef 0x18ea5b2c11b16e5 0x93415a463b8122 0x2dce08c8bb2856b))) (q (q (w 0x9e22afc2d50abd 0x24414f42798916 0x2d6e0488b5a853f 0x26e222dc45b16ad) (w 0x177426149b98232 0x170e04885c28987 0x15aa43cc45510f1 0x24429f445f88be)) (q (w 0x15ae0978ad68a7f 0x220a56bc45d1639 0x115c1974b1d8bba 0x115e2ea8b2a865f) (w 0x28aa2eac0911629 0x11644334a2b8bc2 0xe3e2ee838e88b3 0x26a433c45d15ed)))) (q (q (q (w 0x12345b2409b8122 0x225e2ec889695ef 0x130a3b2c5db0ec9 0xb5422f445588aa) (w 0x130e16a860288bf 0x102092c1250685 0xe141b9404188ba 0x117602786948687)) (q (w 0x131a1c9c2f30725 0xcc43e87151686 0x111431e83fb0dda 0x1b242a188cf0eb2) (w 0x834108877d0b46 0xb7417082af0582 0x160c12b8a551492 0x163c0ad8a490b12))) (q (q (w 0x233c27988ea8067 0x20dc476877d0a86 0x3360668b12898f 0x180e42d88451091) (w 0xee41e682f7082d 0x23c44e443b99312 0x1a6445f88db0cb2 0x3b407880e1127a)) (q (w 0x3c434c88bf07f6 0xd451343cd81da 0x1bbc58c83cd082f 0xf36019815b0392) (w 0x9c22e80cd12cd 0x3d4086810b12f2 0x3c420b8b40819b 0x105e06189310216))))))) (q (q (q (q (q (q (w 0x72420b85830799 0xf360ad80cd0066 0x163443886a70ca9 0x156c1cf841b0d02) (w 0x22fc46d865907f6 0x3b449e86990cda 0x1bbc58c80e101e2 0x3341e6858317a2)) (q (w 0x9fc2c4803302b6 0x27c415340338b1e 0x41452081c1034a 0x6f42ae4105858a) (w 0xf3637e8bb082b7 0x41413e827b088e 0x2bd416e82df0502 0xcc0e482c5124e))) (q (q (w 0xfcc0618082820b 0xf6c11d408385c2 0x30c08582710142 0xb840b781771212) (w 0x183211dc2dd0596 0x20dc06180910526 0xb340f3823b159e 0xcc16e82e10596)) (q (w 0x9c2140c27f020a 0x16410a81d3027a 0x183408788f50c4a 0x2c6404880c301c2) (w 0xb2c0f3823b159e 0x41416e82e1055e 0x9fc01982810cce 0x6dc0d240338b06)))) (q (q (q (w 0x20e13f8082820b 0x2d2a11dc20b1605 0x44c395427184f6 0x162401942818e16) (w 0xa4e27988288067 0x105e33f899b09a1 0x1faa223c58d104d 0x7bc38c445d80c2)) (q (w 0x1faa268c18b1642 0x20441cf8665060a 0x334041882d0ffe 0x2382041c82b105e) (w 0x156c04180cd84fe 0x111c417882d1062 0x2372041c0330392 0x2f44086897900ce))) (q (q (w 0xe7c46c8734888f 0x111c56d89ab1022 0x9ec1b3444797a2 0x232c5248b3f04f7) (w 0x156c2238083019a 0x20bc3ff882d1062 0x10ec39540838066 0x1bbc51e40cd8f7e)) (q (w 0x111e417882d1062 0x199616182c10d91 0x1a0616182c10b45 0x1a5609786711635) (w 0x502041c5830105 0x2a3c112821b00b6 0x62c05d88a509ee 0x230427886951052))))) (q (q (q (q (w 0x1c4c41386c510ea 0x8ec2c6887d0bae 0x20ac3e08b3f0122 0x1f5c4178823105a) (w 0xb7415780330392 0x205a02dc2e103ce 0xb3402d423b860a 0x20c13882dd058a)) (q (w 0x56c3828b2e80b7 0x249c5208a9b0a1e 0x16e13f805a8d2b 0x16c4ad88cb167d) (w 0x160c04182710066 0x22a4243813a80b7 0x20e2798b5d0dea 0x21da09dc3871065))) (q (q (w 0xda43ea46a7870e 0x16e2c4805a86d3 0x2ed237ac1c50a35 0xb1411882df036e) (w 0x39c40b423184e2 0xfec3e047058e76 0x67428d47158f7a 0xb0c3bd48458586)) (q (w 0x25ba3bdc7810582 0xfec51045198a32 0x1b242a182d30de6 0x24644768b3f098e) (w 0x1e540fc82c1108a 0x274413f82e105ba 0x16c2c6829102be 0xb3c06182b4898f)))) (q (q (q (w 0x7fc0f9827f05ba 0x16c0af84c716aa 0x131e3bd8b1e856b 0x131c10089971661) (w 0x6e40f544c79196 0x292416f8781038a 0xad42638137040e 0xfec40741eb80b6)) (q (w 0x16240f542b59062 0x1bce432882a83d7 0x182e24f801f0c15 0x1dee42481ef0e2d) (w 0x5a20f5c58f03d5 0x7bc353416991ca 0x1e5631288a48d4f 0x1a523ccc43b0f31))) (q (q (w 0xb7c13d82dd04fa 0x9ee2c481eb058a 0x41c11482711769 0x9ec0838231058a) (w 0x16a083c1eb058a 0x16e08387810b1e 0x1d4432483051645 0x1b2423a809111ce)) (q (w 0x1d6441b8acf11da 0xb8416981f90b46 0x7ac584810704e2 0x1c1c274423180b6) (w 0x175c2fa88c109e2 0x2b3c47686c90122 0xb8416981e703f2 0x41c4e8823104e2)))))) (q (q (q (q (q (w 0x41e02d81eb1612 0x8c615781810531 0x41e13f8589020d 0x2cfa13dc70103bd) (w 0x9f63ac86c907f6 0x216c40483fb1055 0xb4e38a87ce84ff 0x165a34ac1f905c1)) (q (w 0x10e440f47018706 0x41e2c781068e0f 0x16c0e48ad3098d 0x16e2c681eb020e) (w 0x2dfa083c3fb0d31 0x47c28d406980d2 0x131e1c1883283d7 0x21e22c7c06d021d))) (q (q (w 0x8bc08f48458872 0x1a2243bc2ab0552 0x67c5b8487981da 0x3b4078869891b3) (w 0x46408d854891c3 0x7c61cf81f091d7 0x8a217ec75d05f9 0x8a64f988910372)) (q (w 0x27ca3aec50b1165 0x21da478c8910372 0x17145c9432b8656 0x24261d1899290ef) (w 0x14c24b3c21b0281 0x27824bcc4910926 0x9cc2ea43b38766 0x1843534993816a)))) (q (q (q (w 0x272607a808a8d4f 0x163a4f8c0cf1449 0xebc5034a21818a 0x4ac0f54a2585ee) (w 0x3cc01741eb8246 0x5c60b882e0805f 0x289e07680f10cd9 0x1d3254dc57d0965)) (q (w 0x432581c9971126 0x93c0594b13937e 0x2712059c0d901ba 0x6a443e424f8a0e) (w 0x1fec433882090fb 0xae431d4b1590ae 0x62c19c81a901ce 0x184113846e8c77))) (q (q (w 0x1c82113c1a9070a 0x6a43fd860704a2 0x51c31081d484a3 0x295c29946078352) (w 0x2c6610889968c43 0x2c7e13b814304d1 0x20aa595c1b90345 0x19fc43342938526)) (q (w 0x2d0e0fc88929663 0x206a5a5c061001d 0x1a525abc7e90706 0xce450746958516) (w 0xc9e2838326941f 0x1fe25b2c059116d 0x1b225b8c7eb0bc2 0x81c5bfcb3f0bc2))))) (q (q (q (q (w 0x17844144b83841a 0xa443c0818b0eae 0x17844084b938352 0x82c4494bb1903e) (w 0x2a5e1398a969767 0x2ed638b81470e11 0x1c925e0c12f1791 0x17743fd4725914e)) (q (w 0xe0c4284bc98fd6 0x1fcc45184da97a3 0xce45e84bd38ff6 0x2f460d4837706ea) (w 0x1ec25eac2931061 0x20c25ebc849028e 0x1bea23ecae708fa 0x16bc50246fb8352))) (q (q (w 0x8042288482940b 0x1bf2228c2c5128a 0x2cbc3a4822d03f2 0x25161628927033a) (w 0x1baa573c5e10f81 0xf9a3ccc799110e 0x6a423843e78352 0x11b60d4846c88e3)) (q (w 0x106a20ec1a90839 0x6a420c441b8352 0x11be0d4846e8833 0xfaa235c1a908d5) (w 0x6a41f643eb8352 0xfa60d483e887db 0xdca20fc1a9083d 0x6a41ba43738352)))) (q (q (q (w 0xdc60d4837086eb 0x220a1bbc1a906ed 0x6a44fd48838352 0x27ee0d48a50910f) (w 0x1832440c1a91101 0x6a4473460d8352 0x28ce0d48a3291cf 0x175a450c1a91141)) (q (w 0x6a41d045d78352 0xa7e0d4829e8743 0x14fa191c1a90645 0x6a4496453f8352) (w 0x97e0d4825e925b 0x4a0d6c1a90359 0x6a418740138352 0x22160d48884861f))) (q (q (w 0x22323b0c1a90ec1 0x6a4445488d8352 0x12f60d484bc9117 0x1a82281c1a90a05) (w 0x6a451f46a18352 0x1e060d48780947f 0x23d251ec1a91479 0x6a45b348f58352)) (q (w 0x2ce60d48b3894a3 0x13525a8c1a916a1 0x6a405d44d58352 0x1d960d487648177) (w 0x2c725b3c1a91751 0x6a45474b1d8352 0x157e0d4855e951f 0x1902261c1a90985))))))))) (q (q (q (q (q (q (q (q (w 0x6a42e146418352 0x1dae0d4876a8b87 0xca151c1a90545 0x6a457240338352) (w 0x2ea60d48bcc95cb 0x111a583c1a9160d 0x6a41a144478352 0x2ab60d48aac8687)) (q (w 0x28da4c8c1a91321 0x6a41b44a378352 0x105e0d4841686d3 0x2f0a02dc1a900b5) (w 0x1a0c45041a98352 0x216408e88609787 0xfaa5e6c5e30bba 0x8040094bd9948e))) (q (q (w 0x2f76014815c97b7 0x2f7e14682870e99 0x287e0ef8a1f03c1 0x116e19c845b100d) (w 0x12cc562815b0a65 0x6540e3415b8b52 0x11bc1ad8526838f 0xd6e1c4868b0d8a)) (q (w 0x16a61bd843508dd 0x2f8603580670cb1 0x22845f1c8c708d5 0x19625f2c5e107f6) (w 0x59a5f3c0c1017a 0x217a069c21101a6 0x224180837917ca 0x24426087f697d3)))) (q (q (q (w 0x13f41fc856897d7 0x16fc2de8beb0b32 0xb2c5b9886104d2 0x20f415788f50b86) (w 0x1834317823d0fc2 0x2442f1887d0dda 0x168c37d839713fe 0x81410587970bc6)) (q (w 0x34c42c8be903fe 0x12421c87cd0122 0x43440e80e101e2 0x19c3d9880b179e) (w 0x1c7406180c517ce 0x30e05a87410226 0xe5e14582850b45 0x28622ccc0c30215))) (q (q (w 0x11642e881d3039a 0xcd419c8b730786 0x115446386250dda 0x1d843d985c311ea) (w 0x2284306887d0df6 0x254c42f805b0572 0x8145db830110c2 0x1dd43f0883d0356)) (q (w 0x73621c80910f2e 0x36c42c83f30981 0x10e40e6839702ce 0x3bc3e6881d0122) (w 0x2f843fb80ed0142 0x1d04089871d0b1e 0x1664070810f00b2 0x27c3e640c38186))))) (q (q (q (q (w 0x2dcc0e941cd8122 0x183447a85c30c4a 0xf0e3f0883d04de 0x28ca0d0c0f10341) (w 0x245884459922e 0x30e061882c8b33 0xc522dec18b053d 0x217a588c3f10b16)) (q (w 0x17ba5e6c5e1179a 0x12840054be18362 0xc925f4c19b15aa 0x1bea485c8331216) (w 0xe7c20f4beb873e 0x6fc0e1808c97db 0x70e1af8346811b 0xd7e00580070d19))) (q (q (w 0x1f2a346cacb0965 0xa242d64bef8442 0x2fc623a882c8513 0xb625f9c68310cd) (w 0xa7216cc5570ce2 0x259a0dac1b5035e 0x118204cc099008e 0xbfc4fb4671807e)) (q (w 0x1f1c2af879c92cf 0xe7c20d4bf596b6 0x2fe61cf83ec97ef 0x27121b1c50706c5) (w 0x175a1aec4e706ba 0x65c0fa44e78bea 0x271652383ec83eb 0x28ca22dc45b06e5)))) (q (q (q (w 0xf5c1704a8b9516 0xf5e0ce82010e92 0x288c2528a650eb1 0x12960ce8b8b03be) (w 0x2d525c5cb550001 0x2e7a5aac0010422 0x2d541088b9d132e 0x4c0ff8b8a96ab)) (q (w 0x1ef404880010066 0x202410f880f0bb6 0x2d1c019c7ff16aa 0x87c4ef8758843f) (w 0x175a019c033173a 0xcc5c6421f9276 0x1ef614580348067 0x14da49dc43708d9))) (q (q (w 0x7cc3a44b47898a 0x1ff25aac1950586 0xb0c3ac4b8b8c2e 0x1adc2eb4b8d8582) (w 0x290e43e8a42973f 0x1f9a5fdc4f30bb6 0x185c3fe8a331662 0xa2c16d4b3181c2)) (q (w 0x7845ee81de97fb 0x8b416082a697bb 0x82c5c682dc97ff 0x10dc2114c0185c2) (w 0x30045ca870e9807 0xcc0008937101e 0x2bc11c493795f2 0x30061c6846e972b)))))) (q (q (q (q (q (w 0x2902602cb9d0ded 0x13b2603c68d037a 0x2cc44b988070386 0x7042188b2f1556) (w 0x22c2ef8585036e 0xb7c4e488e915ea 0xa1437b880d180e 0x16bc49b8af9051e)) (q (w 0x2a3a045c001058a 0x176c3c38af914d6 0x2e3a045c08b101e 0x17cc15344ed850a) (w 0x1f9a2f9c1d30c3e 0x79c38785f300c2 0x1e8c3c382df173a 0x13b4000827315f2))) (q (q (w 0x60404545f3926e 0x26dc16f408b8be6 0x51c40285850d1a 0x1e8c142828b0116) (w 0x449b87871006 0x22c16184ec8117 0x11c2045c9370002 0x10e420e44ed8706)) (q (w 0x1ff41628a088be7 0x140c2228439101e 0xe342f1803315d2 0x25ce5af808a926f) (w 0x25cc38789370e61 0x1cc65bd80010116 0xb144078459170d 0x201c00085e30e62)))) (q (q (q (w 0xb8222cc7ff16f6 0x154c58b82a71232 0x147414889450a36 0x11645aa819d0392) (w 0x27422a9c0010116 0xb145c6851b15da 0xa9a398cb55033a 0x6742a9873115d2)) (q (w 0x4045851d08b2 0x4d42bb83dc8117 0x22c228880888b3 0x2e343a444518002) (w 0x2024000852d0aa7 0x10944f045778116 0x22fc1a38511015a 0x1d2401489bf0492))) (q (q (w 0x13bc2978999127e 0xa60ce84e906c2 0x14da056c08b131d 0x288c3ac85770052) (w 0xf640ce84e9015a 0xa604588090002 0xd1e2998b6d06c9 0x288c0008b8d05bd)) (q (w 0xf6604588090402 0x1d622bbc87d111d 0x6540568bc1132e 0x2024000802907b2) (w 0xd92014c4510116 0x6740ca851914ae 0xb821b2c2010b26 0xf661008bdd15a2))))) (q (q (q (q (w 0x22c404800106ca 0x22821b2c02908a2 0x223e1b98731919a 0x2b8c5ef8b8d05b5) (w 0x804401819d032a 0x41b2880d07b2 0xa4228808b1012 0x4c405685528053)) (q (w 0x22c40489d1094a 0x4014847b033a 0xd9643f87588053 0x4283811d0489) (w 0x916045880908f6 0x12cc0cc84e306c9 0x2744045880913fe 0x290a1b2c00108f6))) (q (q (w 0x13c440687930bb2 0xabc5c6887f0afe 0xa457c800106ca 0x203c4e8808b1012) (w 0xf242414245848a 0x2dac2814365941a 0xde401987ff08a3 0x27943ac4483901e)) (q (w 0x140c106852f0862 0x120c1e487ff06ca 0x120e1bc88090066 0x2252c9f71009) (w 0xa457c808b0906 0x7440308bac8907 0x540c084e383ce 0x2be404588091122)))) (q (q (q (w 0x14be0148787048a 0x9cc1438b791019 0x154e3ac8b8d05b6 0x203416d87930c35) (w 0x12ac2a984c902fa 0x13c429b84c9901e 0x1bb436f84e30a6a 0x664306862510fa)) (q (w 0x22c40480010302 0x2be430686250a5e 0x120c3f380290f0e 0x13c429684c88333) (w 0x74c2af84a48993 0x2e02252c37705fe 0x14dc0f384a51526 0x13bc27483330992))) (q (q (w 0x23342978199155e 0x228436f86ed0c4a 0x1e8c000887d0c1a 0x91457c808b1012) (w 0xa43c387e70906 0x1b1c1d28b8a8333 0x45c2bf8223101a 0x157c09f8145100a)) (q (w 0x604030823d03a6 0x138c3878759171a 0x79c1038211041a 0x1e8c3ea88010002) (w 0x1894405808b1012 0x2be447389810c1a 0x12ca122c0290f0e 0x132409a81c5037a))))))) (q (q (q (q (q (q (w 0x203c12285370a6a 0x201c241808b1012 0x66443e86ed0dbe 0x401487e715f2) (w 0x10c443387fc848b 0x26bc31580e101ea 0x138c3ac8181142a 0x9141e48365041a)) (q (w 0x201c04588090002 0x2284341860d0c4a 0x1e1c3f38af90332 0x17743ff40298052) (w 0x20342f087fe8333 0x20240cc880f023a 0x2ff2014c0290116 0xb143ac8245841a))) (q (q (w 0xd9604588090002 0x22c4048a490001 0xb6411983b68907 0x18ac0288507034a) (w 0x15c459782c71556 0xb142418365045a 0xa40458809023a 0x83452b40518002)) (q (w 0x40458809171a 0x992119c2df034b 0x2a3a163c215152e 0x6044bf82d9828e) (w 0xd963ac822d054e 0xa429d87a3040e 0x2024028880f0332 0x2dec0d280010116)))) (q (q (q (w 0x2f6c119817903ce 0x22c4048b7b0466 0x81c5c68364834b 0xa429d87a3041a) (w 0x2024028880f0332 0x2be40f380010116 0x1142014c0ad0f0e 0x664019853706f2)) (q (w 0x22c4048051101e 0x1e8c16a8029034a 0xc341a340ad8ffe 0x66440183d68333) (w 0x20240148051034a 0x405687870116 0x24404f879c8003 0x75426881488053))) (q (q (w 0xfe4329405183a6 0x1cc41a7408b87ea 0xb740ba89b6815b 0x4743db419985be) (w 0x6962ee89570f62 0x8ce2c2847b0951 0xc362ee84450a05 0x5721a3c0e70be5)) (q (w 0x22821b2c1e50942 0x26221dbc30517b2 0x178c0d24451876a 0x120e048887c834b) (w 0x2b0446186cf1205 0x2faa250c1c9158e 0x129607087290872 0x129430885ab0215))))) (q (q (q (q (w 0x1e9401487a7034a 0x2d9c3d244a18942 0x1c243ce811301de 0x254439486931186) (w 0x314560810f0b1e 0x1e9c0d281c9117a 0x29da250c4a10002 0x253423544a580e2)) (q (w 0x1a4c086434f869e 0x11443d28283069e 0x3b445a819d0f5e 0x1e9c0d281c90012) (w 0x1eb42c3857d1226 0x26a43d087b30b0a 0xbc402b434f8942 0x54401284cd010e))) (q (q (w 0x66c0f185371206 0x1ec42a38a530406 0x1a4c1c283830e12 0x1e9c3d081c906f2) (w 0x12843d9857d0b0a 0x2afc4814025869e 0xa0c4694057869e 0x250402b4087834a)) (q (w 0x1e9404380b500af 0x161c2be89130f4e 0x1ecc2c287ad060a 0x9425089a90f42) (w 0x61432b8872810f 0x21c07a8057016a 0x244c3d381a5004a 0x1eb418285870afa)))) (q (q (q (w 0x26a43d087b30b0a 0x6941db40258942 0x943ce80910f4e 0x1eb42c3857d1226) (w 0x26a43d087b30b0a 0x1a4c08740578942 0x15c05a87a70392 0x61605a858e810f)) (q (w 0x244442405780ae 0x21c02b870909c2 0x15f448980250f3a 0x69425087b30b0e) (w 0x156c51f40258f4e 0x53c16088ec80af 0x53e13682ac810f 0xcaa043c2c3010d))) (q (q (w 0x554513808702aa 0x5562c1805a810f 0xd320d2cb9f09bd 0x29141a6405380a6) (w 0x2f5410f405380a6 0x22b44b78af112a6 0x6040db8195037a 0x16142c4857d025e)) (q (w 0xccc2a686171052 0x14e0298a0900a6 0x167c1fb83fd1709 0x13d42e485590d42) (w 0x1b7c35b84dd17aa 0x2554437887d0bae 0x6dc0de896f1056 0x6ac09781810372)))))) (q (q (q (q (q (w 0x20bc411875f0fae 0x1ffc2c487a70afa 0x2442c288270b0e 0x27d45ea421f9052) (w 0x20ac43788c10b3e 0x1614413857d105e 0x1e2c0c582d884db 0x79c0e0826d1166)) (q (w 0x15f42c489f90f4e 0x209c43e86df0d8a 0x9b604888290b0a 0x51c30386f904d1) (w 0x9b45ee878b0316 0x1e9c097860d0c5e 0x27e4199821f0122 0x20a42c288270f82))) (q (q (w 0x81c4b7426d8b12 0x4bc4a989550a26 0x26e2141c5850afa 0x170c18581ed007e) (w 0x181c05d8965151e 0x1e2c415818b028e 0x6fc0e28bdd12de 0x239c1368751055e)) (q (w 0x4bc3e08091043e 0xccc41187d70356 0x16243d3857d105e 0x161441385870ffe) (w 0x14a0f6c2831052 0x26a029c1ed0586 0x8843c5818b13c6 0x164c2c1875517ba)))) (q (q (q (w 0x4a0f6c82708ea 0x1d440c5849f1722 0x255443788e7034a 0x11d40f6896f1056) (w 0x9aa0f6c091104e 0x4c0ef813d1396 0x1dac05d862f01c2 0x9b611080910c1a)) (q (w 0x1e9c13682cd12a5 0x1f040f6857f0b1a 0x6fc0e281b90586 0xccc414812f055e) (w 0x255216cc053105a 0x20a2195c9530792 0x1f042bf832b04da 0x1e9c09a82d90966))) (q (q (w 0xd36029882d0b1a 0x29021a7c2b90e69 0x1e2c0c584dd09e2 0x1adc548813d03be) (w 0x27e430685d70c5e 0x2441a6834f1062 0xccc09a84b30f82 0x1e9c16c8829105a)) (q (w 0x14c2bf832b0b1a 0x167c13985e4869b 0x137414985330956 0x21f42eb86df0d6e) (w 0x604417882915e2 0xa6446a8a328527 0x1f040488221069e 0x20c42ad8293038e))))) (q (q (q (q (w 0x6f40dd8579115a 0xcac1a6818100aa 0x15fc2c6882f0f4e 0x14c4168333026a) (w 0x71c0af405585b2 0x2445ea87c10396 0x15e441585d7115a 0x4d4417896f0656)) (q (w 0x6ec0de82d9025e 0x1b1435a87510d6e 0x11d40c084df0d62 0x20b41998055104e) (w 0x11f20afc82900a6 0x27a40d284ab0a66 0x1ad43a8878b15e2 0x15120e5c47509be))) (q (q (w 0x8840d282990b62 0x72c0e387c10122 0x260435c85f91062 0x71e23a84df0d6a) (w 0x15641a5897d0a89 0x1d540e388ad0b9a 0x26040af85930b06 0x6f40dd84df0d6a)) (q (w 0x11d416c83330302 0x14c4168055104e 0x9cc548415f9052 0x137c35c82db0c5e) (w 0x1e2c3e0818b028e 0x160c3aa8bdd1536 0x11d409781350b26 0x17245ea41c7904e)))) (q (q (q (w 0x77c27881570af2 0x271c00984d917ba 0x2440d28a330316 0x11d409b812f026a) (w 0x57c0e3832b104e 0xccc41682d900aa 0x12ca0e5c0531052 0x72c3e0829380b6)) (q (w 0x1540af81c70656 0x14c4168333026a 0x4a02ac2d91052 0x13640c58bd503ee) (w 0x28cc4e38829034a 0xf84363415f8122 0x8840e3c88713f6 0x16343ff87a713f2))) (q (q (w 0x57c23a88270b16 0x2441998a331336 0x172441882930f82 0x20bc41681c10af2) (w 0xb6402a81b70656 0x57e09a882900a6 0x22720e5c1f300a9 0x1e2c0c584df0d66)) (q (w 0x1f0423a80910396 0x15fc3aa8a9b104e 0x6dc0af85930b06 0x20b416c805503ce) (w 0x20a409a833300a6 0x266c2ad854480a7 0xcac5208a331062 0x95c2c182150eaa)))))))) (q (q (q (q (q (q (q (w 0x14ec09a84b3054e 0x2bf41038bd480ab 0x15e451985c9138e 0x1543e081350656) (w 0x14ec0df81c1036e 0x1d44593415f9052 0x187430f899b11a2 0x1ffc110889d028e)) (q (w 0x15fc2c08755104e 0x1f040c5815f0b26 0x6fc0f3882900aa 0x1faa02ac1b70382) (w 0x1ffc2eb88890722 0x161c14188270f4e 0x15441685850b12 0x174c0aa8af080ab))) (q (q (w 0x16245f8882682bf 0x71c41841cb8b1a 0x15e43ff85c913f2 0x15fc2c58221105e) (w 0x11d425988270f82 0x72c3d381350a76 0x20aa0e3ca331336 0x227426988c1040e)) (q (w 0x15f42c2882f104e 0x17d443a81c7105a 0x7040df81e70bae 0x1540e587a7036e) (w 0x71e414878b02be 0x20b42bf8475104d 0x1540e382830656 0x7cc0af878b1052)))) (q (q (q (w 0x1e9a0e3c2df00ab 0x72e414858d04da 0x62c05d80990539 0x127c09e81df0f16) (w 0x175c43788d51112 0x7b423a882b1466 0xcac0e5882712de 0x208c3eb81ab025e)) (q (w 0x24429d80551052 0x71c0dc81c5055e 0x11f44eb89e88133 0x26c31c82cd1112) (w 0x209c110878b0176 0x160c2bf875517ba 0x7140dc80990b26 0x20a409781c7055e))) (q (q (w 0x172423e409980aa 0x2a6c0ad85a7037a 0x4bc09a82c30c6a 0x117c3f5415b8b06) (w 0x12ca0e3c1950f16 0x56c0e381cb8586 0x16043aa88270ffe 0x4d42c985830afe)) (q (w 0x7144c1415b8a76 0x27a425984ab095a 0x71e29d813504ae 0x22240e3805b0f4d) (w 0x20bc3c5815f0bae 0x2643e0815b0656 0x20a4413853b00aa 0x3dc1718446838f))))) (q (q (q (q (w 0x53c0ab8831010e 0xabc0e282c9027a 0x71c3a481df17ba 0x14ec09b812f104e) (w 0x2643e0815b105e 0x72a043c82900aa 0x14ec09a80870b1a 0x105a043c0990f82)) (q (w 0x156c408839f0dde 0x8e450440f79062 0x16343ff80f713b2 0x290451988290b16) (w 0x3de0af882f0a76 0x25bc23a8bd509b5 0x28cc4e380f7104e 0x6f40ca8a4102be))) (q (q (w 0xcac04381810372 0x14ec04c87c102b6 0x14c414812f026a 0x224432405380aa) (w 0x181c547837900b2 0x1e2c0af8147111a 0x2261f18964810f 0x2a9c0938143163e)) (q (w 0x2b9446a862f0dca 0x183444683511112 0x87c5a889f91466 0x21c0ca87c10122) (w 0x6ac0c081b90376 0x154411875f0fae 0x16243d3882f0506 0x20a441385870ffe)))) (q (q (q (w 0x20b42c2857d10de 0x1b2c3f5408780a6 0x57c2eb88890133 0x21c5ee80f78f16) (w 0x1e9c1418055025e 0x209c2c387ff0b12 0x20b42c2857d10de 0x27e42bb408780a6)) (q (w 0x6542ac87c10122 0x3dc5ee81b9115a 0x4bc43780871062 0x15f4417828300aa) (w 0x161c3ff85890f4e 0x14c4168585104e 0x3de16382a6810f 0x25405c804308c1))) (q (q (w 0x99430384dd0bd2 0x27e40c588a904d2 0x26425a80f70f82 0x1bb44e388890c5e) (w 0x21f451985d70c1a 0x2f743c5815f028e 0x13c40e281bd1062 0x21c415896f0a26)) (q (w 0x20bc41387a70ffe 0x16142c485870506 0x4bc029882d0afa 0x208c3af87d70356) (w 0xa7a029c0551052 0x8342d140558442 0x5e44574087840e 0x5bc44d4099802a)))))) (q (q (q (q (q (w 0x1bf207bc19d03c2 0x7c43f3414f83ee 0x1fa43fb87f30fe2 0x56e4b5882682af) (w 0x23f444182ef07d1 0xc145fc415f91ce 0xedc4b183e882df 0x6ee17b866a8357)) (q (w 0x71e19887911055 0xb820e5c19d09d1 0x18ec39a41ed83fe 0x204441488310fd6) (w 0x2b9a0fbc6ef0f82 0x2f2210fc7571726 0x115a136cb71023a 0x552141c5d302aa))) (q (q (w 0xca20aacb610ba6 0x254c02d42938ada 0x1c4c2f0871e853f 0x256c1388b7e858f) (w 0x25d2138c11d1196 0x1c408642d9826a 0xbbe1fd846c85c7 0x215217bc3fb08e1)) (q (w 0xe54503432b87f6 0x2a7c5e7869a8697 0x3c443c434d958e 0x105e2ee8aac869f) (w 0x2272223c44b1255 0x178c60044a185aa 0x12d62ee893a8953 0x552264c5e309d9)))) (q (q (q (w 0x2444d844cd939a 0xd6e2f1835a89a3 0x492228c00908a1 0x176c5d44125881e) (w 0x137e2ee8a3689a7 0x2fa2270c0c51621 0xba448444e381e2 0x13be2f18b0689db)) (q (w 0x21f2164c2c9180d 0x2441e1451385aa 0x14be16a86068787 0x6a202bc5d900ad) (w 0x1bc27141a98bc6 0xb2609a82c889c7 0x14ce1458285000d 0x7722a3c7770219))) (q (q (w 0x16a0eec07102a2 0x16c4aa829f04e2 0xdd411d87fc80b7 0x279c16f423b88b6) (w 0x249c1e6427183e6 0xe7c363429f858a 0x16e2c1805a879b 0x116e38988651531)) (q (w 0x153646d84170d11 0x220a2a9c20105c1 0x7822b6c8850d2e 0x275429845779592) (w 0xd84284835d0a6a 0x15e60cb8bdc86c3 0x223a1d4c3bf0751 0xd8412745838672))))) (q (q (q (q (w 0x16260d4885a86c3 0x16361b98ab10f21 0x169e3f484370ff5 0xf9a0a7c1fd029d) (w 0x2a8421741fd860a 0xdac32e442f885a 0x25400e8351008e 0xfa420c841b0d8e)) (q (w 0xe7c47f867d1266 0x259200ec3fb086e 0x1fd2023c3750cea 0xa1c3004095975e) (w 0x16c000441b83fe 0x16c61c187ca8b57 0x17660608023021d 0x6b61a982e70359))) (q (q (w 0x130c424435386e2 0x3cc09645e58fea 0x17ce087810d0182 0x1c32300c2210f31) (w 0x181e38487170986 0x185e03081ef0985 0xdca30dcbc310cd 0x11d4324462b8672)) (q (w 0x62c2e14635860a 0x195e1068b468c77 0x23544f785fb10d5 0x15ec3b745fb9336) (w 0x2122178c2f105e6 0x216440d885103e2 0x182c24e457b9012 0x1fe42c4882e8c17)))) (q (q (q (w 0xaac11681988b13 0x83436d42a98552 0xd9e14383668cbb 0x18e0c480630a5d) (w 0x1362335c0b716a5 0x14a21a8c35106b2 0x20618f83210102 0x231c254810100fd)) (q (w 0x2cfa03fc38d0bfe 0x1f1a080c24d038a 0x1eba190c7c908ea 0xfec44245ff95f6) (w 0x1a4e0c584a08ceb 0x239c26b87510721 0xc1439883770a5e 0x1a5e453851089af))) (q (q (w 0x93e2838a6d049d 0x1e6c0228309130d 0xd4418c83a50736 0x280423a886706ee) (w 0x1adc46483390c56 0xc2645086830bae 0xd4647a8b730b85 0x2f9201dc17f0075)) (q (w 0x139c294417f886e 0x3661e580d88737 0x204c41e81d91001 0x1c820ecc48d090e) (w 0xe96388871f079a 0x201442682f7104d 0x3661e880d885ef 0xf2e2f085dd1439))))))) (q (q (q (q (q (w 0x16c048809f0e55 0xf465ba89d2879b 0x15a246c05b013d 0x21f4345846b0a3e) (w 0x13ec15b872a89cf 0x147c2dd82430bde 0x14743918737168a 0x2f8227dc16d04e6)) (q (w 0x147e2dd85270486 0x13fc309823f0d59 0x2da427d851f09e6 0x16740b684b716de) (w 0x1cb439187370d42 0x1b7c362843d0ab6 0x239c4c0887d0dda 0x2dd4394423f8bbe))) (q (q (w 0x147c27f84b780b6 0x10042318b6f14de 0x1b1436f86ed047e 0x1cb4391873710fa) (w 0x12da11fc55b0bbe 0x1c8c39b872b056e 0x13ee4438742896f 0x1b1c1338097074d)) (q (w 0x17bc02d82410e52 0x11dc5fd87650362 0x239c3178981013a 0x167c4e984b90c1a) (w 0x1a741f7887d0dbe 0x118c5b78b691246 0x8fc27d83fb0802 0x1cdc56c843d0882)))) (q (q (q (w 0x16bc2ef872d0e46 0x8fe39a87430ab6 0x12e430982410d59 0x156c2ef859f13a6) (w 0xa4415d424189fe 0x190c1208243096e 0x13fc27e86530ca2 0x239c51e80571302)) (q (w 0x177c39687230e6e 0x21f436f855b09a6 0x1d0c2ef83ff0802 0x248202bc23f0e6a) (w 0x8fc02b887d09ce 0x1d0c2ad85df0e6a 0x8fe37a84e880af 0x2c7c0a180891321))) (q (q (w 0x183431784ad04ee 0x32c34c40898bbe 0x18438c4241819e 0x28840e342438fe6) (w 0x184403888de84cf 0x245419242bb821a 0x11064a18028874f 0x1c4060853d0211)) (q (w 0x7fc18087ce8213 0x3f448b870b0c7a 0x21144a786730226 0xe7c14185d312ba) (w 0x2c225bc091086e 0x7b438581130c5a 0xa9414184b7016a 0x15fc16940b18122))))) (q (q (q (q (w 0xf7c04887cd0162 0x2c602d8585013e 0x244058809f0f8d 0x162c3e340b180b6) (w 0x2440588001091a 0x24a436340b180b6 0xe7c12e825912ba 0x1b9c00e8be284b3)) (q (w 0x9642d088970dbe 0x174c3e782d30ab6 0x1e743a78001086e 0xf3200ec09100b6) (w 0x67c46f40b18162 0x24456f8a7706ca 0x32c087425980b6 0xc0c316804084bb))) (q (q (w 0x252c33e892d06ea 0x174c089846f0d16 0x2443e1874f086e 0x1f343958155070a) (w 0x164036870b0b0e 0x24412c80cb04ba 0x10605884970506 0x23f443d80b907d9)) (q (w 0x242c33183f507f2 0x1c2c1c282599066 0x1d3c02c806d099a 0x55418280910f86) (w 0x964266425d873e 0x9661cf8155060a 0x1a2c20c831710f5 0x10dc330894b0cfe)))) (w 0x607 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362787926),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,11677450286),(10,1139543212648169648),(13,129206173704365),(14,5030567476262091223967496930025535),(16,130868802688602808906743815),(18,12215246902),(20,12214329398),(23,129207382007947),(25,14362001441),(26,12349415559),(28,972888030498160785),(29,128102769434758),(32,71032324840049415799136319),(35,299615645461855750389538013198),(40,6125881982250684735367682497757198),(41,15704891488),(42,4722884429266077171738),(43,9150148073742861320220),(45,183),(49,38689426612764127604891659),(52,1058442681200550027),(63,8701433523733667265032464413892622),(64,2596428230617843604473831256891406),(65,34714767716475112885402438281566097306805923577890),(66,6494028612805793497224),(67,1090003613055852658),(68,886401642303803698613202640937),(69,123314123386405015691821122),(70,936852637952909448),(72,516155),(73,1085492868750647441),(74,1080990361923018823),(76,1139543212648169641),(77,11585037196439035723823),(78,916177787583101432530488442964),(79,12550848575),(81,8670987648018593210506),(86,316944992623171196288982704190),(88,563006035024633919),(89,972894077812097160),(93,4722848401019082522671),(95,120960977551547),(97,16241279009),(99,14832845001),(100,8412566580757278351528),(102,981886981737521210),(104,8633923006042299809964),(105,1085450533056135308),(108,117112149557384),(123,1058448728514699406),(128,1067457027952148576),(130,1053939631262097546),(131,74958787886946954387333207),(132,119859251110023),(136,1058470170803527855),(139,2170465435547780508135207559380998),(142,16980582641),(143,94018043199622),(144,98416089710726),(145,124804368777350),(146,8929282601847367581901),(147,14905419600110310195234),(148,92918531571846),(149,95117554827398),(150,99515601338502),(157,100949475365900790123339790),(160,2089335797133173826439968242941962),(164,8855274904080005603375),(166,16443211957),(167,8892357563211104788655),(170,639039),(171,916148777717380262761916383282),(173,1053968764360220768),(174,1035927981128999046),(175,4442229027421021012352150330933270),(177,1819518574713471015),(178,7627077366491404415415201427030088),(179,16174743697),(180,2329668603827925542803029412029136331589442111276283396130),(183,103367400792108542871592982),(184,11812544679),(185,128104850071694),(191,37783396411922196894187582),(194,11745239063),(198,139104060121269),(200,114852565094406983399596124),(201,777516413555760094553181634604),(204,125356943507627),(208,129205167079563),(209,102266259734699),(210,4722848421910810181674),(211,1053944578930204810),(212,4169401058206027333664),(213,56829405732447546522087118276326309910),(214,454634856505789181738788928763192979030086),(218,1414190210337841178),(221,626472924366164552817563050184),(225,121510666264714),(227,16107307089),(229,1062978719843836079),(230,133053121708095),(231,9335137971074227364009),(236,1666464917665529957),(238,792729753094529159),(245,9298240006262598221958),(246,12349464721),(248,111829881547431942942285874),(250,1058442131310518414),(251,9298212975321669173295),(254,12618036865563303231567),(260,1089975025887764626),(263,8929066404872709161106),(271,9150639005139001679915),(275,316941969902739739749866799121),(276,626472622208528154501192302766),(280,1414234198319259698),(281,1053969871657287846),(282,851282596369686674),(283,1089973376620331187),(284,1089971177462849682),(285,827014676889565655717609332750),(287,9298240006267967348906),(288,1117010915222438008),(289,1053921484755820559),(290,16174776489),(295,9335137998015014084826),(296,100954603745421208274419759),(300,10505691642822654575712066235140084867879969898510),(302,2074207524882475765892005270360581342551793682),(303,1504253408134668358),(305,9335169526511544508630),(307,131955825172561),(310,16174293070),(311,1089950282311655439),(312,11745468558),(316,307042983687456028022492430370),(317,8633913992795529773222),(318,9150548929847785488473),(319,1117024663345430617),(320,837748702038147105),(321,1425471),(324,1121530463204868277),(329,76473745663680669208248497),(330,109411771653779054783848495),(332,1414163272303001642),(333,1414163272303001626),(334,1414163272302936090),(335,1139513522142937256),(337,1427416492866838577283415079489924183959781408),(338,1515583),(340,1094500066394595482),(346,1135024762164027481),(349,837765748294303802),(350,2515266397298923014271456770277404),(351,9298276025712023183453),(355,136349106577424),(356,76473708765659781815255213),(360,9150675058121249792105),(361,1117010367815032890),(364,9335142475223409205418),(369,11745312903),(375,106390195037559124419862560),(376,626472622208523650351406588084),(379,871584749544189935140056203296),(382,626472622171585122908642083016),(384,2039984),(385,30601584464319753517574974942766819602632582250502),(387,8929215044004330766538),(388,1427404240375257292179721552501433272480579598),(390,4612122911575868964893),(391,846849518089030855946956030024),(392,4103505916690493054526937070523963172245274690),(395,12987070831177098764368),(400,8634112156672665083962),(401,846853145309220565352855535686),(402,103367400792108542938767439),(403,1139543212648112304),(404,9335151511563211866289),(405,9150638961153368858711),(406,12765583798204147130397),(407,871585959133777084448523345952),(408,131951059804241),(413,2028466291749516073564784185065478),(415,262473514573395310948597170186),(416,70729097265498520244568235),(417,12322861933837510909966),(419,12765583798203610259485),(421,1053963273782263891),(422,128657558478954),(423,102814740168732),(424,2596396037224760788993072257359898),(425,55497419007054343473973257905663180870),(429,15200626076826045120544),(430,1062978719844090065),(431,8412526041763293757582),(432,76473450479740095230066868),(433,76473450479740094089068732),(434,8486322025257252274310),(435,16711639221),(436,188030850195478),(440,1504246261309063238),(441,1504246261309063182),(442,1504246261309030414),(443,1504245711217672206),(446,13577366650333038239821),(448,129758144053323),(455,14020088509750865256508),(456,108202661326189092844003375),(457,14295900304),(459,133053323509874),(461,4722875446807511941168),(464,8296332496021207130562548075782162),(466,7505115550092362133623752429551632),(467,106691946796048773169209423),(468,282280555386464868729455443986),(469,1630361895557636173),(470,121510531891336),(472,1094495120404332698),(473,990912328974688403),(475,38689426653311919024750614),(476,73148646149317537614151818),(478,100949475365906288218857546),(481,40212067856423737652672610746272964634),(484,139104463233197),(485,1053913238821748833),(487,13577366650333038387277),(488,556764428594905263092046409892625039851554),(490,1121528813870096557),(491,1085496718114906287),(492,1085493966248730794),(493,121508115734677),(494,9335151511563211866284),(499,1540279456911474758),(500,1540279456911474710),(501,1540279456911376406),(502,1540278906820018198),(503,3187027),(514,136904500256972),(515,125358889951436),(516,125359158403281),(519,1139539913509396685),(520,2535600817311215543840439949131810),(523,12987070831177165439005),(524,1558296054712647754),(525,1139547607070531729),(526,1558296054712582170),(527,1558295504352788506),(528,100952795824878851417890895),(529,12987016787981905813536),(535,8929210537655118545042),(544,102266796621887),(547,9335169527061702992077),(551,16913244378),(552,1094503367009583251),(554,4612208489316584243260),(555,12215238719),(556,9335174029561348718773),(557,6125718546961974683044042529693734),(558,52779712389135),(559,316947410622438421332469669935),(560,14351864145614343323654),(565,12987084341976316444752),(566,12987084341976316444704),(568,12987084341976047943712),(571,194620672491619),(572,194621209395299),(573,16242262243),(574,16913399937),(575,15705358563),(576,1859799),(577,27717009467),(582,1531967),(592,11142297321521979711530),(594,14429839495),(595,1049465718582927530),(596,12987016787981905428497),(601,8929070911221921120426),(602,12987070831177367224352),(605,13208386729564038815782),(606,4722888963654916128830),(607,13282196222757367775272),(608,4169401060405654708286),(609,255041945181199821217651351566),(611,100949475365906288218857486),(612,12987016787981637378080),(616,32340979549720044529565710),(618,63145347830456800377835441619514777626),(619,2596413379568870830008062401961998),(623,4612122915973915475997),(624,972895731106513030),(625,1026923531458699403),(626,130305752514731),(630,2332724718724998253256490438705158),(631,309521583996816496009513918526),(640,316947410474810426097557692478),(641,4722803382616404246560),(642,13429788193594314162220),(646,129758143275051),(648,1058448728716075162),(649,227057741520943),(651,626471413208682846405227020459),(652,623996742093032377854448730280),(653,9298240006267967209642),(661,1116992773280178230),(663,4722830383870988599310),(665,125356742115463),(670,119859250946183),(671,7708172398800220013494626989596701),(673,76171477310752275358351477),(675,1053937981860438170),(678,871585955370614275112545484832),(681,16174743727),(686,1026919682631098536),(687,4722830383871055749134),(688,9150639029324163661929),(692,297140974714950986839901093940),(693,8633913997743332073614),(694,76167639874528950880813088),(697,12013748371),(698,96218408689806),(699,76171182131347187582713998),(700,71032878224385271357874344),(701,7505090788874315469965556129333298),(705,38689574240771459292577806),(708,9150665990447110275104),(710,12323073621712031006734),(711,11745280145),(715,15200662114420969373776),(716,96768768565387),(721,1089970077414260850),(723,1135026959375114318),(724,106390194929469433955590176),(725,1753174),(728,8855274878243026100282),(732,4237315833064222388369022851401518292576829506),(734,4722848400468722704410),(736,1139544312226742453),(744,114852675792881974466011165),(746,11437499272096421175318),(747,28455206974),(748,1122439),(754,4868347791147605219670446240555022),(755,309519165923766788373264859153),(756,14315123789751604543522),(757,14942159955973048975366),(758,15089733908562725388294),(759,15089887040847405711394),(760,82469412519982),(761,120408671142030),(762,3481969),(763,111225787599529900205940815),(764,3547451),(765,8458391268877788209022059355234330),(766,123314123386407213708361757),(767,8634112154473641828406),(768,37783396492986988307603485),(769,7505115550093248009750285254524978),(770,842274295455563912),(771,4665404862538723675837768451358734),(772,1693423836756484184),(773,59485062437019639940397353020015870024),(774,28992077886),(775,3187043),(776,11745312907),(777,2535600816102142132265419658395682),(778,3186987),(779,279805581928444819058503049233),(780,819684821210210321),(781,38689574245281106233901082),(784,132506990280873),(786,3547439),(787,11142603570144864419854),(788,1139544862318485724),(789,12322906976431257542670),(791,3547447),(792,73148682903179255057121453),(793,124806650757288),(794,886401642377635721902182555727),(797,4722848401019082498074),(798,14020088512500852293692),(799,8670987639222433071242),(800,38689205305888334693007386),(802,80273610948709),(803,3187015),(804,13208413754460270772294),(805,14647165200672710262850),(806,1089933788496765019),(807,3318099),(808,14942313105852063088706),(809,15052993570294320398402),(810,1035908187906162790),(811,132506654998697),(812,1089951383434608754),(813,14020088508102268911676),(814,1974441),(815,1228939),(818,1116996623987441784),(819,1139547061408850093),(820,2040035),(821,93694961032858202682998803),(822,1080944184179867760),(823,499769),(824,117570471080877648846643206),(826,38690090776630969282052128),(827,120410617757883),(828,102816485294234),(831,3416411),(832,1089975026223218802),(833,3514715),(834,1121523865061097589),(835,819754099772031030),(836,80273610948636),(838,8929070911222122463402),(839,13651153631026661310546),(840,1026919682966675598),(841,91277847448039477437923375),(842,1433769),(843,73450914353572713774268550),(844,1116972981198831736),(845,1053922586415644778),(848,4464634545523806371902),(850,7969948304130679644329),(851,37783101309046414865981457),(854,549957784193497929607120731413282958934050),(859,3481963),(863,132502896591014),(864,810742502202146832),(865,94905289007684416478355482),(867,13651153631026661179442),(868,1116991675178483832),(869,108202698242195238399959087),(870,103916264439862),(872,13577366650333239574576),(873,15705268371),(874,1085497266260017296),(876,1089939836951601245),(877,1441961),(878,4612122917624927993888),(880,129204361674891),(881,1103507265045233832),(882,122408203798455938494070850),(884,842269349062525062),(885,11585118278274758623261),(887,16913219677),(888,1163287),(889,1080959577744998449),(891,102816753746044),(893,4722780864068645797914),(895,139100771459196),(896,124523824041336581714018383),(898,1035947767908229147),(899,9150566911255912357917),(906,963872582959571002),(914,73450877460084016599351430),(915,14698274955),(920,22482518078),(931,132506722107567),(934,8412526042313250930856),(936,3449191),(940,963869287847886934),(942,9150670557278186627245),(944,38689020838445948128845853),(946,4612194984014522073136),(947,125903880405126),(949,4722884429816101527578),(953,16617114724944771795730637837180223498),(957,8855473062466562695215),(958,1135006073687965820),(960,12483674158),(962,96768768655505),(964,14698045582),(966,1026919682631073959),(970,15975362285431414972430),(973,13355924648408021327914),(990,1384583),(1049,12322888959833724805134),(1051,1053941280395296874),(1075,12765628834750780792858),(1076,12322934001327489499206),(1077,111829918476942290041921591),(1078,3383655),(1079,1117019159009239136),(1080,3449209),(1082,3481903),(1083,76473450448211049077776560),(1085,2028466290842674116885172300431366),(1086,27717009470),(1088,4722911482202137542712),(1089,4722803382616941117472),(1090,4722803380417380991008),(1091,4612231017210124419128),(1092,3481959),(1093,38689869460746876463071270),(1094,4612194984016132833342),(1096,1139543212648317098),(1097,16711549097),(1098,133055739748507),(1100,13208332681419566997542),(1101,1058448728514674830),(1103,1080983764853334109),(1104,28723642430),(1105,1080992561818869838),(1106,11142315338119512449038),(1107,1094477525801844870),(1109,1139542659670909103),(1112,1139543212648317130),(1115,1761422),(1116,1761434),(1117,1053944579802652841),(1118,10335469622),(1122,14429937811),(1123,3514721),(1124,3481935),(1126,3514703),(1127,98967590600732),(1128,3449143),(1129,316941969902780279295553617942),(1130,3416379),(1131,981864992377716826),(1132,1058470171944280203),(1133,1134987379708313724),(1134,80273610948704),(1135,837749804301860922),(1136,1116995522328051832),(1137,138550948855988),(1138,2535581007851665260734022372622370),(1139,28186771518),(1140,16980345005),(1141,203417369329699),(1142,1080962878159519856),(1143,16710811702),(1144,76473450479738993235148974),(1145,7822338331537795268742),(1146,576493741612089370),(1147,7379494858986439647366),(1148,111829881506892948957519927),(1149,16980418780),(1150,3449175),(1152,13355924648406880313355),(1153,819735405792378934),(1154,874016801191291753827765051447),(1155,9298244509318241558704),(1158,828759649557856404),(1159,16979976365),(1160,1139536064883155144),(1161,1117010367546597430),(1162,2892119),(1163,3416445),(1165,122407096840672632358789126),(1166,810740300225708078),(1167,1135006074023149614),(1169,14315123807345938333762),(1170,1441853),(1171,16980418748),(1175,1261715),(1176,1532051),(1178,139100771729562),(1180,120409073827982),(1182,102814740168794),(1184,102816082477195),(1187,14698602643),(1188,626472622208523650349258932396),(1189,3383631),(1192,842273196279382070),(1193,16913465473),(1194,16644964481),(1195,136351656714294),(1196,16174776493),(1197,16980517037),(1198,12618090910408166268950),(1199,12618090910408166268998),(1200,8486484121853924925523),(1202,13208413754460270542886),(1203,1044962122310148135),(1204,80273610948686),(1206,136354877939814),(1207,9150670557827942449320),(1208,9150404784419448447030),(1211,1139544312226996437),(1212,16175112400),(1213,8053899350),(1215,7651246166),(1216,3449203),(1218,76171219020309195453202601),(1219,2028448957264014187361744988487686),(1220,1053962723422060682),(1221,1134973634403524686),(1222,8486484158686758821927),(1224,4722911475605067776056),(1225,11437814574651831443511),(1226,1507377),(1227,1482928),(1228,1058448728581857422),(1229,3416435),(1230,131953543463056),(1231,129207784136843),(1232,91277847263391892178780174),(1233,16711041110),(1234,8053997654),(1235,13651108582383788974135),(1236,7651115062),(1237,120406926213216),(1238,8633913992245169733770),(1239,139100771664026),(1241,98967925956720),(1242,1135039609732268201),(1245,10335953035),(1246,11476877451),(1248,9335169527061367455961),(1249,990912329109119178),(1250,1932092074401251350),(1251,3416427),(1252,14698381499),(1255,13208332681418425950255),(1256,16242229475),(1261,119859250438202),(1262,1058470171877130378),(1263,1384593),(1268,108203104088588605979025455),(1269,8633913992245169840270),(1270,1058449279075877039),(1271,11585073225236054728730),(1272,14429593735),(1273,76473450479738993033724076),(1276,1540153),(1277,4722645736836559159318),(1278,120409074057386),(1279,1540277),(1280,38689574245281106435366974),(1281,4612122917624525439038),(1282,139100838912172),(1285,132506990739625),(1287,109412398870107956041179215),(1288,52782665523227),(1289,1117019713395433526),(1291,792729753094414482),(1292,277331515939597768003812868140),(1293,15502876726),(1295,8597218666330316988586),(1298,1094503367077224661),(1299,1080966725309087856),(1300,13577312604388730871887),(1301,12987052816778052313120),(1302,12349415569),(1303,10335993871),(1304,221207),(1305,27918336062),(1306,851283146125410358),(1308,103366643761299),(1309,15385161086953331720252),(1310,4612231017210392854588),(1312,9335169527061367193780),(1315,3514711),(1316,16174768301),(1317,1441849),(1318,466993),(1319,819717261098623030),(1320,37783101309046415067316241),(1322,12416548918),(1324,1139543212648267957),(1325,16174940329),(1326,62871669684270892730925194),(1327,14496727175),(1328,7626800101776549144912080545464376),(1329,1103514961828012178),(1330,1085496718383251629),(1331,1896078671618916402),(1332,1139544862318485692),(1333,1540145),(1336,8929066404873044705419),(1337,15975159617400802197518),(1338,114912589840528),(1340,968356942811578464),(1341,1139543212648169617),(1342,100949106403997718168330257),(1343,1974501),(1344,788210208669253766),(1345,1053944573828915243),(1346,139103456174248),(1347,129206173646957),(1348,16174776465),(1349,4722888963653842223154),(1350,111838699712602522761609266),(1351,4722645732437975711782),(1352,11437499272096421175334),(1353,132506722107537),(1354,132505110978665),(1358,8929305058264664907793),(1359,1187975),(1361,1035927976296177703),(1362,83022926921824),(1364,13651113095330943262770),(1367,1085496717980573866),(1368,12322934001327489499150),(1369,1089968428347703312),(1370,1139544862251368629),(1371,1026919682966675591),(1372,6863008549519725232191),(1373,6863008530825745580095),(1374,99517547561103),(1375,11745280135),(1376,1433735),(1377,981886985562701887),(1378,16175112368),(1379,1794195),(1380,9298240006267967250602),(1381,102816753819818),(1382,1139547610761887925),(1383,837768498281513018),(1385,9335169526511208620205),(1386,842269349196808334),(1387,38688983890914605919617038),(1389,85221144526906),(1390,6641602578040726118458),(1391,6863008546769201127487),(1392,102260823253050),(1397,12322906976431257542726),(1398,1058472918575866025),(1399,96217066496016),(1401,138553095626845),(1402,12617998475),(1403,37783396502000237560561704),(1406,13355929156955920621615),(1407,15200662114420902264912),(1408,74962293182682366792278184),(1409,1121521663353413804),(1410,120407731691654),(1412,139100570378413),(1413,1080963972637270070),(1414,819754100107386934),(1415,1135033558256771143),(1417,129207784128651),(1418,104581381609640741120475162),(1420,16174719121),(1421,8707921672960638042284),(1422,4612122918174683807776),(1424,8855491099955487432747),(1425,98967590600782),(1426,1035927975088218151),(1428,119853948862539),(1429,103916332499115),(1430,16712081577),(1431,139100771729578),(1433,96768767647783),(1434,106390084321065885076029457),(1435,8633913996085943459883),(1436,4464548965584470523936),(1437,981864992377716829),(1438,8412697181297912905821),(1439,98967590600800),(1440,5387097863744826122273),(1441,16711540905),(1443,1085494517749383337),(1444,1035926881885814886),(1445,44131105699797614385815567),(1446,9150620988537844391975),(1447,13651108582381641228307),(1450,12550791341),(1451,1080983763846643793),(1452,8634112112688173015079),(1453,747786514375139103323181146126),(1454,109412398870107956040917039),(1455,12617900177),(1457,12617883793),(1458,1761295),(1459,38689205305889983759122461),(1460,122408351372412926619615298),(1463,123315045737123898500644930),(1465,247607957310063223079140941863),(1466,123617129618052973334986786),(1467,1080943080641011759),(1470,11745312913),(1471,1116991675178483841),(1473,1117025210820075649),(1476,963229180482502800010052812884),(1482,1089987120515678387),(1483,96768768688143),(1484,8670956114573656211590),(1485,960671695881713977011655163933),(1488,981883686357368922),(1489,13872496542763753201720),(1490,16711647413),(1491,2072757),(1493,1139543212648358057),(1496,136354072633434),(1497,16711491729),(1498,8486322008206566809616),(1499,16979959953),(1500,1135043453593067613),(1501,221199),(1502,138544975421518),(1503,1135039055009685597),(1506,1089950282312065105),(1507,9298212957725321977899),(1509,1135039612953878697),(1510,133049564938337),(1511,14698029195),(1512,827016490425324027076103684110),(1513,109417084915129649931599914),(1515,8855473083357954695207),(1519,9187505471139035340972),(1522,4464548965584940433470),(1523,133051041529970),(1525,38689869393186286123597850),(1526,12765664862997775466522),(1527,8855274888140710928435),(1529,15827788350986566361114),(1530,6125867125761287662362824324538382),(1531,12765664863547799822362),(1535,133603213615274),(1537,106390084321065885076414496),(1538,102816753524860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2571229 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ec04583a7062d 0xc141818371066a 0x11aa181c39f02aa 0xc0c1fc8325122a) (w 0x96402f805d0bda 0x10dc0aa85d3070a 0x1c2c0ff8b0280bb 0x9741b2819700ba)) (q (w 0x10dc14184cf003a 0x1f0c3a780b1092e 0x2443ce87c50f72 0x1402d80410002) (w 0x5c40ae401d811e 0x16c0ff806d03c6 0xe8434f405f800a 0x234c34584791296))) (q (q (w 0xc142e9846b120a 0x15f4169417182aa 0x17c385838502e2 0x133c047801d0f9a) (w 0x1d3c24b84370506 0x4048879d0f72 0x554058805b0082 0x37c01d85ac803b)) (q (w 0x1a4412982550212 0xfcc169830105ba 0x1740b841098f8a 0xa9408488d3016e) (w 0x174c20a8075070a 0x1f0c3a78437099e 0xc14048879d0f72 0x55405880410002)))) (q (q (q (w 0xa0c02d801d15be 0x5444cb8ace8083 0x7d403481e31576 0x2b7c020870b03fe) (w 0xa0c02d8091003a 0x15dc5ff89d0803b 0x6744cc82010d22 0x16c04f801c8083)) (q (w 0x7424687c0803b 0x179c385401d8122 0xb740f381ff055e 0x154c3e580cd05c2) (w 0xa0c0aa8415054a 0x76048801d0f92 0x1d3202ec05b013e 0xb844cb8a4902fa))) (q (q (w 0x186c3f54069958a 0xb0c31840b19052 0x42602d8397050a 0x55602d8009041d) (w 0x67411f8ac913d9 0x56403881e482e3 0x564078812282b3 0x2bb43408a390556)) (q (w 0x5660b889d1033a 0x42a0cbc05b0399 0x16c11c80a701da 0x78e12382dc839b) (w 0x105a0e6c1cd0582 0x1340aa41e587f6 0x556085810d17ce 0x43c01181090c09))))) (q (q (q (q (w 0x554078865917ce 0x41416f41099262 0xd20e6c1cd054e 0x7341618681072e) (w 0x55407886590212 0x2e940cc41099262 0x7365e6882c82ab 0x2dcc1a8866f13f5)) (q (w 0x183431281d103a6 0x9cc1a8826883eb 0x79c16f82e1055e 0x7d6306862f03ea) (w 0x15a40bc823d0b45 0x16fc2ac83590b5a 0xb7415781bf071e 0xfd442f8301051e))) (q (q (w 0x245c1f983f907f6 0x1f8451986dd0a06 0x5e64168437032e 0xcb4441837f0751) (w 0x1a0c41e843916ce 0x65c45088c70b52 0xdb404b81f4847b 0x1d845b3832d047a)) (q (w 0x30c3a080e70872 0x16c3d9883d0fc2 0x25e0cb88a10d06 0x21645db839702cd) (w 0x1d0211ec383178a 0x5e4430823d16ce 0x20b43fb80970186 0x1f343cb881d039a)))) (q (q (q (w 0x1fc1e140978212 0x82c42c871d04de 0xb2c0f385a3010e 0xb741708741055e) (w 0x16c3d988e9072e 0x218203fc0c3179a 0x1f343cb807f0db2 0x30c28184310212)) (q (w 0x1fe0cb8bcd1142 0x844170817d1525 0xc45638658810f 0x265c04385a3011a) (w 0x21645e782111512 0x1fc1bc8383178a 0x217a018c82d012e 0x1fda03fc97f07f6))) (q (q (w 0xfec1f540318062 0x9c44d4087860a 0xe0c186408d805a 0x42643b8628812f) (w 0x14a20bcc32706c5 0xf8c1ba417d85a2 0x2acc1008a9c839b 0xe0c0e6423d8062)) (q (w 0x193428141cd8352 0x91e0618bcd032e 0x171c329855907a1 0x26a427884f709ea) (w 0xb441fd84010a46 0x20f43f0877510be 0x21f436288e710e2 0x221428183c50862)))))) (q (q (q (q (q (w 0x212c0618bcd032e 0x125c2bf807e84b3 0xc1c17981ba80ff 0x16043fb83bd0666) (w 0x1fc42582591346 0x22142eb88c9107e 0x30c0cb85030862 0x91c40e851d179a)) (q (w 0xc343a041bb90a6 0x65c0dd824790c2 0x15fc42541bb8186 0x17bc30984b110be) (w 0x1ecc3e68193042e 0x16dc27f805b02b2 0x20f43f087750a4e 0x21f436280310392))) (q (q (w 0x14740cb8a3311aa 0x91a0acc861099e 0x26920c9c0c3032e 0x25fa10bc40107f2) (w 0x1f844d1885f0622 0x65c43e86c5107a 0x217a12cc5af099e 0x85c12c83fb0602)) (q (w 0x140c1e281bb0326 0x30c5e68197110a 0x21642a980308327 0x1fc56983970326) (w 0x22140c988590062 0x4740618bcd032e 0x65c123819310b2 0x162c0be407f8186)))) (q (q (q (w 0xfec405820110b2 0x21f4362803110be 0x30c5e68197110a 0x214a0bec07f03ce) (w 0x185443081590da2 0x13c44918653159a 0x14a4293835b063e 0x7cc0fc88590b46)) (q (w 0xc441e87e10402 0xf14218887d0d8a 0x2f340cb88850a06 0x5f403f81e70186) (w 0x2a240e285a280ff 0x216429a8bc5132e 0xde411e87f70706 0x1b40b940c380fe))) (q (q (w 0xe0c42c85370186 0xde401887f7178a 0x52018c07f047a 0x14b450f407f82f2) (w 0xc6018882c8187 0x192c10e839d0a91 0x9e435d86bd08c2 0x6cc0b585210a0a)) (q (w 0x2a3c18d80430032 0x183431284bb03aa 0x28cc4cd85d71112 0x10e23a81a506aa) (w 0x3f607f80fd0c79 0x2baa0acc2b91479 0x11d4507416b8e62 0x176c15c88f482e7))))) (q (q (q (q (w 0x10cc21a892282f3 0x64e2c3803082fb 0x145a0cbc2c505bd 0x7cc14f8bff0ae2) (w 0xb140cb820103f2 0x7e4455829e832f 0x6ee16282df0402 0x65c0dd819505b1)) (q (w 0x178c3d3419580b6 0x66416c41978f62 0x4d4162892700b6 0x104c52f88a68377) (w 0xa9c2e480c70ade 0xa3c0e083db01ea 0xb7c57a82a90332 0xb1449388e905ba))) (q (q (w 0x1faa0ddc1bb026a 0x1e9c389882b0c2e 0x85e0e3878b104e 0x6ee16281bb1409) (w 0x47459085e31505 0xf2a10ec781043e 0x2f1a10fc8290bc6 0x72410e87c10bba)) (q (w 0x179210ec21f0316 0x8f63d8871b00c2 0x91e59f85dd0ef9 0x292408e8b2d06ce) (w 0x2b2c0ba829e84b3 0x254c16282dd05be 0x12ca0baca4904b2 0xb1422c82df0526)))) (q (q (q (w 0x8740ba847d12aa 0x213a0bac18100b6 0xc210ec8270bba 0xb04123425d8b0a) (w 0x17743db426f8586 0x213cc05b0f4e 0x1524251858107ca 0x18744cd805b08ea)) (q (w 0x187c468826b0ea2 0xaa60a385d30942 0x8344a98ba5048d 0x78c5bf42d1840e) (w 0x83410382d1023a 0xb6624a86e285a3 0x412179c2d108f9 0x11642598a630012))) (q (q (w 0x416149805b0652 0xa4c0828ba5046d 0xb440e4805b12aa 0x1f3a082c2df05e6) (w 0x1f42168c7c10bc2 0x8da179c7c10bba 0x255423e82c50afa 0x2dfa11bc24900b6)) (q (w 0x924166811d0cba 0xc5e51784d08607 0x254c5e583d5048d 0x29c05583168637) (w 0x85402d823505e6 0x8740a38259055e 0xc0c4a982790636 0x414124821f046e))))))) (q (q (q (q (q (q (w 0x4165968952814f 0x23442508a4d1521 0xa6431c863710ea 0xc211ac1470442) (w 0xbcc11a82378afa 0x254c0ba810504de 0x87211ac2af04f2 0x8764a982350afe)) (q (w 0x8d610e8ba512a5 0x8740828959048d 0xb140684105846a 0x256c1428b7e843b) (w 0x2dfa11ac11d05ba 0x47411a895b0596 0x3461e480d0846b 0x2ec2124c5870375))) (q (q (w 0x38400083330762 0xa7441983730c56 0x187431188d5119a 0x24c163806103aa) (w 0x255c0a385d306f2 0x83431041d580b6 0xa541d78bb084f3 0x1a8c2b789c70aae)) (q (w 0x12ac26586cb05fa 0x47402d89570a6e 0xbce24b820d0266 0xbcc0ea89df0725) (w 0x5d402d85870002 0x87c136811d014e 0x41413c84f10266 0xb14168849708fe)))) (q (q (q (w 0x41408e8245055e 0x7542c2896c83ab 0xdd20eac105023a 0x212122c4d112ce) (w 0xb1c170817b179e 0xde4122805900c2 0x2ec44b684c5168e 0x1adc26d829508ea)) (q (w 0x88414c86391192 0x255c15782c505a2 0x834097805b023a 0x754018847b05be) (w 0x5d4106827909e2 0x8d4082821f04da 0xd045974085820a 0x1f2c2f187c0820b))) (q (q (w 0x7562a0823682f7 0x91647685e3167d 0x1fd2179c2050416 0xaa217ec71b00c2) (w 0x178c42442a98442 0xaa42bf8303904e 0xc40f3817502f6 0x29c08280850526)) (q (w 0x65c10f82df0392 0x65a053c08500b6 0x1b6a082c08500b6 0x5d418182a903ce) (w 0x9142bf821f010a 0x2142be803102f6 0x29c16282cb059a 0x15c455a40a7820a))))) (q (q (q (q (w 0x2140538954820b 0xa6a042c08508fa 0x6ea053c2b10436 0x10c42fd41758b16) (w 0x65e143824482f7 0x91a10fc20714c9 0xa4e08e8255165a 0x91e1468287048d)) (q (w 0x2142d2821f05ba 0x169410f8293023a 0xd74298421f810a 0xb72092c509024a) (w 0x7245058b1b04de 0x21408e82470cd2 0x9bc249840484df 0x16042be8669024a))) (q (q (w 0x87c12380850b5a 0x14b458d4125823a 0x2140e482590602 0x2aba092c669024a) (w 0x81c04282db0372 0x4961478669024a 0x1fd20cbc28d032d 0x71c10b85e3047a)) (q (w 0x7240f38205043f 0x16c2c08001024a 0x49423e82cd05be 0xbcc10f423d8afe) (w 0xb7417082cb03ce 0x160402d80010392 0x49411e819708fa 0x2eac11a41258afe)))) (q (q (q (w 0x4944a9808512aa 0x5360a68a68843f 0x384212841d1761 0x2c6c30e89350cfe) (w 0x81c10684a105b2 0x1fc534843103ce 0x255c0e489270b9a 0x87c4b6850700b6)) (q (w 0x22c419988910302 0x214092895312aa 0x8d416288f0846b 0x254c4aa80850392) (w 0x17843a14235824a 0x107211ec1250e6a 0x2ec4073829d0a1a 0xb44247843110ee))) (q (q (w 0x83415789d10492 0x1aa434186ab0bf2 0x2a1450584ab093e 0x51c4aa80850a0e) (w 0x8d4239805b12ae 0x254c11e821f12da 0x189c275423d824a 0xb1c1368a7500c2)) (q (w 0x8f4314856f0126 0x12ac24f86ab0c4a 0x83404c8a0b064e 0x254c28385d3150a) (w 0x25b40a38955010a 0x11cc02d812512ae 0x87c11a89d1091e 0x1fc2e08b828133)))))) (q (q (q (q (q (w 0x8d424789d10132 0x25544a98507043e 0xb7a042c085024a 0x4c4aa80998402) (w 0x1162092c5d3010a 0x243c009421f823a 0xb7211ac5d3010a 0x49408e8235032e)) (q (w 0x2dfc0e78954824b 0x21400982e10602 0xb1416582cd0ba6 0x152c0184197824a) (w 0x8040fc8244846b 0x174c0428013032e 0x49609282cb059a 0x1a616f8069120d))) (q (q (w 0x65e180812512a5 0x4c0cb820108f9 0x21609285d3010a 0x138a092c3870c2d) (w 0x207a0cbc6791086 0x8f604288550b06 0x210c55b81dd0cc9 0x19e41558197114e)) (q (w 0x16c1044197855a 0x7761558005032e 0x8260ee8a390d31 0x216c184814f172d) (w 0x21043f181730b66 0x26042a288430ef2 0xce426c821511ce 0x2142eb86b708ea)))) (q (q (q (w 0x53c4d78862829f 0x77434c822b0ff2 0x53e0cb8031109a 0x21540a78989103d) (w 0x53e0ee8699015e 0x10c42e285bf10c5 0xddc182880d0766 0x71436480f700b2)) (q (w 0x28c0e5833309e2 0x2334376814f0222 0x21343fc88a110fa 0x1a64115819713a2) (w 0x21410482af03ba 0x77434c822f013e 0x44402d8a708223 0xaaa088c2ad032e))) (q (q (w 0x4420a7c19d0cca 0x53e0ce814f15da 0x53e0a7807111c1 0x2be4c480af13f9) (w 0x8f20b9c385105d 0x1a6438f81730da6 0x1c4037806d0ff2 0x53e246814f00b2)) (q (w 0x244561801d0fa1 0x5ce0ff8300803b 0x18ac2798a3b0cc1 0x2141cd4197810a) (w 0x8262b0885083bb 0x2c9210acb4b12d1 0x1d92115cbb500c2 0x1114260422f838e))))) (q (q (q (q (w 0x1ec439487b70f4e 0x1e242f942458f42 0x8b61168030848f 0xc2124c8a70061) (w 0x153c01842598aa2 0x8e629d823884db 0x11c2137c53b0775 0x2142364287810a)) (q (w 0xa4e042859c851b 0xc2154c0850b3d 0x155401842ab876a 0xb460428526858f) (w 0x16fa16cc0850a45 0x21429242db810a 0xc0e042846a85e7 0x14a2184c53b0b21))) (q (q (w 0x14ec4e84317810a 0xc7e04288828637 0x21f2192c08513f5 0x2144404329810a) (w 0x5960428164866b 0x239a1a0c0850c19 0x2145194351810a 0xd6604288a086ab)) (q (w 0x28021adc0850bad 0x25dc018435d810a 0xdb6042853e86c7 0x27021c7c0850a01) (w 0x21444243938a76 0x83e29d820e872f 0x22521cdc53b14e1 0x2143b0439d8a76)))) (q (q (q (w 0xea6042888a874f 0x140a1d7c0850979 0x14ec2a143b1810a 0xed629d8a408767) (w 0x23d21ddc53b1291 0x21456b43c3810a 0xf3604284d48797 0x2d9a05dc0850175)) (q (w 0x21454743d1810a 0xf96042860887ab 0x16e2209c0850abd 0x2143204417810a) (w 0xcbe042832e88b3 0x298222fc08508bd 0x2143b5446b810a 0xa8e04282a288db))) (q (q (w 0xf22237c53b0ccd 0x14ec30143c98a76 0x11ee042899088e3 0x8a223ec0850ba1) (w 0x14ec22342298a76 0x89e0428226888f 0x14ba23fc0850a25 0x2894018448d810a)) (q (w 0x12c604286fa8943 0x2faa25bc7250061 0x14ec1dc44b9810a 0x12f629d868c8773) (w 0x2fd2259c53b0965 0x21402a44c5810a 0xb2629d82c880ab 0xeda228c4510061)))))))) (q (q (q (q (q (q (q (w 0x2140d243b7810a 0x120e0428482834b 0xbba056c0850159 0x2140af42ef810a) (w 0x21429d81aa82bf 0x55e29d81568357 0x2a2a265c0850ad9 0x14ec21744cd810a)) (q (w 0x134629d857a885f 0x202269c0850b79 0x14ec1784081810a 0x18e042806285e3) (w 0x18ea26acbff0061 0x21405844e7810a 0xbde04282f68163 0x76226bc08509ad))) (q (q (w 0x14ec18341d98a76 0x13ce34b8030860f 0x2e520fac08503e9 0x21433a44f78a76) (w 0x10e042804289f7 0x342042c08502d5 0x41401840d18a76 0x416383882e8063)) (q (w 0x5c20b5c4750f35 0x4840918201165e 0x67407680f1142e 0x2bb418d84f289fb) (w 0x2d54247863309c6 0x138e0ce84fd0cf2 0x72c0b8849307ad 0x67427e89af09c6)))) (q (q (q (w 0x80403444e3894a 0x1406097898480d3 0x17421d8bf306b1 0x16c08f84b28a07) (w 0x140c46d812d058a 0x1a6c49e834f01c2 0x1294078896909c6 0x138e0c988b901da)) (q (w 0x10ec15c83cd0539 0x67c1b243cd81ce 0x207a0cfc00300de 0x12ea1b2c81107f6) (w 0x27a43ce44bb895a 0xc7a282c7c90f8e 0x1eea284c7c113b6 0x14363e587c10352))) (q (q (w 0x31a289c22109a5 0x12c18a8903128e 0xfc42c5810f0056 0x28f420687b4818f) (w 0x1edc394879d0572 0x10c43d5891101ea 0x1c2453d87ae862b 0x1a0c08987b110ce)) (q (w 0x113c1ac831f0982 0x10c43d080e10f4e 0x1e943d5840907e6 0x31c0148729062a) (w 0xe74063840b073a 0xf2452a82e0818f 0x44c3d887090422 0x1e9c229831f0982))))) (q (q (q (q (w 0xf4c1f984310052 0x5643db844b0e52 0x1e9407a87290f3a 0xa406380010972) (w 0x1ed421887a101c2 0x84406a82e0818f 0x130408987b10e12 0x1e9c1f98029063e)) (q (w 0x10c439487a1018e 0x35607384b8818f 0x10341ef80c71179 0xa41f9831e818f) (w 0xe760d487a0862b 0xe743d88447080d 0x111421c87b70f4a 0x1ca41f987ab062a))) (q (q (w 0x22e218ac40d0052 0x44c38489f112a2 0xc563d38729062a 0x5621e4c1a90f61) (w 0x59c3d843d3888a 0x1c245db8a55149e 0xa3614683030226 0xe74233899505a1)) (q (w 0xe4c278851514aa 0x10e43d284470f62 0xf4c3db80c7051a 0x1ed4241868b0d8a) (w 0x1e743d38407081a 0x1ca41f987ab062a 0xa41ce40c78052 0x129c29b428d87e6)))) (q (q (q (w 0x2cdc2ff80130402 0xccc27284dd09b2 0xc1a18ac4f10f5e 0xd6c35b83151386) (w 0xe4c06380290376 0x1ec408e8263023a 0x1e9421880c7051a 0xa1c1bc87290872)) (q (w 0x6ec3ce426387e6 0x98c3458483051b 0x2f3c4814263818e 0x1c2454f8307958e) (w 0x1e9413183158226 0xc7a131c7290872 0xa439483f3062a 0x354146431584c6))) (q (q (w 0x1ca413183150f4a 0x1e9c06380010052 0xc04108824484c7 0x1e9c26f81130e12) (w 0x98c3db872907e6 0x27243d2428d8052 0x28f425c879d055e 0x137c22283d301fa)) (q (w 0xca4376872907e6 0x401482630f6e 0x1e9c14687b5018e 0x3f647e8350818f) (w 0x7ec3c2426392ba 0xb2c586415382a6 0x2edc52a82e105ba 0xa3630c870883f7)))))) (q (q (q (q (q (w 0xe9a0fdc72903f6 0x1e7427887af0702 0x1dfc0d182db0cb6 0x7fc3d882af146a) (w 0xb840b382dd145a 0x44c384844514aa 0x1edc19486ed0f4e 0x64a18ac02903f6)) (q (w 0x1ed448986cd07a6 0xa418082e105be 0xe063d381fb0f6e 0x1e9418ac2050629) (w 0xc0a1c9ca9f060e 0xca41c0839d8d16 0x1edc3d384450052 0xe4e1bc839303f6))) (q (q (w 0x71429a83810489 0xa417082df14aa 0xc54394839303f6 0x2a7c18387a50e52) (w 0x240a014c729051a 0x14e2122c06700d6 0x7a4368428d89e2 0xc1e21b83b083d3)) (q (w 0xec218ac5b30761 0x104a1c0c7c113b6 0x384236439380c2 0x101e3498826874f) (w 0x10263e787150a11 0xec427d81050e85 0x10365088810820b 0x113e3a180e7103d)))) (q (q (q (w 0x2a253c20100fd 0x29e226ec2850516 0x13c55244df8196 0x2b1c217810b021a) (w 0x1f04070840d09cb 0x14cc16e45098376 0x20a41e1846f055e 0x1e2c0598513080a)) (q (w 0x26ac56080c1006e 0x24442258ac709ca 0x1f0411088250892 0x204201bc5090376) (w 0x1f04048803701aa 0x7ec21880330376 0x1bda01bc73500b6 0xb1416e85810592))) (q (q (w 0x2ce02d85af0f82 0x247423785131051 0xa2c1478285167e 0xf6c48644058b5e) (w 0xb8416682cb167e 0x384059840505ba 0x7ec01b80c50216 0x44c467403780b6)) (q (w 0x231c1ac40b38d82 0xeb41f981c70606 0x1a540bb820d08ae 0xb8416682cb0166) (w 0xdc02d843105ba 0x4fc0a2811682ef 0x86411187c30f92 0x1754134836903a2))))) (q (q (q (q (w 0x2d40628059064a 0x18bc312810b021a 0x45e1ac8a470682 0x134c39e81130e31) (w 0x45c07082810442 0xb2416f878103ce 0x2cc166890f08de 0xa2c1478285054a)) (q (w 0x7ec01b817704e6 0x151c107403780b6 0x45e078839b0342 0x2cfa0bbc5af0dfd) (w 0x1abc0b241a18596 0x7ee1cf830e82cb 0x1ea45b4897102c9 0x25a10cc7b50f3e))) (q (q (w 0x1cac3dd87cb0502 0xf243d342238fa2 0x352164c0290f42 0x233c5d08acf167a) (w 0xc3e4c0835081ab 0x8845488b330531 0xf26078839a875b 0x25a215fc2bf105d)) (q (w 0x24f45f6869b0672 0xd521edc0e101da 0x18421edc3db0cfe 0x2b041ed440581e2) (w 0x16c04f8001080a 0x23427e43db821a 0xf6e086810f07b6 0x2640648aed1795)))) (q (q (q (w 0x205204cc201158a 0xecc0ed8197015e 0x15fc07688370466 0x1d9c0b883870626) (w 0x1b0447682f50922 0x1d3459186330efa 0x1c402c84050db6 0xb04157809900da)) (q (w 0xe1c3b28836815f 0x1b04476809f02e2 0x7e448f8b230c66 0x16c16080af03ce) (w 0x6ec1ed809900da 0x16c25e82dc8133 0x2bc0eb82de815f 0x133204cc3db0132))) (q (q (w 0xa0c00940c9873e 0xaea04cc09902e3 0x3cc46f4197958e 0xb2c55c41d781de) (w 0x2fda0edc69505ba 0x16d426642338876 0x8841cf846d0972 0xff413a81688627)) (q (w 0x12143508ba307ee 0x21c425687d90ec6 0xd6c2fa8355122e 0x2261a887510112) (w 0x2b1c5e78a9f0ecd 0x4dc09981390166 0xbec47d844d104a 0x108c3f7416985f2))))))) (q (q (q (q (q (q (w 0x1a2c1bc89791076 0x10c441284830762 0xa7c3e2816911f6 0x5a609b81330272) (w 0xf6e41d83830fdd 0x25e41ed4449904a 0x1ce21edc82506f2 0x5a43be8825061a)) (q (w 0x4e4099813707b6 0x18f4222873887b7 0xcd448b89f9055e 0x162c1d9827d06aa) (w 0x5a43be882504ba 0x210c09c81370266 0x239415782da866b 0x159c2b2827713f2))) (q (q (w 0x22423d838b122e 0x1d8c21b817f06aa 0x5a43be88250fb2 0x12b402d87ab04fa) (w 0x2d243ac8a7f1076 0x4e40998137066a 0x2f3c47940899086 0x20540598ac7153e)) (q (w 0x4cc17a81390112 0x209417d82f9026e 0x2b743b3408987b6 0x3140858a9f00ce) (w 0x2cc2228159116e 0x210c04481930e72 0x4cc0b4877d104a 0x2261ed8139026e)))) (q (q (q (w 0x11140b384490605 0x1df441287390166 0x5a4194868b07b6 0xfcc09b81330272) (w 0x1244044828f0b5a 0xd2405f4089892a 0x114c40a81cb080a 0x1df416a805d0f1e)) (q (w 0x4e402d829f0f56 0xbe409b8133091e 0x2443e2849305f6 0x23241ad405d8112) (w 0x2fe07889ba8113 0x4ce13982af0759 0x218a09bc9c506b1 0x8845334139856a))) (q (q (w 0x195446f847506a2 0x10e425441598d36 0x1ec438487a50e52 0x88436341698f4e) (w 0xd041158a72853f 0x174488422b87aa 0x3602e800c856b 0x1a005c05d0015)) (q (w 0x1743a6400780ba 0xbe602e855c85eb 0xd7a049c05d0125 0x1745ef42fb80ba) (w 0xd2602e83d6866b 0x1e320ccc05d0331 0x174299435f80ba 0xd8602e8360875b))))) (q (q (q (q (w 0x422020c05d0081 0x1740aa410980ba 0x1fe02e807e82ab 0x13721d9c05d094d) (w 0x17406a43d780ba 0x1b6c0298b3e80bb 0x97455140d5932e 0x62c05d83d50442)) (q (w 0x3540f382010026 0x1cd415c80911052 0x74206ac05b0f4e 0x62c1a0862508ba) (w 0x80410880130e26 0x1f04048882903ce 0x11841588b9a83a3 0x88407280e30176))) (q (q (w 0x97409f81450a26 0x208c3eb875f1546 0x244009805b0f4e 0x1034492829c8563) (w 0x91c59f429d8316 0x20a414e80530db6 0xabc07084e680a7 0x268402c8052848f)) (q (w 0x189400988290562 0x1cd404883410bf2 0xb8445d82f48027 0x35448e4053932e) (w 0x22ec00981c9132e 0xb840e887c10026 0x2b1c594401383a2 0x1c4036858d11ba)))) (q (q (q (w 0xd64466805900de 0x1fac3e080911052 0x78413881a681ab 0x29443f541d18b32) (w 0x4f454880311062 0x23443898b3f13d6 0x79c0fc81ff03e6 0x24441581d106a2)) (q (w 0x1e9c41487c10026 0x1bbc05841d180b6 0x27c0ca80f51022 0x20aa14ec0e100b6) (w 0x4c0e880d581aa 0x4c06a41d1853a 0x16343698b2881ab 0x1a41ac882b119a))) (q (q (w 0x237406a809f032a 0x164037807100da 0x4343f5805b1052 0x7e40d040d583a2) (w 0x68658482e105ba 0x8ba0e8c0d504e6 0x4a117c1e703fe 0x1f0214ec1d100d2)) (q (w 0xb82158c091013e 0xa7441582b1045e 0x35413981d11062 0x1a206ac05b1052) (w 0x1a610082df058a 0xfaa0e8c5010a31 0x107419d836b0172 0x291c233837f0962)))))) (q (q (q (q (q (w 0x1a3a117c3590d06 0xdda14ec2e905d6 0x6944668181172e 0xbac17382e506b2) (w 0xba417589a6834b 0x24412e82b1861e 0xc3c0ba87b8861f 0xf9c1fd87d682eb)) (q (w 0x1f9414e86d7148e 0x162c3f187d502ea 0x97417482e50afe 0xfec11b87e282eb) (w 0xba407e83e70fae 0x2241b840fd85ca 0x64c07e87d48113 0x1d1a14ec2b101fb))) (q (q (w 0x1ee40ce81cb0186 0x3f418d8257053a 0x2243e940c382ea 0x30c1bc82e705ca) (w 0x30e444835a8113 0x2243c181470946 0x5d43ed82eb05ca 0x22dc37883688113)) (q (w 0x2334173837700b2 0x51c25186a9148e 0x1f6c17282eb0f06 0x1e0a07ec7d302ea) (w 0x24416a87b90692 0x5d603480898112 0x5d43dc80910349 0x1f4c04487dd0402)))) (q (q (q (w 0x21a43eb408981fa 0x1f7c17382e5119a 0x27a044c7d30112 0xd6404887b904ae) (w 0x16c3cf40898112 0x24c29a40898112 0xbfc1ca83f08127 0x57207ec49d0a92)) (q (w 0xbea0bac89b01ee 0x67407b8ad50cf2 0x72e0dc82f8834b 0x2d5a097c12f0af1) (w 0x95e18f83970872 0x76a14ec4e30505 0xa0c0edcb0900b6 0x2b1c56f42b1854a))) (q (q (w 0xa0c14e805b116e 0xa940ed801c8507 0x27c141805b0882 0x6ec15841db80b6) (w 0x2b040eb41db83b6 0x244220801d032e 0x16c04f81db00b6 0x2461278a58803b)) (q (w 0x107c01f825f130d 0xfdc43d83cb0832 0x74044839f07fa 0x107c338867a807f) (w 0x22443d840306ee 0x46c44c8768813f 0x30c24f4197822a 0x13ec3fc40c3803a))))) (q (q (q (q (w 0x2441b041db803a 0x93e04487728123 0x741d4826107d9 0xa0e157829884c3) (w 0xa76145828511d9 0xa96563889f1055 0xfcc13f828f01b5 0xb5600e84b88563)) (q (w 0x95c194822f0739 0x20e43b883df0562 0x20ac39f80e11036 0xa7212bc01d0fea) (w 0xb7416f84eb0382 0xd1c433833310a2 0x15434182af0302 0x64c00e835908da))) (q (q (w 0x2f440d82571012 0x289c3e580a101c2 0x24bc39f8ac7000a 0x20ac152805b0f62) (w 0x740e941c18fea 0x95e00e826883a7 0x9aa132c01d04c9 0x7418f4269803a)) (q (w 0xa9600e8a0284d7 0x1b72158c01d110d 0x7419242e5803a 0xba600e832885cf) (w 0xd02175c01d0981 0x741a8430f803a 0xc9600e8354863f 0xd6a194c01d06b1)))) (q (q (q (w 0x741ae433b803a 0xd2604486e48683 0x17b21a8c0890bd5 0x22418843558112) (w 0xd6604486508623 0x194a1adc0891245 0x224230435d8112 0xda604483a086c3)) (q (w 0x10421b8c01d071d 0x741cb43778112 0x5060448140871f 0xea21cbc01d1119) (w 0x741d7439d803a 0xea600e83b08743 0x2da21d7c0891431 0x7451e43b18112))) (q (q (w 0xf6e0448b6e8797 0x2ce21f3c01d14a1 0x7458e43eb803a 0xf5600e83d487db) (w 0x17f21fbc01d08a9 0x22420b43fd8112 0x101600e84588807 0xa8a208c0891235)) (q (w 0x13ba151c089003a 0x7423d4417803a 0x6a600e81a88833 0x14220ec01d17c9) (w 0x741db4051803a 0x22e044808a876f 0x2b2186c01d0619 0x740af40ad803a))))))))) (q (q (q (q (q (q (q (q (w 0x6ae00e81aa82bf 0x132a20fc01d08b5 0x742664441803a 0x112e00e85888893) (w 0x2c2226c01d0cd5 0x7426b40b1803a 0x5fe00e817e88a7 0x15a0eec01d03b9)) (q (w 0x740fa4057803a 0x7404b41f58112 0x22400e8042812f 0x226044817c8087) (w 0x2120bec01d0479 0x740e64085803a 0x8f600e84fa839b 0x172082c01d0209))) (q (q (w 0x74115405d803a 0xf4e00e83d28457 0x562111c01d0445 0x7409b4159803a) (w 0x98e00e8262826f 0xc1a22ac01d0a19 0x744d04307803a 0x102600e840888af)) (q (w 0xe02164c01d0591 0x7418a4381803a 0xc4e00e8312862b 0x322117c01d045d) (w 0xb2c10f401d803a 0x34616280d08193 0x26d210fc6250989 0xd841ad44598a02)))) (q (q (q (w 0xda412f808a88b7 0x1aba045c0b707c6 0x5b427a84bf06b2 0x77a0b6c31705a2) (w 0xcf448043e39592 0xa64022829a88bb 0xadc0da82da808b 0xade117817e836b)) (q (w 0x7aa230c3610bd1 0x44c386402d805a 0xfd443d447b8e5e 0x123e5f787b0890b) (w 0x12465e88b5706e9 0x5c2249c3ff04d5 0x19bc17341ed83da 0x20aa24ac22108da))) (q (q (w 0x1f0441480130d4e 0x129e05a85d48947 0x15e3a280570e7d 0x12c64f98bab0635) (w 0xc3a181c8c70605 0x12e641487c10f2a 0x3436d828b1219 0xd400344bd8142)) (q (w 0x22dc0258073075a 0x2e9c01b88e91172 0x2d044d544bf8326 0x243c56084bd01f6) (w 0x12c06284bf09c6 0x12fe5d388b9116e 0x162c0f384130ca9 0x64c23682af05be))))) (q (q (q (q (w 0x2edc0b884bd11be 0x12fc2c789f102ee 0x31402d8029174e 0x38445b804b00b2) (w 0x176447b41779172 0x94c06d80d70816 0x31445b899705ba 0x238206bc2850262)) (q (w 0x104c1e586550afe 0x138c49e81710876 0xabc45c8689059e 0x22dc025805911b6) (w 0xb840df84bd03ce 0x4c645c80c505ba 0xf2c158846511b9 0xa3c34c8273055e))) (q (q (w 0xa741f388368797 0x80457783e312d2 0x79c209817103e6 0x236c32a83cb05be) (w 0x5740148059023e 0xc3a14ec05b0516 0x7cc5648171043e 0xb7c0cc81e7040e)) (q (w 0x6443e4421f80b6 0x1bb43e787d1019a 0x5c40e0847f08da 0x6e40ef896f09d2) (w 0x87c15782d7038a 0xa744628947001a 0x1642c5848102ba 0x22e407088b70096)))) (q (q (q (w 0x35c098828f0516 0x16c01481770326 0x25bc236846a8097 0x9cc15782d7038a) (w 0x120417486df043e 0x38402c855b0b16 0x1d0c15c846c819b 0x238c07080cd0f9e)) (q (w 0x20c40898744819b 0x12c4f881770e42 0x57659581988263 0xeb41618199015d) (w 0x31445c853d0c0a 0x1645b8023000a 0xa2c14780cd0759 0x22dc45c80f511c6))) (q (q (w 0x35c0258131000a 0x16c01481770326 0x12e06c826e800b 0x5c2057c1e70989) (w 0x38402a40cd935a 0x119c0d882da81af 0xd6416c82f3024e 0x3662b283cf06ee)) (q (w 0xe2c20e85b305b1 0x9dc13a829301b2 0x106448b86c50dbe 0x3661fd832505d2) (w 0x2edc1eb8a2d106d 0xbac3f94131974e 0xd3440c843910a2 0x34c39e81130e32)))))) (q (q (q (q (q (w 0x19c086810f0092 0x12639e81130e32 0x384194822f0605 0x1a6c05e810b0fe6) (w 0x20d43b68a9f0092 0x1402d87af0066 0x1c641a688190872 0xa22024c73d0226)) (q (w 0x77441b84ab04aa 0x79c10282dd10a2 0xa3c1808bb302ce 0xfcc23483fb10aa) (w 0x1cf408987190092 0xea4024c0050066 0x1a6a033c8190872 0x2fe54f8931017e))) (q (q (w 0xe0c0da83af08f9 0xf4098833f10ae 0x1f240738439106a 0xf61a68819017e) (w 0x7d427080b9100d 0x1640b8887b0072 0x43c2c787f30142 0x1a6c04780bd0216)) (q (w 0x10141ca83bf007a 0x1a0c46a8347065a 0xba419483250dda 0x20d43b68067063a) (w 0x2a7c02d87af0092 0x2fc3e480e707e6 0x9ac39e834d1032 0xd3440c873d0872)))) (q (q (q (w 0x256c41b40398092 0x1fca01ec65d174e 0x124033c38f070a 0xc32050c0390e32) (w 0x71439e853506f2 0x1244cb82df106e 0x2fe01e88570cba 0x13c4060803b0a61)) (q (w 0x11f406d80df06f2 0x1cf4129830d088a 0x81c41b828505ba 0x197401c8049017e) (w 0xba4376803d10ae 0xf605083f30077 0x211c2a2849904d1 0x8dc2bf85590442))) (q (q (w 0x79c18b84ab0b5a 0xf8442a828f0602 0x16c3d78049047a 0x21441c680a107e6) (w 0x1b1401c8719007a 0x18bc192899b05d2 0xdd43f940bf861e 0x3141f8805905fe)) (q (w 0x233405f8807116e 0xe3405083f30652 0x1c641ca803d10a2 0xcac403403d8072) (w 0xaa205fc58b0afe 0xc541ed84ff16ea 0x824200831105b2 0x12441a876d10aa))))) (q (q (q (q (w 0x34e1e28851108e 0xc5c22484ab0d09 0xc0411b81e70442 0xe3425480d3051e) (w 0xfcc05f803b10a2 0x28434586c50dbe 0x1ebc024803d05d2 0xee01c871900b6)) (q (w 0x45c41b80350d35 0x8dc16e8239037e 0x16c147830106ce 0x12c1f8403d9262) (w 0x3d434d802b0046 0x31445c819301e2 0x21541fd8807116e 0x19c1f98931007a))) (q (q (w 0x1c64024803b0f92 0x5cc0b840398072 0x2a4424c84768077 0xff421a82bd013a) (w 0x17bc32783590d3e 0x641ce403d824e 0x3dc0b84017802e 0xe440ea82688033)) (q (w 0x6940b8404b828e 0x7ec323808880cf 0xe3c523895f0632 0xd6a044c32904d6) (w 0xdfc04ec32307de 0x23f4464825f087a 0xc7c19d826b071e 0x2fe47e831e8143)))) (q (q (q (w 0x34e13181ab0fd1 0x36e02d81f3025d 0x6b206fc2af074d 0x108c1c183f507f2) (w 0x1f0c22a83bd060a 0x39e3e587c70f76 0x1efc16982e50fa1 0x66c07c811081ef)) (q (w 0x6a442440f98d32 0x123c26841118fe2 0xe3a08bc3251336 0x12bc1ae412f8716) (w 0xe8c1cc833706d2 0x6ac1de8383093a 0x23340cb830503fa 0xc7c3a88329148e))) (q (q (w 0x244c164413188ea 0x5de169845482e7 0xea20c8c4ed026d 0xfec15141998dde) (w 0x36625680d88337 0x213442a83830159 0x6963fc881f10b6 0x24a0d5c3410ff1)) (q (w 0xbbc3fc41ad8406 0xd5434f41b18846 0xf9442041b588f2 0x5961d88164837f) (w 0x7163e782ef0f81 0x6c617781b110b5 0x756244848b1451 0x20420fdc29704d1))))))) (q (q (q (q (q (q (w 0x100418840b18162 0xc42101c6c507fe 0x6a42118a2b07fe 0x100a104c1d50706) (w 0xc1c1728a2b07fe 0x1efc3dd855b086e 0x1a2c3e187cf0fa2 0x136a10fc2e90dda)) (q (w 0x136a117c18709f2 0x23c20c3c1870366 0x141c31485cd04da 0x24c15a8a750852) (w 0x141c1b18327002a 0x21c2648848802b 0x80c1f5409387f6 0xc420d9c2e90352))) (q (q (w 0x1f42101c2ed06ae 0x1eea129c7bf060e 0x6dc03f42558b62 0x1fe478889113e6) (w 0x6de283840f0da9 0x9b63f983cd0e5d 0x9be14384b516ad 0x9ea13ac0d502e1)) (q (w 0x156c40f42778372 0x1cd2143c5451042 0x235413642898c02 0x20a2136c9170cfe) (w 0x196c3e840498092 0xa5e01c88288527 0x2c8a14ec6951691 0x80c1d442a98d2a)))) (q (q (q (w 0x46c0da42038712 0x4be200812e8237 0x6d60a381fb0919 0x36600280d90065) (w 0x2ee10d82b30175 0x6b40848235036d 0x141c1b182010766 0x6b606c87d08213)) (q (w 0x6de17486c50405 0x1f1c3df816f0f75 0x1fea05fc0bf03f7 0xea2101c7e904da) (w 0x62402a426d8862 0xb2c57082928567 0x81415787cb159e 0xb8416e82110416))) (q (q (w 0x4c3798406840b 0x264c16e42938f82 0x26c07082af0216 0x273a04dc2210a26) (w 0x2cd442740438086 0xad60a38bb517ae 0x2d416e80df0215 0x884548826904e6)) (q (w 0x5c4149829684d3 0x43412382de8527 0x115c1ea805903ce 0x91e0c5830f0c4a) (w 0xbd215ecac70d31 0x8041708997039e 0x1f3a0e7c11d0452 0x39c0d985ab0b02))))) (q (q (q (q (w 0x1eec3e387cb04aa 0x231c46685af0f86 0x99c1d442d78652 0x25a406085f084cf) (w 0x90455f869885b3 0x1954104866c8483 0x231c16c80c5157e 0x72417486c50652)) (q (w 0x105418489470482 0xb6656389688413 0x108c18281d506a5 0xb6e1fc83f50706) (w 0x10542f880c105b1 0x2b1c560866c85db 0x2b1c560865485e7 0x105417682f305b6))) (q (q (w 0x2ecc17d42ed8392 0xe3c0e3806d0836 0x8242c085ab05da 0x133c02d88d9121e) (w 0x231c46685af0636 0x82617486c50652 0x6bc2ca859b0079 0x20423680a712f6)) (q (w 0x16411581dd05a2 0x43c3bd871701c2 0x33c4f8873b0216 0x16c1ef89470caa) (w 0x260418785f90c5e 0x1b140ea8383063e 0x231c21183c505d2 0x2d2201ec1a90652)))) (q (q (q (w 0x2e9c1478655006a 0x23a401e82f7158e 0xe0c2118431005e 0x2c945eb8147027e) (w 0x9a408a820902e2 0xc3c463862f05ae 0x1054267805b0652 0x2afc4d5403d8b5e)) (q (w 0x9cc17380b50216 0x9a455181710342 0x1f04110830f0c5e 0x7aa01ec05b007a) (w 0xa0a040c947094a 0xc2407381550442 0x146c0c080810b56 0x133c02d88d901b6))) (q (q (w 0x231c46684150636 0xf418785f90652 0x71c1868250814f 0x7ac19989f100ae) (w 0x5c419488cd0c7e 0x51c13441a1928e 0x6820d7c65511be 0x686053803d0636)) (q (w 0x684104c0f31171 0xbc0e3826c8343 0x16040d0402f979e 0x213c04b873a8343) (w 0x9a40a38b2517ae 0x5c40d085ab01ce 0x1054267805b014e 0x18bc19488c7119a)))))) (q (q (q (q (q (w 0x552053c03d061e 0xf8c18481810506 0x2a8c0b888d90102 0xc6c02d8269027a) (w 0x88418785f90c5e 0xf601e80a70f82 0xb7a053c95b039d 0x804073c997059e)) (q (w 0xac1f841a181b6 0x42c08783f3084e 0x6bc06789f10882 0x251c0d081710c7e) (w 0xc6c053830f0c5e 0x73e0798b128057 0xb82015c31b0056 0x94606d8201066a))) (q (q (w 0x1f1c53e8a9f0e15 0x2ed2136c5ab0f76 0x1cec54f8445044e 0x9a40a38b25109e) (w 0xca4466805b04da 0x6ba113c30f0c5e 0xc3c3178227158e 0x9440b8863f0666)) (q (w 0x29c02d802b0612 0x5c2015c31b039e 0x18bc1348aa30342 0x29c01587c1061e) (w 0xae18d805b007a 0x32c4ed80d70215 0x27740c0811f04ce 0xc6c02d819f094a)))) (q (q (q (w 0x32e18d89dc807b 0x5760ae81350345 0x32c0d0c99f1625 0xf618d803d02ba) (w 0x99a0d1c06d0ae9 0x57406541af95e6 0xf6015803c8197 0x197a113c25504a5)) (q (w 0x2d0c02e426d818a 0x277418481550596 0x16ac18d805b121e 0x1efc4c6826882ab) (w 0xa0e187862f00b6 0x55416bc15d13b9 0xb9e18d81a10636 0x4f40d181c70331))) (q (q (w 0x89c187862f04d2 0x666015803d05ce 0x2c945eb8c03109d 0x231c1348283028e) (w 0x89c187862f0652 0x6640b842ed80b6 0xac01e82e705da 0x42c0c080d6807b)) (q (w 0x5c40cf84df13ba 0xc6c02d82691546 0x1cd206bc30f0c5e 0xc74419419986da) (w 0x43c01f8059013e 0xf1c05a80b9016e 0x21ac0b7830506e2 0x1fac06b85ab073e))))) (q (q (q (q (w 0x1f043af8811104e 0x1a0c4c0803d1046 0xca418f88cd148e 0x4cc10f403d8056) (w 0x80412882e105be 0xc6c048851d099e 0xfe18785f90c5e 0x27e01f826d0195)) (q (w 0x1bb434185f90331 0x20c42418329061e 0x24404f87c11022 0x2dc242409f8636) (w 0xdfc17282a50172 0x1eec12987d103f6 0xe7c4758329148e 0x1cea065c31f1302))) (q (q (w 0x32c134832d028e 0x5c40ec8283073e 0xfc341862f1302 0x16ac194830f063e) (w 0xfe18d8091013e 0xc141898a31026d 0x209c3f58831073e 0x16ac01f87c11022)) (q (w 0xac01e8091013e 0x2b0434c402b8636 0x68c0e3823d158e 0x172c34e8a8c807b) (w 0x2dc0c482af06a2 0x17e424a80550536 0x88418f8981061e 0x2a4083815e807f)))) (q (q (q (w 0x43421580b5004e 0x51401f80e10216 0x4f408a803d02e2 0x6c4218817704d2) (w 0xca418788c70c5e 0x1562d584cf005e 0x27e0858abf03ad 0x5241998a8705a1)) (q (w 0x75c02c806b06e6 0x152054c10b021e 0xac2c5857f092e 0x32e2c5817680ab) (w 0x12545df81cd1779 0x42c08780e100b2 0x9fa06bc329119a 0x9c19982d91562))) (q (q (w 0x434216815f00b2 0x35c05a849501c2 0x231c0d88431119a 0x1ac19740d78652) (w 0x42c08780ef03d6 0x162c06b85aa820f 0x15fc02a80cb005e 0x2e64275402f8056)) (q (w 0x71c168803509e2 0x277c145815d132a 0x2b1c5d38b3f0d2a 0x1b142bf882b08de) (w 0x5e201ac7c10906 0x441a8873501ca 0x16ac1d18ac703d6 0x11dc0e7869d0b16)))))))) (q (q (q (q (q (q (w 0x156c363854508e6 0xc7c4c080351062 0x1d7c415882f0442 0x125c267802f0f82) (w 0x18ca017c02b0afe 0x2eac0538a85029a 0x156c0b2405592b6 0x1f3c0e282d31456)) (q (w 0x16ac3e187bb0fa2 0xba436f8329118e 0x1afc11882de814f 0xfec15e40d78402) (w 0x42c05a815e81cb 0x231c072854d01de 0x2a7c19741338652 0x3cc1a2842e829b))) (q (q (w 0x53409940098012 0x4ce2d58329118e 0x4ca0b2c0d702e1 0x1542c5857f0012) (w 0x112099c02b005e 0x441a887350572 0x2b1c23b88dd0d3a 0x17e44c083a30a8a)) (q (w 0x1d7c187831f0892 0x240b7c2210ab6 0x4cc41887c1105e 0xbc2c585ab00aa) (w 0xac24b84cf0afe 0x3ac074824e805f 0x10cc04485fb12be 0xc945ab835708c6)))) (q (q (q (w 0x4142188329148e 0x6c413481d9022a 0xc7c463862f1302 0x16ac0bb8329061e) (w 0x2262c5857f092e 0x1a54074c1a105ad 0x2e9c47c8b3f08e6 0x224408831f1302)) (q (w 0x15fc23785ab02ee 0x162c01540898b16 0x9bc0d4885c81d7 0x6c42d382bf07f6) (w 0x4cc241868a8267 0x22407585ab01ee 0x108a075c02b005e 0x15fc07540f795e6))) (q (q (w 0x1bac39a40eb8056 0x20c4110830f0bf2 0x22407587c11022 0xa1a044c02f0056) (w 0x2772075c22111f2 0x35c07441798342 0x162c2d580eb08e6 0x26041108269027a)) (q (w 0xc7c10f862f0bf2 0x15428e84cf061e 0x35e0158089005e 0x20444188289105d) (w 0x1542bf80d70f82 0xae015802f0112 0x3140a3809f02e1 0x1f1c3e587cf0976))))) (q (q (q (q (w 0xbc41f984e0805f 0x4b44b483950352 0x10c425281590cda 0x26c0b8872704ce) (w 0xc3c2fc862f005e 0xac14b831f0ea2 0xac02d86d30612 0x9545b2862a8113)) (q (w 0x182a062c7bf0f76 0x12b421a8433025e 0x1fa43fa87f908ea 0xc7c3a887f10fda) (w 0xc5c24d881681af 0x1640f3862b0922 0xe0c09e89ad04f6 0xba43628329119a))) (q (q (w 0x3a40e0866c81d3 0x38424a40e9894a 0x3a432f8611016a 0x5c4487826701ae) (w 0xf7c062809b04d2 0x17e43178329119a 0x442062c297061e 0x8841fd81570262)) (q (w 0x45c0bb81d9034a 0x16c04480c50b56 0xac18f8981052e 0x1fe44c58aa88113) (w 0x12b42fb40c58fe2 0x129412088db0caa 0x3a604d817081af 0xc3c2fc862f01ae)))) (q (q (q (w 0x88406282e90d8a 0x11c4104831f1302 0x1d444a3802f0442 0xbe14b831f1302) (w 0x3140d483fb1771 0x5dc0d8822108e2 0xca4463802f0b56 0xbe14b831f1302)) (q (w 0x88423880f70189 0xa5c044802f044e 0xc7c4c08329118e 0x2262c0802f8056) (w 0xf7436980df0771 0x1182062c727121e 0x2f4c1178563031e 0x15641d180c50ff6))) (q (q (w 0x55c0b885450a92 0x9a423a81430296 0x1fb43a982210136 0x17e431787bb0fe2) (w 0x271c18f8981061e 0x642062c5ab064a 0x22c12f833d002e 0xef4263842307f2)) (q (w 0x1f2c22a8255060a 0x231c46687c30f8e 0xc7c3a881970652 0x164419816c802f) (w 0x384170810d03ce 0x22c2ea849504e6 0x75421183c507f2 0x231c46681a90706)))))) (q (q (q (q (q (w 0x1b14187862f0652 0x1c9c179408b85d2 0x26c0b8808b022e 0x16ac0628197002e) (w 0x16c01785930112 0xc3c2fc862f052e 0x5e015831f0ea2 0x62c5ae804315f9)) (q (w 0x209c0ad81711546 0x1f043af882b01aa 0x1d4414b805b1046 0x5c19289c7063e) (w 0xbe2c580178056 0xe3c11e808b04fd 0x4540d181c703b6 0x26c1348171027a))) (q (q (w 0x32c18785f90c5e 0xac01785ab052e 0x5e00b857f002e 0x5c3e080d501d1) (w 0xa5c187862f0bf2 0x12940eb40178056 0xe82017c9470576 0xea42ca84310696)) (q (w 0x2e241ad4043871e 0xea41e285950756 0x271c18f8981071e 0x8441464089864a) (w 0xe141b5870b09b2 0x273c255808906f2 0x105401781710a0a 0x271c18f875100b6)))) (q (q (q (w 0xc843e387c3064a 0xf7c19488c71456 0x22602d83d8805f 0xde41b780af0a71) (w 0x14144e784ab0702 0x604278808902e2 0x1efc19c816b09b2 0x189414b805b005e)) (q (w 0x271c18f8751061e 0x1f1c3dd8013064a 0x1efa017c7cf0642 0xdc40b880b5013e) (w 0x16ac169845f010e 0x1eec3e387cf005e 0x4c1948a47052e 0x22413b82de805f))) (q (q (w 0x9a40b8813d0402 0x18bc14b802f0136 0xb7a017c30f0bf2 0x80404489970396) (w 0x117c2c085aa810f 0x21c0b887bb0f8e 0x21c0b8809b165a 0x18bc2fc802f165a)) (q (w 0x14a017c297061e 0x2e9c56740538402 0x16ac11e83790cae 0x162c4ad857f0f9e) (w 0x2242c580a68113 0x15fc00984970a3a 0x6e40ef402f805e 0x4f4100805305be))))) (q (q (q (w 0xbc04d826902e2 0xa5c187862f0bf2 0x16aa00bc0170056 0x29a2015c19305b6) (w 0xbe11a820d150a 0x16bc0c9819b0b55 0xf401681068113 0x231c04085ab158e)) (q (w 0xb602d819f0652 0xb409981af0b55 0xca446380170112 0x1fe43fa87ed0fe2) (w 0xffc0db835a805b 0xd6201ec12f0546 0xf41e783b10926 0x127c23c869d0c1e))) (w 0x12b40168171028e 0x1fb43fa87f9025e 0x1b1426780170fe2 0xb618f875105d2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362787926),(2,1761313),(3,98967590600839),(4,1058466323317743731),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,132506856144992),(10,626470506329990305735010271346),(11,102262299353120),(12,1058448728111824942),(13,129206173704365),(14,522480784801194034),(16,130868802688602808906743815),(18,12215246902),(20,12214255649),(21,4103816289599840637920671790958744832444063776),(22,5030631863957349490027102546092064),(23,9335137998015080833138),(24,1139542662825025650),(25,14362001441),(26,626470204098589463415857504352),(27,1139532211424223265),(28,15704342625),(29,16711295022),(31,2821343735206816880644333208959441368707710982),(32,9298217485518434066574),(33,38884361229528099275961764449260011552),(34,1414163272303001611),(35,299615645461855750389538013198),(36,15704342561),(37,59489240974877389944358554225391034390),(40,747788327911460538984306098190),(41,1085496165540421804),(42,9335137998015349342323),(43,1135043461646278684),(45,183),(46,65893320168535212176597079),(47,126455582449809),(49,3800385095994014294027),(51,1058448727105191982),(52,132506856153263),(63,9335137998015013798062),(65,34714767716475112885402438281566097306805923577890),(66,481935193277063238),(67,132506587619496),(70,1058448728514551943),(72,1139543212648317146),(73,58492968992901483835211836577024311318),(74,1080990361923018823),(75,4612194978516896579613),(76,8523359635189950996526),(77,94912114339046875116003375),(78,56826809262115181792102282274938617926),(80,20771499876451454433562322909824335904),(81,8670987648018593210506),(84,33618262209769044491534762725244064296658121736239),(86,3948067152569081397327),(88,1053962166015328282),(89,6641602578039987511329),(93,4612203991212367454255),(95,69521278245990073358565398),(97,57181517660198),(98,4868357730335917131753478123274295),(99,119309226369078),(100,139104932937909),(102,8633913987295756763182),(104,76473450475213952392740979),(105,103371644061172647422779414),(106,15704907872),(108,2535600816101920748825683094159393),(109,129208052736173),(114,74961481111581715981869143),(115,138550948790444),(117,7505115550092362003010017387044919),(124,614087780800692631159679533176),(126,61484056442545548688442607980019204146),(128,1067457027952148576),(130,9150566898610857443360),(132,9335137998014543945842),(136,8855473039376483287072),(139,4868357730336064831845895062315120),(141,4206335084793312657414),(142,16980582641),(143,94018043199622),(144,98416089710726),(145,124804368777350),(146,34155954825249060334985233),(147,14905419600110310195234),(148,92918531571846),(149,95117554827398),(150,99515601338502),(151,544997683828957216),(153,871585959134209479490774163488),(155,47834259308566),(156,1135043459901522009),(157,100949475365900790123339790),(160,255045873156951779398740230154),(164,8855274904080005603375),(166,106394770402067448121188384),(167,1116995523670302840),(169,127005338443921),(170,5132031531063615118117758657708147),(174,12483674283),(175,66194370657973198062354454),(177,1819518574713471015),(178,11585640737063219642414),(179,16174743697),(180,106394327545127531947933728),(183,298110285141270200499218094886110374617143),(184,1425454),(185,1117024663346004022),(186,71032878246906568029356166),(188,129207784652970),(189,8458391237142673787398800298926106),(190,74962034874184199735730190),(191,4612231007314721300560),(194,11745239063),(195,13355924648405873598509),(198,139104060121269),(201,1761394),(202,16980074671),(203,1612415116274950179),(207,1058472368484507787),(208,15772434571),(209,11745411217),(210,614090803668837668365634642007),(211,1053944578930204810),(213,9150125551345268908114),(214,343035532861659338089386875817615025258529),(216,106394622792065170369339424),(217,20605488386034727095325729330670723104),(218,767553956373754371656273543182),(221,16980295867),(223,206724829847640),(225,121510666264714),(227,16107307089),(229,103915929821352),(232,623996742093032377855052742828),(233,1360113478899384334),(235,986390583378493498),(236,1666451723256750181),(237,9150021957557917696032),(238,62129386946608),(241,12617949363),(242,106390084357094681826557981),(244,111225787599529898594918445),(245,9298240006262598221958),(246,12349218862),(248,111829881547431942942285874),(250,30225322453890246868385806),(251,9298212975321669173295),(254,12618036865563303231567),(257,15385719593237354233915),(258,114854815880927244760866874),(263,6899902032168378056819),(266,5387097863744825712655),(267,72544035498902456233623639),(268,4192877687674215211631825992392432482469347382),(270,9335106446426121814188),(273,9298239979324428787770),(276,626472622171607639805522198643),(277,8486322008206633984042),(278,102816485367922),(279,13356005718149585920045),(281,104576695600647841765367834),(282,16443531378),(283,2039922),(284,819754100241612915),(285,827014676889565655717609332750),(286,544988887064903712),(287,9298240006267967348906),(289,1053921484755820559),(290,819735406262214710),(291,58827831894054),(292,842271545871089778),(296,1121528814138867887),(298,1080966171660525626),(299,1396146674501730326),(300,134705409581170),(302,1892466),(304,6936868843000473018281953585455155),(305,517963990832963606),(306,1396146674501828646),(308,1396179110363324454),(309,53332488683552),(312,11745468558),(314,15704260654),(316,16175169705),(317,8633913992795529773222),(318,9150548929847785488473),(320,837748702038147105),(321,69521278245990073559867439),(329,747786514375157180950052077623),(330,109411771653779054783848495),(331,1917034),(332,1414163272303001642),(334,1035926882087174246),(335,111830250545370408382062647),(340,98967791960142),(341,120410684416114),(344,563016481593032760),(345,4243016879570935824395),(346,3925274199448751257291472777364877342654390304),(347,1393961288191071246936988016739246015177302042),(355,14161436786),(356,131953609867318),(361,1117010367815032890),(362,517964540790104090),(365,4103816289599820338179000673535831432927764512),(369,11745312903),(370,563003285842886688),(372,413),(373,508960090381549647),(375,12987052816778924843040),(377,1080984318837342320),(378,810744701695393960),(380,98967590625448),(381,810744151738220686),(382,1080943082922696719),(384,2039984),(388,1117019165787865203),(390,563003285104230429),(391,432),(393,37783175023969513712836634),(397,15436898419),(399,420),(401,846853145309220565352855535686),(402,416),(404,428),(406,12765583798204147130397),(407,106394770402072395923513376),(408,131951059804241),(417,12322861933837510909966),(419,12765583798203610259485),(420,14942407690241203429452),(423,102814740168732),(424,1823976541990764550),(428,1824012830304206920),(429,1747451636638908488),(431,98967590600871),(432,1751918947952836614),(434,1117012560395837527),(436,1012735900393213761052850970642),(446,13577366650333038239821),(455,53332220182560),(456,108202661326189092844003375),(457,3800385093794521276433),(459,563012083009781840),(461,6899902034917157068915),(466,7505115550092362133623752429551632),(468,53332488618016),(469,1630361895557636173),(470,12416548999),(474,9335169523759611019379),(475,463919145969901590),(476,70730241085215083955568755),(477,626472622134709627167352127603),(481,32989308665882),(484,842273197621600371),(486,940939013525403961419945697309),(488,3579078221850168524829),(489,4612231017210728374301),(491,12416549003),(500,1540279456911474710),(502,563003285909995552),(507,563013731606028348),(516,9150566962938931265568),(518,119853210361883),(520,14942272559708702466054),(521,463901001410535438),(523,37783396483986388673036367),(524,66527433523256),(526,544988887400505424),(527,747768377314694175176274599974),(528,100952795824878851417890895),(547,9335169526510470668403),(549,1117024657037000736),(550,11437373171306787553299),(551,1117012562408857627),(552,1053962719663906930),(553,32342566095827116572925966),(556,9298244509315154444457),(557,247613398103517339262421909510),(558,13355924648407215857675),(559,34760565381070958293868591),(567,1139547060938580083),(571,194620672491619),(572,194621209395299),(573,79171347398689),(574,14020088505352482938909),(577,3383355),(582,463901001343385614),(586,517946396431826966),(592,1053963273782337650),(593,70729023199253961954942993),(595,11437661432469533425719),(600,626470506329841680349968801907),(601,6936818044912748806259),(603,70729060313450380912541810),(604,8633913948806540812302),(605,108203325485551235583762470),(606,810742501329780883),(609,255041945181199821217651351566),(611,100949475365906288218857486),(617,481917599077490714),(618,102816485294194),(625,14429937839),(627,481918149437284378),(633,71031291772857637833588850),(635,950359589014364275),(640,9298244509315087335593),(641,4612167953620597448730),(642,7261682063565781206096727329161263),(648,1058448728716075162),(661,1116992773280178230),(693,8633913997743332073614),(697,12013748371),(711,11745280145),(715,15200662114420969373776),(723,1135026959375114318),(725,1753174),(746,11437499272096421175318),(764,3547451),(767,8634112154473641828406),(771,4665404862538723675837768451358734),(776,11745312907),(786,3547439),(789,12322906976431257542670),(791,3547447),(793,124806650757288),(794,886401642377635721902182555727),(799,8670987639222433071242),(802,80273610948709),(804,13208413754460270772294),(807,3318099),(810,1035908187906162790),(814,1974441),(815,1228939),(820,2040035),(822,1080944184179867760),(827,120410617757883),(828,102816485294234),(831,3416411),(833,3514715),(835,819754099772031030),(842,1433769),(844,1116972981198831736),(845,1053922586415644778),(850,7969948304130679644329),(854,549957784193497929607120731413282958934050),(864,810742502202146832),(865,94905289007684416478355482),(868,1116991675178483832),(869,108202698242195238399959087),(872,13577366650333239574576),(873,15705268371),(877,1441961),(880,129204361674891),(884,842269349062525062),(887,16913219677),(889,1080959577744998449),(896,124523824041336581714018383),(898,1035947767908229147),(915,14698274955),(936,3449191),(942,9150670557278186627245),(958,1135006073687965820),(973,13355924648408021327914),(990,1384583),(1049,12322888959833724805134),(1051,1053941280395296874),(1075,12765628834750780792858),(1078,3383655),(1079,1117019159009239136),(1097,16711549097),(1103,1080983764853334109),(1105,1080992561818869838),(1106,11142315338119512449038),(1115,1761422),(1123,3514721),(1126,3514703),(1131,981864992377716826),(1133,1134987379708313724),(1134,80273610948704),(1135,837749804301860922),(1137,138550948855988),(1140,16980345005),(1141,203417369329699),(1142,1080962878159519856),(1143,16710811702),(1148,111829881506892948957519927),(1150,3449175),(1159,16979976365),(1161,1117010367546597430),(1166,810740300225708078),(1176,1532051),(1180,120409073827982),(1182,102814740168794),(1184,102816082477195),(1197,16980517037),(1198,12618090910408166268950),(1200,8486484121853924925523),(1202,13208413754460270542886),(1204,80273610948686),(1207,9150670557827942449320),(1216,3449203),(1220,1053962723422060682),(1222,8486484158686758821927),(1227,1482928),(1230,131953543463056),(1231,129207784136843),(1236,7651115062),(1241,98967925956720),(1245,10335953035),(1246,11476877451),(1251,3416427),(1261,119859250438202),(1262,1058470171877130378),(1263,1384593),(1271,11585073225236054728730),(1272,14429593735),(1278,120409074057386),(1279,1540277),(1289,1117019713395433526),(1291,792729753094414482),(1293,15502876726),(1301,12987052816778052313120),(1315,3514711),(1316,16174768301),(1317,1441849),(1325,16174940329),(1326,62871669684270892730925194),(1332,1139544862318485692),(1333,1540145),(1342,100949106403997718168330257),(1344,788210208669253766),(1346,139103456174248),(1348,16174776465),(1354,132505110978665),(1359,1187975),(1361,1035927976296177703),(1367,1085496717980573866),(1370,1139544862251368629),(1374,99517547561103),(1376,1433735),(1379,1794195),(1380,9298240006267967250602),(1383,837768498281513018),(1389,85221144526906),(1401,138553095626845),(1403,37783396502000237560561704),(1407,15200662114420902264912),(1408,74962293182682366792278184),(1410,120407731691654),(1413,1080963972637270070),(1415,1135033558256771143),(1418,104581381609640741120475162),(1420,16174719121),(1425,98967590600782),(1426,1035927975088218151),(1430,16712081577),(1431,139100771729578),(1437,981864992377716829),(1439,98967590600800),(1440,5387097863744826122273),(1441,16711540905),(1444,1035926881885814886),(1446,9150620988537844391975),(1447,13651108582381641228307),(1452,8634112112688173015079),(1453,747786514375139103323181146126),(1455,12617900177),(1457,12617883793),(1467,1080943080641011759),(1470,11745312913),(1488,981883686357368922),(1491,2072757),(1497,16711491729),(1499,16979959953),(1500,1135043453593067613),(1501,221199),(1502,138544975421518),(1503,1135039055009685597),(1511,14698029195),(1515,8855473083357954695207),(1531,12765664863547799822362),(1537,106390084321065885076414496),(1538,102816753524860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2571229 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8f40498185038d 0xf619488c7148e 0xf4040c1930b55 0xf04031845a807b) (w 0x9541bd80b70172 0x65c08881bf03fa 0xfec11e81b10126 0x1d4417486df148e)) (q (w 0xca44638a2b063e 0x5c01e81710102 0xf44015403d805a 0xba436288cd099e) (w 0xca446383830f9e 0x112c426885b0e86 0xae00b802d007a 0x2e9c016c6951239))) (q (q (w 0x64c2d586cb02e2 0xf63f588270b5e 0xd240478369076d 0x1a7434f81eb038e) (w 0x11e40cf8ac10346 0x25943248171027a 0x64c2d583050d96 0x21bc01e883106fa)) (q (w 0x20ac41387eb105e 0x1d4401588230ebe 0xba418f88cd0d8a 0x5c267805b0652) (w 0xf65d382a88057 0x2e9c14e408981b6 0x2f3c54f866c8117 0xb60e4802c811f)))) (q (q (q (w 0x24e5db89df167d 0x16c5d3802d042e 0x2a7c4ce88e2805b 0x27e1478ac712d2) (w 0x46c05c804b026d 0xc141c88063089a 0xc3c31784cf028e 0xaa025c31f0ea2)) (q (w 0x5c12e8017046e 0x54017807e8057 0x9e454240158212 0x54048823514d2) (w 0x2ef417740158a0e 0x1974043402f8ff2 0xc8a048c25d00ff 0x193c13581fd0782))) (q (q (w 0x11e40d0869d01ca 0x2440b8839108e6 0x105411b84cf060a 0xc7c3a88329148e) (w 0x21340f2873a8123 0x5340178091109e 0x8dc12e8329118e 0xac00a81930b56)) (q (w 0x4446e402f802e 0x1134239811b0342 0x5c40a380630722 0x1d4432e8ac7010e) (w 0x1fac187831f0c5e 0x133c01787c1104e 0xac0c985ab04ba 0x169c1774011802e))))) (q (q (q (q (w 0x11cc0bc402f8ff2 0x2460b8815d0722 0x213440b83fb05c9 0x19740438091109e) (w 0x1d4419488c7005e 0x1fc048402f863e 0x1d4401788270fd6 0x16ac00a8011063e)) (q (w 0xac12e82370326 0x277c0e34011802e 0xc40ed8b230057 0x231c0d8843111d2) (w 0xe0c047402f8652 0xa2c352407f838e 0xe3c1f9827d0db6 0x6c421888e900fe))) (q (q (w 0x12840178329118e 0x64c2d581b10862 0x1b4c0188329118e 0xbe00b8011046e) (w 0x2c8c397802b07a1 0xae47487bb0fd2 0xac44f83830209 0x64c2d581b10862)) (q (w 0xbc0188329118e 0xae00b8011046e 0x1bcc38980610971 0x3543f5809302e2) (w 0x4400b80310056 0x2ef423e872e8057 0x1eec3fd88a30ff6 0x23e11e8bb8805f)))) (q (q (q (w 0x6c40478383177d 0x1bb401781930b56 0xac19482e9118e 0x5c11b80170022) (w 0x23e10187ba805f 0x24642e83cd0e7d 0x4342fc80e10d85 0x2374035830f0e6a)) (q (w 0x7dc3e086d3179e 0x20c40b884a30e26 0xac01780d50fd6 0x91a015c011052e) (w 0x2d240b8802f828e 0x19745d38087159e 0x97414b809392b6 0x1eec5928246814f))) (q (q (w 0x4ac16740af80b6 0x8445e782e1049a 0x16ac0a6832f1512 0x64c46380cb846e) (w 0x4c05386d30652 0x35600b80110056 0xfec1b283cd0e85 0x1a0c2fc86ed0272)) (q (w 0xc3c174840904d6 0x64c57985ab0652 0x29e00980a7052e 0x35e1678a890d81) (w 0xac06a8237014d 0x92008c0170022 0x16043da401780b6 0x1ea42c587ad0366)))))) (q (q (q (q (q (w 0x16bc02d87b1099e 0xb6c2bf87ac8057 0x1b1401585ab1226 0xca417488cd118e) (w 0x1ec426787a10592 0x16c00887a71616 0xf44394402b882a 0x2c2c3ce802b0f4a)) (q (w 0xae02d80110f4e 0x1e843d380970e51 0x25e3db805b0f62 0xae008805b0056) (w 0x2a14343818d05b9 0x5400b82290962 0x16c08e895b0a0e 0x16c1868728802f))) (q (q (w 0x1c2458c8686814f 0x29c1bc838514b6 0x16c012815d155e 0x28ac10c826a804b) (w 0xc6c3da84971436 0x1a2c36f80250cd2 0x16c3d3879d0906 0x9602d87a10a3a)) (q (w 0x244c18282e50141 0x8dc0c989a90f5a 0x5c3db802504ba 0x1e843d387a90056) (w 0x49a00bc05b0022 0xd6410d8161030e 0x4bc25d80fd03ba 0x1ed40b9852b095a)))) (q (q (q (w 0x1ec4063874b0f52 0xf1418f89810ea2 0xc944e383ab0592 0x963d38b0b0752) (w 0x1c244778a7d02e1 0x1a1c4498bb303f2 0x1eb42ff80250192 0xca446682970f42)) (q (w 0x2c2c1d4843111d2 0x5ca012c05b0f4e 0x942bf805b0b16 0xd82012c05b0f3a) (w 0xd6c07e801f044a 0x244c295849f093a 0xe3c02183c50756 0x31c3a587a90752))) (q (q (w 0x28ac18f89810ea2 0x1e9c3da8329118e 0x271c2ff845d0f5a 0x297200fc7a1064a) (w 0x1c241088bcf048a 0x256c02d8379070a 0xe3c509801e8057 0x1e9c36984470056)) (q (w 0x16c08e82970f42 0xce41a38728803f 0x1a0c00f802b8f4a 0x1e9c3ce80250652) (w 0x4400b82970f42 0x4404b801f80b6 0xf4c394402580b6 0x134a021c05b0f6a))))) (q (q (q (q (w 0x2ec0a08225169e 0x5c4117845d048e 0x15fc04387ad0bfe 0x260402d87a9165a) (w 0x10c19289c7063e 0x1e7400f87b7004a 0x5c14b87a10f4e 0x20200fc05b0022)) (q (w 0x2c2c11b87b5047a 0x272012c05b0f4e 0xc14177843f0886 0x64c2d589130e52) (w 0x291c3d687a9082a 0x97419488c71456 0x1e84012811d0f6a 0x1a0c015805b0f4e))) (q (q (w 0x1e843d3879d0652 0x32a015c05b052e 0x943d381930da6 0xca4463801f0056) (w 0x9602d8011002e 0x943d283cd0e51 0xba434185f90dda 0xa5c3ce8329061e)) (q (w 0x5c00f802b0f6e 0x74a008c05b0022 0x1cec03081ef028e 0x5e397873f0e06) (w 0x1c8438183cd0e21 0x96487808a803f 0x18bc04d8b5904d1 0x1412015c30f0bf2)))) (q (q (q (w 0x1f2c3e387cf095a 0xc7c3a8805b0056 0x2e841c380ac8057 0xf441b88ed0d82) (w 0x10e4878695004a 0x1894123824300a1 0x5ec16a4051861e 0x25e07082d48103)) (q (w 0x1eec04ec4ad0d95 0x2863e587c70f9e 0x1c9c5638ac103d5 0x46c0c4822a814f) (w 0x1b2c061830b16ee 0xc7c3a884ad12ca 0xc3c3178147089a 0x1ec05c8020815b))) (q (q (w 0xe4441984130236 0x25417e871b00c6 0x18bc0a3844d0fea 0x1fe4092871e8043) (w 0x23341878021015a 0x8618f87510652 0x21344b0829f109d 0x18d434c407b8f8e)) (q (w 0xbcc4b4869b0caa 0xac0b887271582 0x256563831f0ea2 0x1a642568387072d) (w 0x3c46d89690d36 0x3e3938ac105e6 0x5c4050814700a1 0x2b1c18f8751001e))))))) (q (q (q (q (q (q (w 0x1460ff8170801f 0x2c3c41083870109 0x206a042c7210ff6 0xe4a048c7cb0122) (w 0x2b63dd870b0292 0x1fca05dc14704d2 0x292c2ea40c3818a 0x216042885c818b)) (q (w 0x114a063c0930f91 0x1efc3e488671776 0x32e0ce81708193 0x5c206ac15102e1) (w 0x724039407180e2 0x37e100817080e7 0x5c2074c1f902e1 0x1b40b8406f80de))) (q (q (w 0x3de0f9817080db 0x5c207ec1c90425 0x72431f41058dc2 0x4265408170820f) (w 0x5c2088c39b02e1 0x15ac0b841279582 0x4c60f08170825f 0x5c209bca1702e1)) (q (w 0xbd40b840a38146 0x50655e81708273 0x5c20a1c61102e1 0x1d740b84149921e) (w 0x5364a081708297 0x12da0a8cb5f02e1 0x2df40b841578392 0x56e17d817082b3)))) (q (q (q (w 0x5c20b0c51102e1 0x9c40b8416b8d2a 0x5ce0e4841e82db 0x5c20bbc58f02e1) (w 0x17c0b8417985c6 0x5ee279817080bf 0x5c2020c04102e1 0x724068408d811a)) (q (w 0x6160e4821681a3 0x8720a7c14f02e1 0x1ba40b841878392 0x54e0a981708313) (w 0x5c20c6c19f02e1 0xf240b8418f89c6 0x6560ca81708323 0x5c2034c06902e1))) (q (q (w 0x5d40b8419984f6 0x3e607c817082eb 0x5c206dc0db02e1 0x7240ae403d807a) (w 0x66e0e4829282bb 0x5c204fc1c9013d 0x68c0b840898112 0x67e1798170833b)) (q (w 0x5c20aac15502e1 0x21c0b841a184a2 0x22e0458170810f 0x5c20d1c72702e1) (w 0x10c0b84025804a 0x29e05381708087 0x5c20d4cb4302e1 0x14019405380a6))))) (q (q (q (q (w 0x1f403c81d28067 0x1b6c16680b282e3 0x1ea0d7cba705be 0x1f2a03dc269028e) (w 0x1d3c3e087cf035a 0xb2c09c41ad8f86 0x5440288b0501aa 0x42206ac159033a)) (q (w 0x43c07781098182 0x71c4198059021a 0x4e6012803301aa 0x17e0ac805f01f5) (w 0x43408780a50211 0x296019883300b2 0x4e402f81c7004a 0x2240088329119a))) (q (q (w 0x22602d818d01b6 0x2c8c34c809d0cd9 0x2b1c5d38a9f13be 0x2bfa04ecbb7179e) (w 0x19b413e886d00fe 0xb404e8b230d32 0x2b1c5d38a9f13be 0x145db8bcf0b5e)) (q (w 0x8203fc0110066 0xc3c056862f04d2 0x1cba010c14700b6 0x11c34c409d8226) (w 0x130a023c2150cda 0x43c0d7805903ce 0x11ec18280470182 0x11e56381470066)))) (q (q (q (w 0x79c261809d0c0d 0x3cc08681af00b2 0x614019805b008e 0xcc02d807f038e) (w 0x1952023c0890022 0x1fe5e78ac7153e 0x27638b81130e75 0x11c056c82700fe)) (q (w 0xba438040478022 0x1b244768b23095a 0x2e9c01689df04fa 0x16bc0088033000a) (w 0x440198021176e 0xbac21c873a805b 0x212440b87f107f6 0x11c0168827109a))) (q (q (w 0x133c00880330112 0x1a640728416805b 0x236c46e89690cda 0x2f3c0198ac7153e) (w 0x2260168011008f 0xcc0448021014d 0x8601684cf0022 0xfec17584450e75)) (q (w 0x2134424884f0fe2 0x440198021104e 0x63402f4021805a 0x3643fd405f80b6) (w 0x1fb43fa87f90ea6 0x1940da81f48113 0xe44243811b0172 0x113418f875100c6)))))) (q (q (q (q (q (w 0x18e187862f028e 0x18a032c0890fd5 0x2604187862f00f6 0x71c052407b863e) (w 0x19403d818d00be 0x2334267805b035a 0xcc01680210652 0xe0c0bf40658022)) (q (w 0x205c42787f10113 0x194413884d1092 0x44019802d0042 0x16c18480148043) (w 0x560108011000a 0x1d0a016c6ef0839 0x52c07340658226 0x4ac06b40a581be))) (q (q (w 0x42c03580ef0252 0x265c5e78075021e 0x18bc18740758422 0x9cc03a80b504ae) (w 0x1c2a05cc21105c2 0x233403180d794fa 0x39e019847b0652 0xcc3e080630fd5)) (q (w 0x2e407380f38022 0x16c18480a5028e 0x842678011000a 0x9f415b40b9802a) (w 0x191446d8ba11646 0x40407084bd0d32 0x25bc085865f0a16 0x197454f8119016a)))) (q (q (q (w 0xc3c317826504ae 0xb844cb814704e6 0x141088a8900be 0x2e401080110066) (w 0x5c40bf40e7802a 0x1c343f487fb01f7 0x35a080c0330ff2 0x18940a3810100f6)) (q (w 0xcc19488cd061e 0x1f0403d87ea8203 0x2e407380a50202 0x8426780110066) (w 0x44056807b802a 0x10641bc8a94814b 0x844170827302fe 0xe140bf40ad87f6))) (q (q (w 0x29440b80ad0e2e 0x209c426884f0fe2 0xcc010801500f6 0x2edc06a40158022) (w 0x1f2c21087ba8043 0x8dc18d8269020e 0xca4466830f0c5e 0x12a03dc11d028e)) (q (w 0x1ec3e087eb04d2 0x54187862f028e 0x1fc025c0110066 0x56a010cbcf0042) (w 0xf44198059174e 0x36c01281a90066 0x2ea03dc11d038e 0x5a052c30f0c5e))))) (q (q (q (q (w 0x8dc05287170226 0x16c010807b030a 0xca4466830f0c4a 0x540088033023a) (w 0x6340aa82368043 0x2a03dc00500b6 0x20411b400b974e 0x12c3e388170e0a)) (q (w 0xc945db8bb30016 0x54010807b0066 0xcb400b404b8022 0xa0c05289610f8e) (w 0x1ec0258185046e 0xc94312867f0042 0xcc02d811d061e 0x29a00bc0150022))) (q (q (w 0x8600a80170342 0x43408780c103ad 0x1f2c3dd84c700b2 0x18c04f404b8f82) (w 0xc3c317804b04d2 0x2f3c0198329119a 0x2b3a031c1470022 0x19a44cb8269155e)) (q (w 0x51c0318211046e 0xc3c317815d099e 0x8400b807f1766 0x35c3dd4063802a) (w 0x51c11b82690f82 0xca4466830f0c5e 0x5400880330042 0x274413402180c6)))) (q (q (q (w 0x8600880630042 0xabc14c818113b9 0xc3c2fc828f05ba 0x772031c2230442) (w 0xcc09d80770932 0x1fac13488f9104e 0x1f0441587131022 0x18bc4c088cd00c6)) (q (w 0xc6c187831f0652 0x68402f8237038e 0x44019805b031a 0x17e0108017002a) (w 0x213c34e84110625 0x23e40a3814508ee 0x25c085406384d2 0x2fc3e880b5086e))) (q (q (w 0xa0c1cf88eb00c6 0xc7c4c0830f0c5e 0x3ca031c4cf046e 0x1f044138aa304d2) (w 0xc3c31784cf00b6 0x8402f806300be 0x440198015002e 0x5e04a8032802b)) (q (w 0x4c2010c04b0f8d 0x22a025c05100da 0x1b2413e8597095a 0x12c0e3816b033e) (w 0x69c17480170062 0x54002814900a6 0x21a00bc0110346 0x1fa02fc0df08b2)))))))) (q (q (q (q (q (q (q (w 0xca023c05f008e 0x49c32a400f801e 0x17c3698047001e 0x440d18015002e) (w 0x5e0938b40801f 0x3c01d80478da6 0x5400882750346 0x4bc17c804a801f)) (q (w 0x54403681ed0596 0x18d406140638292 0xc7c3a8805b022e 0x1dc018804280ef) (w 0x140d28063004a 0x3c13a82970066 0x54008814900a6 0x2d424a80be804b))) (q (q (w 0x164086810f01c2 0xf408b83830476 0x5240298025046e 0xca44668275000a) (w 0x16c0088033001e 0x72c0254025802a 0x5440f68997025e 0x206a021c05100da)) (q (w 0x5fc3ad881701b2 0x6fc0218085038e 0x9d414b81a507f6 0xcc00782e90dbe) (w 0x4400a802500be 0x79c36880908087 0xec04281c70602 0x1b1414b805f0086)))) (q (q (q (w 0xc3c2fc82e90dda 0x5400783250cfe 0x3e01280110066 0x3c14b802f00fd) (w 0x31c0504025802a 0xcc18f8751004a 0x9600a800f0022 0x213c1c181e90105)) (q (w 0xbc5a68aa317ae 0x16c010802b048e 0x271c17486ed0d8a 0x65c19488cd064a) (w 0x9418f8751015e 0xcc00a8297001e 0x26c3e340218022 0xc3c2fc862f08be))) (q (q (w 0x7442808b008077 0x841088a8905c2 0x6b2010c015004a 0xa5c0078011005e) (w 0xbc3854025802a 0x10e19488cd14fa 0x18940cd80af013a 0x440198021061e)) (q (w 0x8600a8297001e 0x2d22015c0930055 0x284018802f13be 0x3c015831f0ea2) (w 0x5414b80110066 0x5414b8093176e 0xce403083428057 0x66c02188170e2e))))) (q (q (q (q (w 0xc3c31280af0056 0xcc0108329119a 0x5414b800f0022 0x213c04488168057) (w 0x944248827109a 0xac01080110066 0x1f4421b80c8804b 0xc9433f802f0f7e)) (q (w 0x1e6c27c8af68063 0x62c14a83f7027e 0x21344278817048e 0x2a2415780310f8e) (w 0x271c05780250026 0xa5c0078021064a 0xac0088033002a 0x1f4407d870a8027))) (q (q (w 0x51c01787cf0f7e 0x96019830f0c4a 0x5fc03e807916b5 0x213442788170e2e) (w 0x4c0cd80250f8e 0x8418786250056 0x3c008803300b6 0x1eea009c015052e)) (q (w 0x18bc11b809b0076 0x3c009830f0bf2 0x440198015052e 0x265c0b6835e801f) (w 0x54c028806d033a 0x5614087c08027 0x2772010cac7002d 0x34012c11f0246)))) (q (q (q (w 0x5240b58127174e 0x860098021001b 0x15a015c165014d 0xac1d2811302ca) (w 0x26042fc82210042 0x9a409e8105063e 0x974019830f0c5e 0x440078013002a)) (q (w 0x1cd411988308043 0x2b1c0068811081a 0x414010812711ba 0x18bc33f8269027a) (w 0x54019830f064a 0x3c12e80110026 0x2e82006c00f0afe 0x5245d3803d0c56))) (q (q (w 0x3341988059008e 0x4f40cc80e90016 0x9740a4826900a6 0xca4466830f0c5e) (w 0x68c023400b8026 0xb403240218026 0xba43768331003e 0xc9433f830f0bf2)) (q (w 0x5400580210066 0x3414b82750026 0x5f2015c00f0022 0x7c02c8385005a) (w 0xac029816d011e 0xc3c2fc82e90dda 0x8401983250cfe 0x9d400980150016)))))) (q (q (q (q (q (w 0x44007800d052e 0xf0a005c00f0afe 0x237a006c10301fe 0x1f2c56380a90182) (w 0x1b1400487bb04aa 0x4e19488cd05d2 0x10ac591843105d5 0xb841ca820b1366)) (q (w 0x1754072827307d2 0x42c08680b5004e 0xabc16583c301c2 0xc7c47e830f0c5e) (w 0x109408340158442 0x384077803f0246 0x2d4087810b00d6 0x5416e82730baa))) (q (q (w 0x11bc00484cf092e 0x4c1348145022a 0x18bc002815d006a 0x3c12e8055061e) (w 0x5600580110066 0x2b1c07e87bd1681 0x15401a8015035e 0x974004800b08de)) (q (w 0x560088005001e 0xac413981670501 0x1f043e787d10026 0x974005815d05a6) (w 0x540088005001e 0x42c0b184a68027 0x38c0c183510a8a 0xa64022847301c2)))) (q (q (q (w 0x18bc157823f0786 0xc7c4c0830f0bf2 0x7e0a281150442 0x2b2410582850c65) (w 0x1c7a010c2df16c6 0xb740108331083a 0x15c089800d003e 0xc3c31782690442)) (q (w 0x2d4062400d8066 0xeb200fc0750422 0xabc16f82dd040e 0x30408580e113de) (w 0x3400f8ac71682 0x2418785f90c5e 0x20c2006c15d000a 0x4c006882f02de))) (q (q (w 0x133c00584970066 0x14007825d0012 0x237a004c0150022 0x277c140400d953e) (w 0x443e08ba7159e 0x10341fd83e88027 0x2d435683510746 0xa64022810b0306)) (q (w 0xfc15780e1089e 0x277c145803705ba 0x51409f8ba700ba 0x4c1108269022a) (w 0x133c005849708de 0x23f418785f90c5e 0x1418f898103b2 0xcc004800f04ba))))) (q (q (q (q (w 0x96c00e40138022 0x1efc2ad82b112ba 0x23f416987cf0fa2 0x3841594015863e) (w 0x2d405b810b06a2 0x20841e98732803b 0x1254208881f1022 0x51423b869d003a)) (q (w 0x5413480eb022a 0xc7c31789810026 0x125c0198005061e 0x2426780110016) (w 0x3a004c00f04ba 0x32004c0090afe 0x365638281179e 0x42c07089db05a9))) (q (q (w 0xcc3df8263016a 0x26c16987c1001a 0x14187862f0bf2 0x440058009052e) (w 0x3600687c08027 0x3e007801304b9 0xa5c11b809b0019 0x3c18785f90c5e)) (q (w 0x36008800b0012 0xabc4528bbb09cd 0xa3c18082dd03ce 0x812009c30f0c4a) (w 0x1f043df8281051e 0x3c17486ed052e 0x4c00680110012 0x2c0048297001e)))) (q (q (q (w 0x2401480108013 0x291c069400980b6 0xa44004400b8652 0x44427b8988801b) (w 0x3e0048679055a 0x22008c22d0011 0x32c00440138582 0x761248008802b)) (q (w 0x2200fc0f50011 0x3b4004402181e2 0xbe15380088057 0x22018c2ad0011) (w 0xb0c0044035858a 0xee1508008806f 0x2201ec9310011 0x2924004403f927a))) (q (q (w 0x11649c80088087 0x2b6a023c1110011 0x28c004400d801a 0x14659780088097) (w 0x22029c14d0011 0x55c0044055869e 0x166259800880af 0x2202ec1610011)) (q (w 0x64004405f980a 0x18e33b80088033 0x22032c20f0011 0x5ec004407589aa) (w 0x106020800880ef 0x2203cc08d0011 0x344004407b8376 0x1fe0a7800880fb))))))) (q (q (q (q (q (q (w 0x22040c9fd0011 0x6240044083830e 0x21e0c78008810b 0x22044c1910011) (w 0x654004408b8132 0x1a60348008811b 0x22047c1750011 0x3e4004406780ce)) (q (w 0x1edc0f287288013 0x267c02540918f6a 0x24c023804a8127 0x15cc03240478636) (w 0x7c00a804b80ba 0x17436983b880bb 0x176043801f0112 0x404680690265))) (q (q (w 0x11c044c2e90d16 0xe7c1304095810e 0x25e3f5830503e2 0x1e9c41388111052) (w 0xc7c47e8981012a 0x21c02e80470002 0xf40298b40812b 0x2c05a8177024e)) (q (w 0x6aa005c0870002 0xd941fd8465073e 0x25402480010016 0x2e02e8087008e) (w 0x2c41380971021 0xa418f88fd1302 0x17402380950092 0x19a005c0870002)))) (q (q (q (w 0x11e0c6807700e2 0x7c1fd81790011 0x1c408f80808013 0x10ac0228053058e) (w 0x9ac0af8431016a 0x400f84510012 0x2c00f8047010e 0x2c00f804704ea)) (q (w 0x4a409580b28013 0x1b4c038814111ba 0x240d18159021a 0x26005801f008e) (w 0x143c00d81c30b9d 0xbc00882590c66 0x1c400c8041150a 0xac09b80930246))) (q (q (w 0x2c00a818d008e 0x21c04440118012 0x4413a80090022 0x1a40e3802c8023) (w 0x11c0ac810d00fe 0x2400580870002 0x1e4047400b811a 0xfc28189688033)) (q (w 0xac01080e100aa 0x1a0c58a81270037 0x12437780e10652 0x5c036810f0032) (w 0x2400580210056 0x2372004c011011a 0xf4093800d0286 0x11a004c05b0012))))) (q (q (q (q (w 0x2e00f80150096 0x7c00786d30109 0x7c086400f8016 0xaac04280808023) (w 0x440378989003a 0x5e4005801f001e 0x214032400b803e 0x2411b810b017a)) (q (w 0x2cec5fb400f82f2 0xac01080e1007e 0x3c1948683024e 0x8dc04380010016) (w 0x1e9a004c05b0012 0x974004400b8122 0x3dc01b82de801f 0x21c004800f0116))) (q (q (w 0x263415a8aa28013 0xed40de83ba801f 0x20c1258ab48023 0x78c11c4015826a) (w 0x5e01a807d0156 0x19200cc01305b9 0x9c039402d823e 0x2372013c10d0216)) (q (w 0x236c4b4866d1806 0x5cc3f5402f91ae 0x5a41d4800f1056 0x189419488c70dde) (w 0x192007c1c7061e 0xf402d802d137a 0x9c035810c805b 0xe004802d0006)))) (q (q (q (w 0x1df400d89dd0071 0x4b4095812300a2 0x34090811f0252 0xc00f802b0042) (w 0xec535822a801b 0xc6c01089dd0302 0xc2c5801f0012 0x9e00689f100b6)) (q (w 0x542c0801100b1 0x16c00b803500b6 0x8c1d680dc8023 0xfb41f988b70086) (w 0x1bbc0078b150162 0x1a0c4f880270022 0x242c580cf0652 0xc00f80e100b6))) (q (q (w 0xea44084011801a 0x6200ac1c705aa 0x19740218007075a 0x43778a9f002a) (w 0x7c006801100f6 0x1e02d800301c2 0x3607082d5007d 0xb5439981130e21)) (q (w 0xb5440840118066 0xcc0068a9f0022 0x1ec00f86ef01c2 0xe0038003000a) (w 0x236a002c11f0061 0xac010869b0036 0x36001825c800f 0x2a7c00389bb00ad)))))) (q (q (q (q (w 0x92003c0030012 0x64a008c021003e 0x7400240158006 0x2a7c00180111376) (w 0x4943fc4005807a 0x1ea00bc84d10b6 0x4c4ff4019802a 0x6402d800e8027)) (q (w 0x74040400f8012 0x30401e8003023e 0x18a00ec01f0216 0x1340278081058e) (w 0xc00f810d003a 0x7e0018236803b 0x231c01780211375 0x7401e8a9f0652))) (q (q (w 0x3400740218032 0x92007c01d0042 0x2a7c00380111376 0x5c38f4007807a) (w 0x340c2801f083a 0x743778007038e 0x2400780330052 0x15a003c01900b6)) (q (w 0xf5c02f82970036 0x2454f8167000a 0x1600380430006 0x184246818100e9) (w 0x1c4c41387eb167e 0xca4463800b065e 0x16c00080090032 0x5400f800304ba)))) (q (w 0x1c32e8043000a 0x4c0598b3e8003 0x197402180050002 0xe) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h55 h59 h61 h76 h78 h79 h95 h96 h97 h103 h112 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u76 Z809 76) 79) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2571229 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4116,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u96 Z1217 96),Z2240,Z3417⟩,⟨Z378,(R u96 Z1427 96),(R Z2538 u97 97),Z3737⟩,⟨Z680,Z1751,Z2776,Z3886⟩,⟨Z1023,Z2017,(R u127 (R u123 Z3050 123) 127),Z4018⟩⟩,⟨⟨⟨Z113,Z4132,Z113,Z113⟩,Z1248,Z2307,Z3540⟩,⟨(R u65 Z437 65),Z1481,(R (R Z2619 u55 55) u59 59),Z3784⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1814 34),Z2872,Z3917⟩,⟨Z1069,Z2077,(R Z3094 u59 59),(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4149,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1293 18),Z2343,Z3602⟩,⟨(R u79 (R u76 Z543 76) 79),(R u96 Z1527 96),Z2673,Z3817⟩,⟨Z924,Z1877,Z2932,(R Z3958 u78 78)⟩,⟨(R u82 Z1115 82),(R u34 Z2122 34),Z3220,(R Z4056 u112 112)⟩⟩,⟨⟨⟨Z310,Z4166,Z310,Z310⟩,Z1355,Z2436,Z3682⟩,⟨Z618,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2732,Z3859⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),Z2971,(R Z4000 u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2174,(R u63 Z3270 63),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4120,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1224,Z2257,Z3488⟩,⟨(R Z403 u80 80),(R u76 Z1436 76),(R u34 (R u18 Z2557 18) 34),Z3756⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1765,Z2782,Z3901⟩,⟨Z1037,Z2025,(R u127 (R u123 Z3057 123) 127),Z4024⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4136 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1264,(R (R Z2323 u111 111) u125 125),Z3572⟩,⟨(R u65 Z447 65),(R (R Z1496 u95 95) u125 125),(R Z2643 u119 119),Z3791⟩,⟨(R u82 Z901 82),(R u98 Z1836 98),(R Z2884 u55 55),(R Z3944 u78 78)⟩,⟨Z1075,Z2088,(R u123 Z3106 123),Z4042⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4154,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1319 82),Z2361,Z3632⟩,⟨(R u79 Z550 79),Z1535,Z2691,Z3828⟩,⟨Z936,(R (R Z1901 u97 97) u103 103),(R (R Z2938 u59 59) u61 61),Z3982⟩,⟨Z1129,(R u34 Z2134 34),(R (R Z3225 u125 125) u128 128),Z4060⟩⟩,⟨⟨Z329,(R Z1366 u59 59),Z2453,Z3697⟩,⟨Z637,(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z3866⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),Z2989,Z4005⟩,⟨Z1186,(R Z2193 u59 59),Z3323,(R Z4104 u103 103)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4124 u112 112),Z88,Z88⟩,(R u96 Z1228 96),(R u76 Z2269 76),Z3496⟩,⟨(R u1 Z415 1),Z1447,(R u98 (R u82 Z2583 82) 98),Z3761⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1781,Z2793,Z3908⟩,⟨Z1044,Z2056,(R u123 Z3068 123),Z4028⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4140 u112 112),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1274,Z2329,Z3585⟩,⟨(R (R Z483 u2 2) u12 12),Z1506,Z2654,Z3801⟩,⟨(R u82 Z907 82),(R u98 Z1841 98),(R (R Z2906 u119 119) u128 128),(R Z3950 u78 78)⟩,⟨(R u18 Z1087 18),Z2102,Z3190,Z4046⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4158,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1329 82),(R (R Z2379 u78 78) u112 112),Z3639⟩,⟨(R u79 Z557 79),(R u63 Z1566 63),Z2706,Z3833⟩,⟨Z949,(R u34 Z1906 34),Z2947,Z3986⟩,⟨(R Z1153 u55 55),(R u98 Z2152 98),(R u63 Z3235 63),Z4064⟩⟩,⟨⟨(R u79 Z343 79),(R Z1388 u95 95),Z2460,Z3716⟩,⟨(R u79 Z658 79),(R u98 Z1735 98),Z2753,Z3875⟩,⟨(R u82 Z998 82),(R Z1979 u55 55),Z2998,Z4009⟩,⟨(R Z1208 u32 32),(R Z2218 u111 111),Z3331,(R Z4108 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4128,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1239,(R Z2297 u61 61),Z3522⟩,⟨(R u1 Z423 1),(R Z1469 u61 61),Z2598,Z3765⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),Z2804,Z3913⟩,⟨Z1058,Z2067,Z3087,Z4032⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4145,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1285,Z2333,Z3594⟩,⟨Z532,Z1510,Z2665,Z3809⟩,⟨(R u82 Z914 82),Z1866,(R Z2911 u128 128),(R Z3954 u78 78)⟩,⟨(R u82 Z1107 82),(R Z2114 u97 97),(R Z3198 u61 61),Z4051⟩⟩,⟨⟨⟨Z300,Z4162,Z300,Z300⟩,Z1342,(R u63 Z2390 63),Z3654⟩,⟨(R (R u76 Z613 76) u80 80),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R Z2721 u55 55) u61 61),Z3847⟩,⟨Z962,(R u34 Z1917 34),Z2965,Z3996⟩,⟨Z1161,(R u98 Z2160 98),(R u63 Z3265 63),Z4088⟩⟩,⟨⟨Z362,(R (R Z1420 u12 12) u32 32),Z2512,Z3722⟩,⟨Z664,(R u98 Z1740 98),Z2762,Z3882⟩,⟨(R u82 Z1009 82),Z2011,Z3013,Z4013⟩,⟨(R u96 Z1213 96),Z2228,Z3339,(R Z4112 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4117,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1218,(R Z2249 u12 12),Z3422⟩,⟨Z385,(R u76 Z1430 76),(R Z2539 u97 97),Z3739⟩,⟨Z687,Z1752,Z2778,(R Z3896 u78 78)⟩,⟨Z1025,Z2019,(R u127 (R u123 Z3051 123) 127),Z4020⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4133 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1251,Z2309,Z3542⟩,⟨(R u65 Z440 65),Z1490,(R (R Z2620 u55 55) u59 59),Z3786⟩,⟨(R u82 (R u65 Z866 65) 82),Z1824,(R Z2880 u55 55),(R Z3941 u78 78)⟩,⟨Z1070,Z2080,(R Z3096 u59 59),Z4039⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4150,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1299 18),Z2344,Z3604⟩,⟨(R u79 (R u76 Z544 76) 79),(R u96 Z1528 96),Z2678,Z3823⟩,⟨Z926,Z1886,(R (R Z2933 u59 59) u61 61),(R Z3959 u78 78)⟩,⟨(R u82 Z1119 82),(R u34 Z2125 34),Z3221,Z4057⟩⟩,⟨⟨⟨Z316,Z4167,Z316,Z316⟩,Z1358,Z2446,Z3683⟩,⟨Z624,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2733,Z3860⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),Z2972,Z4002⟩,⟨(R (R Z1180 u95 95) u119 119),Z2179,(R u63 Z3272 63),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4121,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 Z1225 96),(R u76 Z2258 76),Z3491⟩,⟨(R Z404 u80 80),(R u96 (R u76 Z1437 76) 96),(R u34 (R u18 Z2560 18) 34),Z3758⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1766,Z2783,Z3902⟩,⟨Z1038,Z2028,(R u127 (R u123 Z3061 123) 127),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4137 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1267,(R (R Z2325 u111 111) u125 125),Z3574⟩,⟨(R u65 Z449 65),(R (R Z1497 u95 95) u125 125),Z2647,Z3792⟩,⟨(R u82 Z902 82),(R u98 Z1837 98),Z2897,(R Z3945 u78 78)⟩,⟨Z1076,Z2089,Z3111,Z4043⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4155,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1323 82),Z2363,Z3633⟩,⟨(R u79 Z551 79),(R u96 Z1539 96),Z2692,Z3829⟩,⟨Z937,(R Z1903 u97 97),(R u123 Z2940 123),Z3983⟩,⟨Z1134,(R u98 Z2145 98),(R (R Z3226 u125 125) u128 128),Z4061⟩⟩,⟨⟨(R u79 Z331 79),(R Z1367 u59 59),Z2456,Z3703⟩,⟨Z638,(R u34 (R u1 Z1669 1) 34),(R (R Z2750 u119 119) u125 125),Z3868⟩,⟨(R u18 Z983 18),Z1959,Z2990,Z4006⟩,⟨Z1188,(R Z2195 u59 59),Z3325,(R (R Z4105 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4125,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1231,(R Z2270 u112 112),Z3503⟩,⟨(R u1 Z417 1),Z1452,(R u98 (R u82 Z2586 82) 98),Z3762⟩,⟨Z792,(R (R Z1794 u97 97) u103 103),Z2794,(R Z3909 u112 112)⟩,⟨Z1046,(R (R Z2059 u103 103) u112 112),Z3071,Z4029⟩⟩,⟨⟨⟨Z174,Z4142,Z174,Z174⟩,Z1280,Z2330,Z3589⟩,⟨(R (R Z510 u66 66) u78 78),Z1507,Z2655,Z3803⟩,⟨(R u82 Z909 82),Z1852,(R (R Z2907 u119 119) u128 128),(R Z3951 u78 78)⟩,⟨(R u18 Z1089 18),Z2103,Z3194,Z4047⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4159,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1331 82),(R (R Z2381 u78 78) u112 112),Z3641⟩,⟨(R u76 Z599 76),(R u63 Z1568 63),Z2707,Z3835⟩,⟨Z950,(R u34 Z1910 34),(R u123 Z2953 123),(R Z3993 u103 103)⟩,⟨(R Z1154 u55 55),(R u98 Z2154 98),(R u63 Z3236 63),(R Z4079 u103 103)⟩⟩,⟨⟨(R Z349 u103 103),Z1394,Z2488,Z3718⟩,⟨(R u79 Z659 79),(R u98 Z1736 98),Z2755,Z3876⟩,⟨(R u82 Z1000 82),(R Z1982 u55 55),Z3001,Z4010⟩,⟨(R u96 Z1210 96),Z2223,Z3333,(R Z4109 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4129,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1242,(R Z2299 u61 61),Z3536⟩,⟨(R u1 Z424 1),(R Z1470 u61 61),Z2604,Z3771⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),Z2805,Z3914⟩,⟨Z1063,Z2070,Z3091,Z4033⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4146,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1286,Z2339,Z3595⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1521 u32 32),Z2666,Z3810⟩,⟨(R u82 (R Z916 u66 66) 82),Z1867,Z2912,(R Z3955 u78 78)⟩,⟨(R u82 Z1108 82),(R Z2115 u97 97),(R Z3199 u61 61),(R Z4053 u103 103)⟩⟩,⟨⟨⟨Z303,Z4163,Z303,Z303⟩,Z1344,(R u63 Z2394 63),Z3661⟩,⟨(R (R u76 Z614 76) u80 80),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2722 u55 55) u61 61),Z3848⟩,⟨Z966,(R u34 Z1922 34),Z2966,Z3997⟩,⟨Z1167,(R u98 Z2161 98),(R u63 Z3266 63),Z4091⟩⟩,⟨⟨Z372,(R u96 Z1421 96),Z2513,Z3725⟩,⟨(R Z669 u78 78),(R u98 Z1742 98),Z2763,Z3883⟩,⟨(R u82 Z1010 82),Z2013,Z3015,Z4014⟩,⟨Z1214,Z2229,Z3341,(R Z4113 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4118,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1222 96),Z2252,Z3427⟩,⟨(R Z400 u80 80),(R u96 (R u76 Z1432 76) 96),Z2541,Z3745⟩,⟨Z694,Z1763,Z2779,Z3899⟩,⟨Z1027,Z2020,(R u127 (R u123 Z3055 123) 127),(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4134 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1254,Z2311,Z3543⟩,⟨(R u65 Z443 65),(R Z1494 u95 95),Z2624,Z3787⟩,⟨(R u18 Z891 18),(R u98 Z1826 98),(R Z2881 u55 55),(R Z3942 u78 78)⟩,⟨Z1072,Z2083,(R u123 Z3099 123),Z4040⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4152,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1303 18),Z2345,Z3613⟩,⟨(R u79 (R u76 Z545 76) 79),(R u96 Z1530 96),Z2680,Z3826⟩,⟨Z934,Z1898,(R (R Z2934 u59 59) u61 61),(R Z3960 u78 78)⟩,⟨(R u82 Z1120 82),(R u34 Z2128 34),Z3223,Z4058⟩⟩,⟨⟨Z319,(R Z1363 u59 59),Z2448,Z3684⟩,⟨Z626,(R u34 (R u1 Z1663 1) 34),Z2736,Z3861⟩,⟨(R u18 Z973 18),(R u98 Z1943 98),Z2977,Z4003⟩,⟨(R (R Z1181 u95 95) u119 119),Z2185,Z3317,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4122,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1226 96),(R u76 Z2259 76),Z3493⟩,⟨(R Z405 u80 80),(R u96 Z1438 96),(R u34 (R u18 Z2561 18) 34),Z3759⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1768,Z2787,(R Z3906 u103 103)⟩,⟨Z1039,Z2031,(R u127 (R u123 Z3062 123) 127),Z4026⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4138 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1268,(R (R Z2326 u111 111) u125 125),Z3575⟩,⟨(R u65 Z450 65),(R (R Z1499 u95 95) u125 125),Z2652,Z3794⟩,⟨(R u82 Z903 82),(R u98 Z1839 98),Z2898,(R Z3947 u78 78)⟩,⟨(R u18 Z1077 18),Z2091,(R Z3123 u128 128),Z4044⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4156,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1325 82),(R (R Z2377 u78 78) u112 112),Z3635⟩,⟨(R u79 Z555 79),(R u96 Z1541 96),Z2697,Z3830⟩,⟨Z938,(R (R Z1904 u97 97) u103 103),(R u123 Z2942 123),Z3984⟩,⟨Z1141,(R u98 Z2148 98),(R (R Z3227 u125 125) u128 128),Z4062⟩⟩,⟨⟨(R u79 Z334 79),(R u123 Z1382 123),Z2458,Z3704⟩,⟨(R u79 Z656 79),(R u34 Z1719 34),(R Z2751 u125 125),Z3873⟩,⟨(R u18 Z985 18),Z1962,Z2992,Z4007⟩,⟨Z1189,(R Z2196 u59 59),Z3327,(R Z4106 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4126,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1235,Z2276,Z3517⟩,⟨(R u1 Z420 1),Z1455,(R u98 (R u82 Z2587 82) 98),Z3763⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1795 u97 97) u103 103),Z2799,Z3911⟩,⟨Z1051,Z2064,Z3085,Z4030⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4143,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1282,Z2331,Z3591⟩,⟨Z512,Z1508,Z2656,Z3805⟩,⟨(R u82 Z910 82),Z1854,(R (R Z2909 u119 119) u128 128),(R (R Z3952 u78 78) u112 112)⟩,⟨(R u18 Z1094 18),Z2109,Z3196,Z4048⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4160,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1332 82),(R u63 Z2385 63),Z3642⟩,⟨(R u76 Z601 76),(R u63 Z1571 63),Z2710,Z3837⟩,⟨Z960,(R u34 Z1911 34),(R u123 Z2954 123),(R Z3994 u103 103)⟩,⟨(R Z1155 u55 55),(R u98 Z2157 98),(R u63 Z3246 63),Z4081⟩⟩,⟨⟨Z353,Z1398,Z2499,Z3719⟩,⟨(R u79 Z660 79),(R u98 Z1737 98),Z2756,Z3880⟩,⟨(R u82 Z1007 82),(R Z1983 u55 55),Z3003,Z4011⟩,⟨Z1211,Z2224,Z3335,(R Z4110 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4130,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1245,(R Z2300 u61 61),Z3538⟩,⟨(R u1 Z426 1),(R Z1471 u61 61),(R (R Z2615 u55 55) u59 59),Z3773⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),Z2859,Z3915⟩,⟨Z1064,Z2074,(R Z3092 u59 59),Z4034⟩⟩,⟨⟨⟨Z194,Z4147,Z194,Z194⟩,Z1288,Z2341,Z3596⟩,⟨(R u79 (R u76 Z539 76) 79),Z1525,Z2670,Z3813⟩,⟨Z917,Z1868,Z2920,(R Z3956 u78 78)⟩,⟨(R u82 Z1109 82),Z2117,(R Z3200 u61 61),Z4054⟩⟩,⟨⟨⟨Z304,Z4164,Z304,Z304⟩,Z1347,(R u63 Z2396 63),Z3670⟩,⟨(R (R u76 Z616 76) u80 80),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R Z2724 u55 55) u61 61),Z3854⟩,⟨Z967,(R u98 Z1932 98),Z2968,Z3998⟩,⟨(R Z1176 u95 95),(R u98 Z2163 98),(R u63 Z3267 63),Z4093⟩⟩,⟨⟨Z373,(R u96 Z1425 96),Z2525,Z3733⟩,⟨Z674,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2767,Z3884⟩,⟨(R u82 Z1011 82),Z2014,(R u127 (R u123 Z3045 123) 127),Z4016⟩,⟨Z1215,Z2231,Z3349,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4119,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 Z1223 96),(R u76 Z2253 76),Z3458⟩,⟨Z402,(R u96 Z1433 96),(R u34 (R u18 Z2551 18) 34),Z3749⟩,⟨(R u79 Z761 79),Z1764,Z2781,Z3900⟩,⟨Z1032,Z2021,(R u127 (R u123 Z3056 123) 127),Z4023⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4135 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1262,Z2320,Z3547⟩,⟨(R u65 Z446 65),(R (R Z1495 u95 95) u125 125),(R u123 Z2629 123),Z3789⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),(R Z2883 u55 55),(R Z3943 u78 78)⟩,⟨Z1074,Z2086,(R u123 Z3101 123),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4153,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1316 82),Z2354,Z3620⟩,⟨(R u76 Z547 76),Z1533,Z2690,Z3827⟩,⟨Z935,(R (R Z1900 u97 97) u103 103),(R (R Z2935 u59 59) u61 61),Z3981⟩,⟨Z1126,(R u34 Z2131 34),(R (R Z3224 u125 125) u128 128),Z4059⟩⟩,⟨⟨(R u79 Z328 79),(R Z1364 u59 59),Z2450,Z3686⟩,⟨Z628,(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),Z3863⟩,⟨(R u18 Z974 18),(R u98 Z1944 98),Z2978,Z4004⟩,⟨Z1182,(R Z2191 u59 59),Z3318,(R Z4103 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4123,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1227,(R u76 Z2265 76),Z3495⟩,⟨Z406,(R u96 (R u76 Z1439 76) 96),(R u98 (R u82 Z2577 82) 98),Z3760⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1769,Z2788,Z3907⟩,⟨Z1043,Z2053,(R u127 (R u123 Z3063 123) 127),Z4027⟩⟩,⟨⟨⟨Z139,(R Z4139 u112 112),Z139,Z139⟩,Z1273,(R (R Z2328 u111 111) u125 125),Z3579⟩,⟨(R u65 Z452 65),Z1500,Z2653,Z3799⟩,⟨(R u82 Z906 82),(R u98 Z1840 98),Z2901,(R (R Z3949 u78 78) u103 103)⟩,⟨(R u18 Z1083 18),Z2096,Z3177,Z4045⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4157,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1328 82),(R (R Z2378 u78 78) u112 112),Z3637⟩,⟨(R u79 Z556 79),(R Z1551 u78 78),Z2700,Z3831⟩,⟨Z948,Z1905,Z2946,Z3985⟩,⟨(R Z1151 u55 55),(R u98 Z2151 98),(R Z3228 u125 125),Z4063⟩⟩,⟨⟨(R u79 Z340 79),(R u123 Z1387 123),Z2459,Z3706⟩,⟨(R u79 Z657 79),(R u34 (R Z1729 u2 2) 34),(R (R Z2752 u119 119) u125 125),Z3874⟩,⟨(R u82 Z997 82),Z1965,Z2997,Z4008⟩,⟨Z1192,(R u123 Z2212 123),Z3328,(R Z4107 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4127,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1236,Z2277,Z3521⟩,⟨(R u1 Z421 1),Z1464,Z2594,Z3764⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,Z2802,Z3912⟩,⟨Z1053,Z2065,Z3086,Z4031⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4144,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1283,Z2332,Z3593⟩,⟨Z528,Z1509,Z2664,Z3806⟩,⟨(R u82 Z912 82),Z1855,(R (R Z2910 u119 119) u128 128),(R Z3953 u78 78)⟩,⟨(R u82 Z1103 82),(R Z2112 u97 97),Z3197,Z4049⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z4161,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,Z1341,(R u63 Z2388 63),Z3644⟩,⟨(R (R u76 Z612 76) u80 80),(R u96 Z1643 96),Z2719,Z3840⟩,⟨Z961,(R u34 Z1916 34),(R Z2963 u125 125),Z3995⟩,⟨Z1158,(R u98 Z2158 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4085 u112 112)⟩⟩,⟨⟨Z361,Z1403,Z2511,Z3721⟩,⟨Z663,(R u98 Z1739 98),Z2757,Z3881⟩,⟨(R u82 Z1008 82),(R Z1984 u55 55),Z3004,Z4012⟩,⟨Z1212,Z2226,Z3337,(R Z4111 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4131,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1247,(R Z2302 u61 61),Z3539⟩,⟨(R u65 Z434 65),(R Z1473 u61 61),(R (R Z2616 u55 55) u59 59),Z3774⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1813 34),Z2871,Z3916⟩,⟨Z1065,Z2076,(R Z3093 u59 59),Z4036⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4148,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1290 18),Z2342,Z3601⟩,⟨(R u76 Z542 76),(R Z1526 u32 32),Z2671,Z3816⟩,⟨Z922,Z1875,Z2922,(R Z3957 u78 78)⟩,⟨(R u82 Z1113 82),(R u34 Z2119 34),(R Z3201 u61 61),Z4055⟩⟩,⟨⟨⟨Z307,Z4165,Z307,Z307⟩,Z1349,(R u63 Z2399 63),Z3680⟩,⟨(R (R u76 Z617 76) u80 80),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R Z2726 u55 55) u61 61),Z3858⟩,⟨Z970,(R u98 Z1936 98),Z2969,(R Z3999 u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2170,(R u63 Z3269 63),Z4095⟩⟩,⟨⟨Z377,(R u96 (R u76 Z1426 76) 96),(R Z2537 u97 97),Z3735⟩,⟨Z675,Z1746,Z2768,Z3885⟩,⟨(R u82 Z1012 82),Z2016,(R u127 (R u123 Z3049 123) 127),Z4017⟩,⟨(R u96 Z1216 96),Z2235,Z3397,(R Z4115 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
