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
private def s2571229 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12685090997) (lf 2007269) (lf 3441009)) (node (lf 5570224147) (lf 12617973936) (lf 132507057627309) (lf 15436374118)) (node (lf 10773348927599370633250) (lf 1504246261309030414) (lf 16577880279) (lf 16107044942)) (node (lf 15906349229) (lf 66526963769431) (lf 3227941) (lf 15906349229))) (node (node (lf 11208351879) (lf 1107986125593821334) (lf 9076870067985174806694) (lf 3391869)) (node (lf 1237139) (lf 56630687948871) (lf 132507057856689) (lf 11677769774)) (node (lf 100616656707719) (lf 1728595) (lf 136904835801273) (lf 15369715802)) (node (lf 792729753094504590) (lf 122610379350219) (lf 3391803) (lf 792729753094504590))) (node (node (lf 5033517067) (lf 16711622825) (lf 9150634525732254580904) (lf 131951059927056)) (node (lf 12416376969) (lf 15638077641) (lf 134706483585203) (lf 128655075131446)) (node (lf 15637749927) (lf 1744981) (lf 745531) (lf 16242221170)) (node (lf 132503030849681) (lf 68725987057755) (lf 3490127) (lf 132503030849681))) (node (node (lf 11745222791) (lf 102816283967642) (lf 1071986469458690218) (lf 16643981340)) (node (lf 10403111055) (lf 128656552321162) (lf 136905641320661) (lf 138550948364346)) (node (lf 102816082649227) (lf 1540279456911376406) (lf 2023663) (lf 138554706460786)) (node (lf 102816619585683) (lf 1585320401323098144) (lf 3162467) (lf 102816619585683)))) (node (node (node (lf 1204363) (lf 1499191) (lf 1612345848116068390) (lf 3539313)) (node (lf 12013707411) (lf 811075) (lf 9298240007367613317292) (lf 16241680498)) (node (lf 1417385) (lf 62128917192783) (lf 16577650871) (lf 119861129461846)) (node (lf 1360113478899417126) (lf 14564384981) (lf 3359023) (lf 1360113478899417126))) (node (node (lf 13356032135) (lf 12416639157) (lf 66527500755017) (lf 10939924496)) (node (lf 1499287) (lf 127008023044231) (lf 1085498367919390896) (lf 131953073193006)) (node (lf 127005875364007) (lf 102158438020456222141603906) (lf 9187586568371679461560) (lf 133055537627226)) (node (lf 1071952929991475342) (lf 121510733373595) (lf 3178821) (lf 1071952929991475342))) (node (node (lf 11476787339) (lf 4094124083) (lf 7315742795) (lf 1335324)) (node (lf 972878684649324680) (lf 15638012041) (lf 133605898215603) (lf 138550679928886)) (node (lf 12416524425) (lf 14832804051) (lf 8389501021) (lf 131956831289446)) (node (lf 11879653521) (lf 68725987057693) (lf 3359063) (lf 11879653521))) (node (node (lf 26940249612303) (lf 12685107373) (lf 1941613) (lf 12214255651)) (node (lf 14899429518) (lf 7315628109) (lf 134706483601589) (lf 786499)) (node (lf 6862972516324592599178) (lf 119311441748119) (lf 3162371) (lf 6862972516324592599178)) (node (lf 6863008549520194945170) (lf 1859683) (lf 3359079) (lf 6863008549520194945170)))) (node (node (node (lf 1543577607) (lf 1396146674501730326) (lf 131407277777063) (lf 3342709)) (node (lf 12013756563) (lf 1745097) (lf 16040943847) (lf 16912769148)) (node (lf 1876141) (lf 62128917192777) (lf 1693419988130267224) (lf 126458199326806)) (node (lf 97318524510375) (lf 16711885013) (lf 3506479) (lf 97318524510375))) (node (node (lf 110510650499207) (lf 16711622839) (lf 136904835915977) (lf 9664225296)) (node (lf 14429905047) (lf 1646665) (lf 7852679267) (lf 102266795671606)) (node (lf 8486322024707362447522) (lf 133605361361107) (lf 1024107) (lf 15435874400)) (node (lf 62125695688721) (lf 999920078253867210) (lf 3342661) (lf 62125695688721))) (node (node (lf 13624500363) (lf 11584825526706189451290) (lf 131407546245291) (lf 639004)) (node (lf 12550627475) (lf 58829979639883) (lf 1099011914909499570) (lf 119859250413626)) (node (lf 32438747504683) (lf 16443449557) (lf 139104664527037) (lf 131957099724906)) (node (lf 8855234388183685070992) (lf 138553297944788) (lf 3318163) (lf 8855234388183685070992))) (node (node (lf 792713258540826760) (lf 16980091061) (lf 139104396091627) (lf 1335374)) (node (lf 1335331) (lf 14832771277) (lf 9150688575524852891828) (lf 16643981379)) (node (lf 7315267629) (lf 8191327264458147414166) (lf 3449251) (lf 7315267629)) (node (lf 3825639475) (lf 1089997568963535010) (lf 3539303) (lf 3825639475)))) (node (node (node (lf 9597689991) (lf 828762948696850582) (lf 9076870068535266394278) (lf 3449251)) (node (lf 1237015) (lf 1876181) (lf 1974385) (lf 11677581358)) (node (lf 56628540203047) (lf 131955422757064) (lf 136905775554793) (lf 136353804124246)) (node (lf 131403519221927) (lf 6241869907) (lf 3424567) (lf 131403519221927))) (node (node (lf 13490266249) (lf 1515701) (lf 136905372803241) (lf 9664462864)) (node (lf 12282159239) (lf 14564270279) (lf 135806129692883) (lf 119858981978166)) (node (lf 3825606697) (lf 133605361344659) (lf 942171) (lf 16912449632)) (node (lf 11879702697) (lf 999919527894007962) (lf 3342667) (lf 11879702697))) (node (node (lf 9731956875) (lf 102816351084699) (lf 131407411962027) (lf 1875996)) (node (lf 14698373275) (lf 120410282221707) (lf 68727597867093) (lf 128655343566906)) (node (lf 129204361732267) (lf 16443416725) (lf 139104597409980) (lf 133057014022256)) (node (lf 102816619602099) (lf 1827035) (lf 3473761) (lf 102816619602099))) (node (node (lf 936845489248256136) (lf 12617973936) (lf 139104127639725) (lf 14631067738)) (node (lf 1368227) (lf 15906480269) (lf 16712130791) (lf 786510)) (node (lf 11611234445) (lf 9076798001593970114710) (lf 3490065) (lf 11611234445)) (node (lf 12416622771) (lf 958565) (lf 3342701) (lf 12416622771))))) (node (node (node (node (lf 1138823) (lf 16443187381) (lf 1892455) (lf 3457393)) (node (lf 82814444134824463330082835) (lf 581699) (lf 139104127393965) (lf 15704809578)) (node (lf 1384611) (lf 1504245711217672206) (lf 16577880247) (lf 16241279054)) (node (lf 15906218125) (lf 66526963769429) (lf 3309861) (lf 15906218125))) (node (node (lf 13355835527) (lf 1515577) (lf 1908841) (lf 3416479)) (node (lf 12282159251) (lf 56630151012359) (lf 132507057660081) (lf 15369355310)) (node (lf 127005875314855) (lf 50033618231379) (lf 1121531563521933528) (lf 126458467762266)) (node (lf 1071953480082866342) (lf 122610379350171) (lf 3522875) (lf 1071953480082866342))) (node (node (lf 11476770955) (lf 2039993) (lf 9150666052578913616040) (lf 133050571571216)) (node (lf 101165137297544) (lf 14027399305) (lf 135805995344083) (lf 131953610063926)) (node (lf 12416589993) (lf 7852433491) (lf 2072701) (lf 16644874360)) (node (lf 11879686289) (lf 53332555816989) (lf 3277139) (lf 11879686289))) (node (node (lf 783705509597364358) (lf 1548349) (lf 1071986469458493610) (lf 16912449564)) (node (lf 14966513807) (lf 1679437) (lf 136905641320629) (lf 639043)) (node (lf 129205167055019) (lf 1540278906820018198) (lf 2023647) (lf 138555109113976)) (node (lf 133603213631667) (lf 1585320401323032608) (lf 3260771) (lf 133603213631667)))) (node (node (node (lf 1335435) (lf 31339772698647) (lf 1612345298024710182) (lf 3178869)) (node (lf 10403111059) (lf 696397) (lf 16175194347) (lf 16643981347)) (node (lf 1482921) (lf 53331750412305) (lf 9150697582724241866934) (lf 14362083414)) (node (lf 1360113478899417102) (lf 136903762043081) (lf 3408175) (lf 1360113478899417102))) (node (node (lf 7305658333200028598407) (lf 136901614297269) (lf 136905372803303) (lf 95667175669776)) (node (lf 1761431) (lf 126458200129735) (lf 1085498367650955440) (lf 133052584837166)) (node (lf 127005338427527) (lf 102158438020455122562727954) (lf 1121531562716496056) (lf 136354072559706)) (node (lf 1450033) (lf 122610245066955) (lf 3227973) (lf 1450033))) (node (node (lf 13624270987) (lf 4094124075) (lf 7181459531) (lf 11677319196)) (node (lf 118759605059720) (lf 8560262142083443769480) (lf 1108019665061036242) (lf 12482797626)) (node (lf 15637881001) (lf 16443416787) (lf 68727329366109) (lf 133056342933606)) (node (lf 16174686377) (lf 139103053766869) (lf 3424599) (lf 16174686377))) (node (node (lf 82209907429036952849072140) (lf 16980091067) (lf 68727060930637) (lf 12215148598)) (node (lf 14899396750) (lf 14027432139) (lf 139104933028053) (lf 15435874371)) (node (lf 8633913991695816810658) (lf 122610110881991) (lf 3293443) (lf 8633913991695816810658)) (node (lf 8929043885775664726162) (lf 106994141370980030466244642) (lf 3424615) (lf 8929043885775664726162)))) (node (node (node (lf 1543626759) (lf 1396146124410372118) (lf 131407143526599) (lf 3252619)) (node (lf 14161240211) (lf 1876169) (lf 16040943791) (lf 100067235512366)) (node (lf 1876149) (lf 62128917192721) (lf 1693419988130267192) (lf 128657222615126)) (node (lf 97318524510351) (lf 16711885001) (lf 3522863) (lf 97318524510351))) (node (node (lf 11342520455) (lf 12416639145) (lf 136904835915945) (lf 9664315408)) (node (lf 12282159251) (lf 7047028745) (lf 7852679251) (lf 12214362166)) (node (lf 8486285992611741450374) (lf 133605361377491) (lf 1024091) (lf 15704342624)) (node (lf 11879702701) (lf 999920078253867162) (lf 3375433) (lf 11879702701))) (node (node (lf 112161729912970) (lf 103916399648939) (lf 130307900334283) (lf 14362001436)) (node (lf 14698111123) (lf 50033081278475) (lf 1108019114164240562) (lf 12483035194)) (node (lf 32438747488267) (lf 14564368533) (lf 139104664395965) (lf 133056611369066)) (node (lf 1466419) (lf 138553297944780) (lf 3375457) (lf 1466419))) (node (node (lf 936828446616682632) (lf 16980091053) (lf 132507057873101) (lf 14362001443)) (node (lf 319523) (lf 15906513101) (lf 9298262528114529304756) (lf 16912449603)) (node (lf 7315234829) (lf 9076798002144061571222) (lf 3482023) (lf 7315234829)) (node (lf 7852204085) (lf 1089999767986790562) (lf 3178861) (lf 7852204085)))) (node (node (node (lf 11208302727) (lf 1107986675685277862) (lf 8781695141208057757862) (lf 3473785)) (node (lf 47832446984211) (lf 125358554317000) (lf 1657386792527921232) (lf 117659421818926)) (node (lf 100617059377319) (lf 114912656949392) (lf 136905775554745) (lf 138552827412566)) (node (lf 131403519221903) (lf 6241869899) (lf 3473719) (lf 131403519221903))) (node (node (lf 900812294115631238) (lf 16711622837) (lf 132506789159081) (lf 15369109520)) (node (lf 14429642887) (lf 15638012103) (lf 135806129692851) (lf 12214599734)) (node (lf 7046766601) (lf 981902380739747986) (lf 942139) (lf 15436914790)) (node (lf 132503030849705) (lf 1810525) (lf 3359055) (lf 132503030849705))) (node (node (lf 9731956871) (lf 103366643826858) (lf 131407411765419) (lf 15435874332)) (node (lf 120409073868947) (lf 129206375243915) (lf 68727597867061) (lf 131953878499386)) (node (lf 102815948431499) (lf 1761367) (lf 139104597278908) (lf 136355548954736)) (node (lf 100617462112403) (lf 1827031) (lf 3490145) (lf 100617462112403))) (node (node (lf 936845489248239752) (lf 1540280) (lf 130307900154029) (lf 1335392)) (node (lf 1400995) (lf 8707854109071898132620) (lf 16712130775) (lf 1876046)) (node (lf 15906218155) (lf 1777753) (lf 3391763) (lf 15906218155)) (node (lf 12685058227) (lf 1876195) (lf 3285391) (lf 12685058227))))) (node (node (node (node (lf 1204359) (lf 12685058197) (lf 1612345848116297798) (lf 3482023)) (node (lf 10134659219) (lf 614467) (lf 8855504637150434525356) (lf 16107044899)) (node (lf 1417379) (lf 1712209) (lf 16577781975) (lf 16643981390)) (node (lf 8707709976289488486540) (lf 66526963769417) (lf 3326245) (lf 8707709976289488486540))) (node (node (lf 11208417415) (lf 66524279136309) (lf 66528037642343) (lf 3383707)) (node (lf 14429642899) (lf 127008023060679) (lf 1085498367919587536) (lf 126455514972206)) (node (lf 127004935774343) (lf 47834460741651) (lf 1121531563521933496) (lf 128657491050586)) (node (lf 1071953480082866318) (lf 121510733439179) (lf 3350935) (lf 1071953480082866318))) (node (node (lf 13624254603) (lf 16711622825) (lf 1925227) (lf 136349106503696)) (node (lf 118757323341960) (lf 15638143177) (lf 135805995344051) (lf 133053121708086)) (node (lf 11879653513) (lf 6241853525) (lf 8389566573) (lf 16913309820)) (node (lf 16174686381) (lf 68725718605853) (lf 3293523) (lf 16174686381))) (node (node (lf 1187857) (lf 33539064438813) (lf 1062978719843958954) (lf 11677319203)) (node (lf 10335993998) (lf 6241755211) (lf 139104664576213) (lf 14362001475)) (node (lf 129204361715851) (lf 122610110882003) (lf 1958111) (lf 129204361715851)) (node (lf 133602945163411) (lf 1585320401054597152) (lf 3309923) (lf 133602945163411)))) (node (node (node (lf 1335443) (lf 1396146674501828646) (lf 128108608643271) (lf 3277173)) (node (lf 12013723795) (lf 11953940565911115726914) (lf 16175194343) (lf 16644333688)) (node (lf 1876137) (lf 62127843434513) (lf 2039929) (lf 14362124374)) (node (lf 1360113478899384334) (lf 14564384969) (lf 3440943) (lf 1360113478899384334))) (node (node (lf 1188989886728839174) (lf 12416639145) (lf 132506789404873) (lf 100065222246416)) (node (lf 12282159239) (lf 117661167575174) (lf 1085497268139327664) (lf 136351119769646)) (node (lf 127005875298439) (lf 120410953392339) (lf 1121530463204868280) (lf 138553095848026)) (node (lf 26941189365777) (lf 122610245066907) (lf 3260741) (lf 26941189365777))) (node (node (lf 11476885643) (lf 3959840811) (lf 131407546245347) (lf 12214255644)) (node (lf 118759605043336) (lf 1663051) (lf 1108019665061036210) (lf 12482887738)) (node (lf 15637749897) (lf 14295916693) (lf 14020088509751603462204) (lf 136354877866086)) (node (lf 132503030800529) (lf 139103053766861) (lf 3473751) (lf 132503030800529))) (node (node (lf 82209907429036952849072136) (lf 139100906021045) (lf 68727060930605) (lf 12483584058)) (node (lf 122056126677134) (lf 14832738507) (lf 139104933028021) (lf 15704342595)) (node (lf 8633859947400709554314) (lf 135804116164759) (lf 3326211) (lf 8633859947400709554314)) (node (lf 8929061900174174208146) (lf 133606435250403) (lf 3457383) (lf 8929061900174174208146)))) (node (node (node (lf 2617434119) (lf 101717107957927) (lf 131407143526567) (lf 3375481)) (node (lf 14161436819) (lf 1745101) (lf 16040911023) (lf 102266258800686)) (node (lf 1026919682631073954) (lf 132505178579089) (lf 1693419988130136120) (lf 131955757547606)) (node (lf 131403519221931) (lf 1117012018962530504) (lf 3359031) (lf 131403519221931))) (node (node (lf 13490004103) (lf 136901614297257) (lf 128108608430249) (lf 117657408552976)) (node (lf 14429642899) (lf 99135754527527676485877768) (lf 7718199347) (lf 12214452278)) (node (lf 8486322021408760414342) (lf 120410953375891) (lf 1024059) (lf 16107044960)) (node (lf 97318524526737) (lf 999920078253801626) (lf 3162443) (lf 97318524526737))) (node (node (lf 1171471) (lf 103916399648923) (lf 130307900334251) (lf 14630469660)) (node (lf 12550627467) (lf 99740291233316286277107722) (lf 2007157) (lf 15369453626)) (node (lf 90068884532266470469812234) (lf 16443482325) (lf 139104127525053) (lf 136355146301546)) (node (lf 32439284441139) (lf 138553297895628) (lf 3408225) (lf 32439284441139))) (node (node (lf 7674638247921714299016) (lf 1135011022429913260) (lf 132507057873069) (lf 14362632278)) (node (lf 352291) (lf 15906611405) (lf 9298276040562678857908) (lf 14362001486)) (node (lf 11879686315) (lf 9076770979996205891734) (lf 3547567) (lf 11879686315)) (node (lf 7852236853) (lf 827491) (lf 3244397) (lf 7852236853)))) (node (node (node (lf 13355786375) (lf 1107986675685277846) (lf 9076843046387410583718) (lf 3506553)) (node (lf 47832446984199) (lf 1630279) (lf 1657386792527724592) (lf 119858445107246)) (node (lf 96218610196615) (lf 131955422757008) (lf 136905641238745) (lf 14630518874)) (node (lf 96218744414351) (lf 6107586635) (lf 3506487) (lf 96218744414351))) (node (node (lf 1138699) (lf 16711622837) (lf 136904835670185) (lf 126453501706256)) (node (lf 14429905047) (lf 13490512009) (lf 134706483716307) (lf 15369420854)) (node (lf 11879653543) (lf 1089988771796639890) (lf 876635) (lf 15705350250)) (node (lf 11879702673) (lf 53332555817045) (lf 3440975) (lf 11879702673))) (node (node (lf 11745239183) (lf 103366643826842) (lf 129207851638955) (lf 15704342556)) (node (lf 120409073868939) (lf 129207314768011) (lf 112434676543674628493180980) (lf 133053390143546)) (node (lf 129205167038635) (lf 1540279456911474758) (lf 139104060407996) (lf 138554572243056)) (node (lf 133602945179827) (lf 1585320401323098192) (lf 3514795) (lf 133602945179827))) (node (node (lf 1204243) (lf 1540272) (lf 139104396091597) (lf 1876131)) (node (lf 1466531) (lf 1504246261309063238) (lf 16712130743) (lf 15435874382)) (node (lf 12685025453) (lf 53332287348821) (lf 3293463) (lf 12685025453)) (node (lf 12148170901) (lf 1908965) (lf 3375473) (lf 12148170901))))) (node (node (node (node (lf 1335431) (lf 16443220149) (lf 1612345848116297766) (lf 3506545)) (node (lf 10403094675) (lf 680003) (lf 9298226494919463764140) (lf 16107462768)) (node (lf 1482915) (lf 62127843434573) (lf 16577781943) (lf 16912449614)) (node (lf 1433647) (lf 136903762043093) (lf 3162411) (lf 1433647))) (node (node (lf 13355901063) (lf 66524279136297) (lf 62129454243913) (lf 9663905808)) (node (lf 1237127) (lf 118210990497927) (lf 1085498367919587504) (lf 128654538260526)) (node (lf 100617059360903) (lf 50033618214931) (lf 1121531563521802424) (lf 131956025983066)) (node (lf 1071953480082833550) (lf 121510733439131) (lf 3547567) (lf 1071953480082833550))) (node (node (lf 10403045515) (lf 1531963) (lf 7315742819) (lf 138548129792016)) (node (lf 118759605059732) (lf 14564270217) (lf 135805995212979) (lf 136351656640566)) (node (lf 15637815465) (lf 14564368595) (lf 8389566557) (lf 128658296356966)) (node (lf 132503030833297) (lf 68725987057749) (lf 3342675) (lf 132503030833297))) (node (node (lf 18143082831881) (lf 12685107381) (lf 1071985919098699946) (lf 11678277678)) (node (lf 14899429526) (lf 6241787981) (lf 139104664576181) (lf 14630469699)) (node (lf 129205167022219) (lf 119311441748167) (lf 16510730462) (lf 129205167022219)) (node (lf 133603213598867) (lf 12986944727638820388896) (lf 3342691) (lf 133603213598867)))) (node (node (node (lf 89070240874630) (lf 1396146674501828630) (lf 128108608643239) (lf 3309941)) (node (lf 14161207443) (lf 1679561) (lf 16175194287) (lf 16912449571)) (node (lf 1482925) (lf 62128917192781) (lf 66528306077753) (lf 15369683030)) (node (lf 1360112928808026126) (lf 16711885015) (lf 3457327) (lf 1360112928808026126))) (node (node (lf 9731907719) (lf 1515703) (lf 132506789404841) (lf 102264245534736)) (node (lf 14429642887) (lf 126457260597382) (lf 1990771) (lf 138550143057966)) (node (lf 6715398561535624495238) (lf 133605092925651) (lf 1024115) (lf 1876064)) (node (lf 62125695688749) (lf 120410684874907) (lf 3293509) (lf 62125695688749))) (node (node (lf 13624369291) (lf 3959775259) (lf 131407546245323) (lf 12482723868)) (node (lf 1269787) (lf 50033081294923) (lf 1108019665060905138) (lf 117660227125306)) (node (lf 1400875) (lf 14832836821) (lf 139104664527069) (lf 138553901154406)) (node (lf 16174686353) (lf 121510666338508) (lf 3490135) (lf 16174686353))) (node (node (lf 97316511015049) (lf 139100906021037) (lf 110016824868412175078228012) (lf 1335363)) (node (lf 53328528777233) (lf 15906480331) (lf 9298276040563618513076) (lf 16107044931)) (node (lf 8633913990596238000266) (lf 9076798002144061571270) (lf 3350935) (lf 8633913990596238000266)) (node (lf 1482805) (lf 1053968771944571042) (lf 3506535) (lf 1482805)))) (node (node (node (lf 4764917767) (lf 135802102669491) (lf 9076870068535266394310) (lf 3424633)) (node (lf 116560313360530) (lf 1876173) (lf 1080995317913796782) (lf 11677491246)) (node (lf 1368103) (lf 132505178546321) (lf 1693419987324829752) (lf 133055269191766)) (node (lf 97318524477583) (lf 1794139) (lf 3408183) (lf 97318524477583))) (node (node (lf 11342585993) (lf 16711622839) (lf 136905372803273) (lf 119856431841296)) (node (lf 118209782145171) (lf 14027399367) (lf 135806129692899) (lf 117659958689846)) (node (lf 1384489) (lf 133605092909203) (lf 942187) (lf 16241279072)) (node (lf 132503030849709) (lf 990912328639266970) (lf 3293515) (lf 132503030849709))) (node (node (lf 43433863553039) (lf 103916399583387) (lf 131407411962059) (lf 786460)) (node (lf 14698111115) (lf 129207314784459) (lf 68727597867123) (lf 126456320278586)) (node (lf 102816082665643) (lf 14832803989) (lf 139104597410012) (lf 138554169589866)) (node (lf 32439284424723) (lf 14967070935) (lf 3440993) (lf 32439284424723))) (node (node (lf 936845489248256140) (lf 12685090993) (lf 139104127639757) (lf 14630469667)) (node (lf 811043) (lf 14832738445) (lf 16712130803) (lf 14630469710)) (node (lf 12684992683) (lf 9076798002144061472918) (lf 3326217) (lf 12684992683)) (node (lf 7852171285) (lf 893029) (lf 3309933) (lf 7852171285)))) (node (node (node (lf 10134610055) (lf 1107986675685179542) (lf 9076870068535266164902) (lf 3187075)) (node (lf 1252047976952643590) (lf 56630151028807) (lf 1657386792259289136) (lf 11677728814)) (node (lf 127005338443943) (lf 131955422724240) (lf 136905641238713) (lf 14630559834)) (node (lf 131403384971431) (lf 122610379350227) (lf 3522871) (lf 131403384971431))) (node (node (lf 5033287691) (lf 1515689) (lf 8855486620552901755048) (lf 128652524994576)) (node (lf 118209782145159) (lf 14564335817) (lf 134706483716275) (lf 126456051843126)) (node (lf 12416524455) (lf 1089990970819895442) (lf 876603) (lf 16108003440)) (node (lf 16174686383) (lf 53332555817037) (lf 3457359) (lf 16174686383))) (node (node (lf 11745222795) (lf 103366643761306) (lf 1071986469458690250) (lf 16241279004)) (node (lf 981886983751221386) (lf 119860459298954) (lf 139104933028083) (lf 136351925076026)) (node (lf 129204227498123) (lf 1540279456911474710) (lf 1139544861982818492) (lf 136355683172466)) (node (lf 133603213615283) (lf 12986944727638820388896) (lf 3539297) (lf 133603213615283))) (node (node (lf 1812127763) (lf 1507504) (lf 139104396091565) (lf 15435874339)) (node (lf 1859747) (lf 1504246261309063182) (lf 16577880295) (lf 15704342606)) (node (lf 15906250925) (lf 53332287348809) (lf 3178789) (lf 15906250925)) (node (lf 16443154611) (lf 1941733) (lf 3408241) (lf 16443154611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbf21fbc3f708dd 0xafc14d47658612 0x1da631285e88ecf 0x18023b5c6190c2d) (w 0x105a3b6c6170c32 0xe3414d476f87da 0x162631285888ee3 0x1dce30b86190bad)) (q (w 0x18523bac4250a21 0x18942e947778c4a 0x10143b486148ef3 0x17b23bdc4250eea) (w 0x50422145ed8ae6 0x1dfe31285fc8efb 0x8723c0c2fb0535 0x17d23c1c0a303ca))) (q (q (w 0x11bc2c085f58c26 0x11bc2fa85aa8b03 0x17742bc45ab851a 0x17d60b181a88af3) (w 0xdda309c4bd08bd 0x14fc3684785815e 0x79c00747878a7a 0x2f4076478981fa)) (q (w 0x1e3610184f48f17 0x118a3c7c77f0bd1 0x7a23c8c1a50096 0x5ec2ac479383f2) (w 0x11c4252479582ee 0x1e6611c81148f2f 0x3aa3cdc5050acd 0x2ac073479d8156)))) (q (q (q (w 0x3a3d0c69b0f3f 0xf6c3cf47a38cea 0x19ac02f800e8f4b 0x17742ed47a78d26) (w 0x1eae30285be8f53 0x17023d6c1cb04fd 0x1ebe2c885c18bba 0x1b823d8c5710b31)) (q (w 0x16823d9c6d10a66 0x19e400745a18c46 0x1ed6348800e8cf3 0x3a3dbc67b001d) (w 0x5f413a466d8cda 0x1eee13d827f0f73 0x1614146856f0b61 0x1efe0bf827c8f7b))) (q (q (w 0x1e623e0c2730aba 0xe243b84799847e 0xccc280836e8ee3 0x163e2b9858e8f87) (w 0xa6c33ec67d001d 0x34c06b800e8f8b 0x165631285948f8f 0x155a3e4c5090439)) (q (w 0x172a3e5c3ff0802 0x18942e447cd8c32 0x18223e8c6150f9f 0x3a3e9c49f0aea) (w 0x2a4061466b8cd6 0x15d42c947d5845e 0x1f663e685bc8faf 0x1f6e13981b304f9))))) (q (q (q (q (w 0x1b1a3eec3cd0535 0x1f7e35d86b70702 0x18823f0c7cf0ba5 0x6e408a46218c46) (w 0x1c3c33a869b04ce 0x1e623f1c17d0d9e 0x9a413587450d22 0x1f9e0d981148fcb)) (q (w 0x1fa63a286910d5e 0x1fa63f481b90d5d 0x19d638786750229 0x96a3f5c5a90519) (w 0x15623f6c0fb01fa 0x1e643f7c3ff0802 0x1a4408a47ed8fda 0x8fc3f686918e8a))) (q (q (w 0x9cc13e47458472 0x4042b785848fe3 0x161628185668adf 0x39a3f9c05f01d1) (w 0x1fde06887f58142 0x1f9a3fcc4df0a4d 0x5d412d47e78372 0x13323fdc26904f2)) (q (w 0x1ffe1fd87fd8802 0x9ea400c26b04b9 0x16242e9480384d6 0x3640764805831a) (w 0x3e407e8220900f 0x35406886789013 0x58c0d1480b81b2 0x203e02f80ec901b)))) (q (q (q (w 0x58c231481181aa 0x2056048800e9027 0x40240bc1bf04f1 0x137c26645818b02) (w 0x206e1f684609033 0x16ea40ec0d301cd 0x20862e9881f8c4a 0x148a411c5eb0811)) (q (w 0x208a412c4f709be 0x1f9c3f848238ae2 0x1cbc39c869f022a 0x71413e467b8cf6) (w 0x3f410d47f184e6 0xd5c04b482781f2 0x86a414c20506af 0x209c3f3819903f6))) (q (q (w 0x1b642a087248fcf 0x21441447878f0e 0x20ae30c85bc904f 0x3a416c4250811) (w 0x2024007482f8cce 0x21c1ab48098a12 0x19c6338800e86af 0x132a418c1fd012d)) (q (w 0x4ca419c3fb0802 0xb04220413381f2 0x96a41ac4a9094e 0x149241bc26703b2) (w 0x87241cc3fd0802 0x12aa051c0a303c2 0x180a41dc2bf058a 0x118c1f945738ae6)))))) (q (q (q (q (q (w 0xe04356483d809e 0xf1438e483f8d36 0x118a1e2c6570e72 0x145a32bc1770302) (w 0xb82420c49b0eda 0x210e1d983b905da 0x1ae4422c1190e45 0x121e1ff8486908f)) (q (w 0x212628285010e95 0x212438884ff0e2d 0x7e4100825c9093 0x15a630f85689097) (w 0x364405805b0c6d 0x213e19a8842909b 0x99c428c353012d 0x214e13d80c30196))) (q (q (w 0x39a42ac2c70075 0x140c38b4857816a 0x140436248598d6e 0x3a42cc8590a12) (w 0x9e242dc0b90166 0x34c3db485d82ea 0x21861a483d490bf 0xeca098c0f90261)) (q (w 0x15d42d1486381b2 0x168e04c80e68aeb 0xfc2432c1190815 0x119a433c0ff07f6) (w 0x1584434c04d009e 0x12a4160831a90d7 0x12c233486d894e 0x1dcc28b486f8092)))) (q (q (q (w 0x11c423043e787ce 0x1dfe3bf85ba90e3 0xf3a439c4d50aad 0x58c0d2487586aa) (w 0x11c42ab48778ac2 0x13402480e890f3 0x13e427b83f090f7 0x140c28383f090fb)) (q (w 0x1f761e587dc90ff 0x1f1c1dc48818762 0x221604780e69107 0x221e3b880a506e1) (w 0x21ca444c1ff0ab5 0xe9c12f487388d2 0x223606d83b29117 0x223e2ae82070aad))) (q (q (w 0x22460bb817d0349 0xee2449c13d0349 0xdb62b180ed06da 0x158c1e583310761) (w 0x225e1168278912b 0x83244cc42d0949 0x15c60e985710b32 0x9822ccc26b04bd)) (q (w 0xd542ae489b81b2 0xc4c21283e6913b 0x16d630f85b487cf 0x17f244fc26b0ab5) (w 0xccc1dc48a18f9e 0x229630c85ea9147 0x229e012802906f1 0x16ea454c34f0535))))) (q (q (q (q (w 0x51c22047778eee 0x10fa455c4a50952 0x22b629185270296 0x6a2457c1470a55) (w 0xb741dc48b182ca 0x164e3e985929167 0x88410e813f0265 0x9fc100827c8fa7)) (q (w 0x42c08781d1116b 0x22e6300849e916f 0xa3400085690b51 0x22ee0fd827a8ad3) (w 0x22f624a849307dd 0x22fe2a9820709e9 0x9f2081c103001d 0x78c11048c18336))) (q (q (w 0x23160f182609187 0x155a3dec7bd0201 0xfec1f748c786a2 0x232615c82ac87df) (w 0xf461e8829507a5 0x1a721e9c31307c9 0x35406b86950a82 0x23362ee86069197)) (q (w 0x233e199850106e5 0x23461e682d70769 0x132a3c2c7710f09 0xcc41d988d386aa) (w 0x1a9c459869c91ab 0x1fe2459c5370a72 0x52c29347f989ee 0xae41b948d78a46)))) (q (q (q (w 0x124440d48d986f2 0x5ce0b987bc9037 0xbbc0c084530909 0x1ef62ad85570996) (w 0x236e1dc82ed0765 0x87246ec1e309a5 0x14141f841db83b6 0xb4c2b443f18a02)) (q (w 0x6042ab48df859e 0xec402782e091c3 0x60408a48e38766 0x149c46b85570402) (w 0x239e06c825c91cb 0x3641dc845d04c1 0x23ae0e584a691d3 0xbfc476c82107b9))) (q (q (w 0x1f841f248ef8612 0xc8c2b448f186c2 0x13e42924569864e 0x7fc103825a91e7) (w 0x23de23b845e91eb 0x1332466c8cd0bb5 0xc4424d48f983c6 0x15442444311884e)) (q (w 0x42409e825f0956 0x7fc2b2812f03d2 0x23ee23c84f48aa3 0x48c10a81150a56) (w 0x132c26981ff0aa2 0xaec15b833b0832 0x158c15688c90522 0x15461f6856508c2))))))) (q (q (q (q (q (q (w 0x45447ec4750885 0x23f247fc4e909c2 0x77410a81150a4e 0x23fc26584cd068e) (w 0x23f60a085630536 0x452480c3db0675 0x132c26981ff11f6 0x23f414884311202)) (q (w 0x105c2108141025e 0x15942b186a30cce 0xf6c2a848fb87da 0xb7416d804f11f6) (w 0x1a8c333846708c2 0x154600483ed0aca 0x134c0b384e903d1 0x199c1f685510996))) (q (q (w 0x122247dc0090ac6 0x195c0e7811504e2 0xdc2b2827b04fe 0x23f602c80e4806f) (w 0xf94480c82105f9 0x1a8c33380369207 0x51413f4037852a 0x241e01b803b120b)) (q (w 0x15943cc86570f7d 0x1e663518667120e 0xc62483c3c30c95 0x1ce03880730946) (w 0x240c18cc0ef0c95 0x1a7c47e862b0616 0x242e0e780789213 0xc1418586a90c56)))) (q (q (q (w 0x18642de82fd0eca 0x26407183610b96 0x1a7c150883f1212 0x1a943cc83db0d36) (w 0x38e286869911f6 0xda3ccc4710d5d 0x241201bc8fd0182 0xde01b803b0292)) (q (w 0x1094182890b0d51 0x174c2f7840507ba 0x18942ee83e90786 0x17242e784670c96) (w 0x26403983610086 0xa842b288fd00b2 0xc02021c69f0d32 0x16f415a83e500ce))) (q (q (w 0x189430c85b30ba6 0xfac20285e90bd6 0x15ac21485d10bca 0x26c04e800111be) (w 0x23c2033c30b0542 0x18ac18580670632 0x1a7c41f80370086 0x38c1ed869b0542)) (q (w 0x1a8433286970a1a 0xd0414a8445095e 0x1a643528693007a 0x45201bc69d11f6) (w 0x235c45681f908ea 0x133c1c885630a4e 0x158c351866709c2 0x19e3cc86a88087))))) (q (q (q (q (w 0x10c35683d9006d 0xc2424d403791f6 0x14cc212806680e7 0xda033c5ef080a) (w 0x59c46240379196 0x27621784188137 0x139408a84890246 0x1544265815f09d2)) (q (w 0xa54351866707da 0x1a72060c5650ac6 0x4f409940e387b2 0x158c117827f043e) (w 0xfac20242b58152 0x30415a43198bca 0x14cc3574037806e 0x132c15ac4e50183))) (q (q (w 0xdc16e84530d3a 0x115413040378ac6 0x16ce2b1878909a6 0x16cc34a854101c5) (w 0x14cc3e3869c8b67 0x133c27286af0cce 0x3c2b185b30122 0x38a01bc667006e)) (q (w 0x16ce27286af0a66 0x1e660908233043d 0x96c27486570229 0x230c22a84cf0242) (w 0xa32090c8dd03c6 0x150434a45b18b62 0x199c34e885b0242 0xc2b285630d46)))) (q (q (q (w 0x452090c3d90d26 0x16c0178079039a 0xc2c354862b08ea 0x176c1ee83050612) (w 0x1a8c33380670bba 0x19e48381df0542 0x19c0f487931175 0xad426584cf07d2)) (q (w 0x142b186670d3a 0xf6410486990d36 0x1a7c356883f0242 0x1a9401b804307b6) (w 0xf6414a82de8087 0x10e01b80030086 0x45424481250139 0x105c014841880cf))) (q (q (w 0x1394033810911fe 0xa541f684cb09d2 0x159401b804300cf 0xde35186670ac6) (w 0x10e0bd83e908cd 0x1e621283091081 0x276280838906dd 0x1134090c4f70acd)) (q (w 0xdc27b84e10996 0x126c3c784049083 0x232e212830910b7 0x159a2e7c5dd0b9d) (w 0xad447dc4cb089a 0x1dd42a184dc920b 0x187c30d84890c16 0x119c2f0860502f6)))))) (q (q (q (q (q (w 0x8941f483eb0c06 0xc2403c88cb0936 0x199434b86a9084a 0x11a422286a30d42) (w 0x1e2203cc341052a 0x11c4060434182ce 0x140c34980790c07 0x12bc41f89050ac2)) (q (w 0x1a7c356869b0542 0x1a64157809d1082 0x220c35280370d3a 0xdba03cc0370cce) (w 0x241434e409d855e 0xb7440a83b28c37 0x132c26983550c36 0x1e422980370cce))) (q (q (w 0x1dd43b6849a8c37 0x1db635286a9084a 0x39a40ac2b50d39 0x21060078091011a) (w 0x12c07448838cce 0x1344441886b1213 0x114c01b861b102a 0x169c2cf461b80f2)) (q (w 0x169e33387c68b3f 0x1e243e3c5350d29 0xeca435c35509a2 0x13422d3c86b0b4e) (w 0xf2c27283b30122 0xb7400785a70d5e 0x199c03c84530c36 0x9c1b94079806e)))) (q (q (q (w 0xdc48245a786de 0x8dc293461b8d3a 0x1a6415088ca90d7 0x23ea441c69f0d52) (w 0x186c01b83b106aa 0x1aa4184876c8c37 0x186c22785668edb 0x3643e3461b806e)) (q (w 0x20541d986af11f7 0xf7240ac4e506aa 0x1a62482c49b119a 0x109448389050612) (w 0x1a7c35284690d52 0x243e05380e6921b 0x1ab441f86031219 0x1a7c30d850109ee))) (q (q (w 0x52c13f490d8d3a 0x3ac00c80c49223 0x10c2444913814e 0x1a9423486a31106) (w 0x119c12c81688087 0x1a52441c561098a 0x134448ac53511d2 0x1abc02184751106)) (q (w 0xa5433383b9112a 0x140434d85610006 0x186c40a84f70d5a 0x10e486803700f2) (w 0xc243b2877f0935 0x11a435484250d3e 0x1a6415084f70d5a 0x243a40ac5010d36))))) (q (q (q (q (w 0x1abc3e3c7c701b2 0x10c166881508e2 0x1a9403c861b121a 0x2ac1b94043806e) (w 0x132c1a8803700f3 0xde02184ff07da 0x23fc30dc2ad082d 0x124427f83ed0212)) (q (w 0x454217861a902b 0xa5401b88150912 0x199c351849100ce 0xfb426584e509d2) (w 0x27201bc04309fe 0x1dc31540438b4e 0x19e02a80690356 0xa6c034c4770181))) (q (q (w 0x276351803700ef 0x86c10e80250265 0x186e211885a89d3 0x27434e83d90761) (w 0xdc14d82f505de 0xd2c45640378d46 0x1a8c034829b068e 0x22841ae409d806e)) (q (w 0x1a6418482a10936 0x1a6c441c83f102b 0x1094034829b065e 0x1a8c354809d0d5a) (w 0x1a9401b832108d2 0x2052034c6030d3e 0x276356883f084a 0xf9424e80670601)))) (q (q (q (w 0x18642e985fd0b7a 0xd742e485cb0c4a 0xfac30d40678612 0x174412285e50a56) (w 0xa3427185af022a 0x172e1bf837d115a 0xed2301c0d90d29 0x1abc17a82ef11f6)) (q (w 0x1a74198829b08ee 0x1a6351803700d2 0xa342f0861f0b51 0x1a61ed80688b53) (w 0x19c1bd85cb107d 0xbe434c83090542 0x1a5c17182f308f6 0x1a8c35086670cca))) (q (q (w 0xc842348445095e 0x1a6c35486a5006e 0x22b404e45cb80d2 0x172c14d83470696) (w 0x11a435180690d36 0x1aa435280370642 0x276212840480d3 0xd7a034c0690d3d)) (q (w 0x1a722e5c5d70f9a 0x11c435783310a66 0x1a430dc4730536 0x86a034c0370d46) (w 0x12442b34815845a 0x106409f852a912b 0x11ec08a48a18866 0x149c1a584e30536)))))))) (q (q (q (q (q (q (q (w 0x23fe24883ed1142 0x1332486c16908cd 0x156a48bc4e303ba 0xa6c1a3834911ca) (w 0x304472c47709be 0x246633386a3006e 0x108c48283c90c95 0x11a4033829d082e)) (q (w 0x1a424883ed0642 0x1a8c01b88e50d5e 0x452472c3090cce 0xdec45088ff047a) (w 0xbcc23d82f911ca 0x1a6c14d869f0d32 0x246434e83330662 0xfb401b86a30cce))) (q (q (w 0x239635480690922 0xab203bc6a300ed 0x23fe20b84190052 0x1a6418489050846) (w 0x20fc354849108d2 0x239401b8077065e 0x1de483806907da 0x1df620b877d0841)) (q (w 0xbcc17c80670d31 0xcc434d883f0536 0x11a403b869d0666 0xa7435480370642) (w 0xfb424888e50efa 0x19e34f86a300d2 0x108203bc2df1219 0x1dc00182ad025e)))) (q (q (q (w 0x10bc08a81dd03be 0x133424883ed11fe 0xa6c198832f0696 0x199c033847508e6) (w 0x1a41f680370d46 0x1a6c234888280cf 0x1a9435686a9084a 0x13fc01b83210d3e)) (q (w 0x186c03384f70a02 0x10a01bc6a3006e 0x137c2ab4067871e 0x19e1ed806680d3) (w 0x15403bc09901d5 0x16ec2e4830106c2 0xc241ee85d30c4a 0x1aa41bd86990542))) (q (q (w 0x10fa17cc69b0d4a 0x90c295827f028e 0xf0435182f90c37 0x1a7447d88da85f3) (w 0x1a7c351829b05f2 0xe741ae42f980ce 0x18942dd85c90eca 0xa8418483dd0ba6)) (q (w 0xdec34e869f0d32 0x1a445683bb0fba 0x1a8c17c86af09be 0xdc35480670d36) (w 0x174418c42f98d4a 0x42b4856b084e 0xd8416983270026 0x17243b2830106ba))))) (q (q (q (q (w 0x177431285ef0b76 0xa841ee85db0ba6 0x50421f42d38612 0x1a62213c52b0633) (w 0x1a7434f856985a6 0x22b41dd87dd06f6 0x220e35784df00d2 0xf04169837b0c35)) (q (w 0x1a8433286970d3e 0x1a6c35486a50d46 0xb8c22284af0d32 0x186e03386a30536) (w 0x23961b087e107b9 0x220c17c861b01c5 0x199434b80670d36 0xdc22284af0d42))) (q (q (w 0x1a8c14d82e30d4a 0x16bc14640678d52 0x10142e8829f05f3 0x132c08083e90b06) (w 0x135426c84db0272 0x181c3ba8517093e 0x176c2ee861d0bde 0x109448283dd08da)) (q (w 0xb5c1d8429f8612 0xa7c1dd83c10d3a 0x1a7c34c804306f6 0x1a9435086650d2e) (w 0x1aa4351829b05c6 0x132a236c0670d5a 0x13d226cc4d507d2 0x136e26584d303fe)))) (q (q (q (w 0x160e1e0829f0d31 0x1a843328697107e 0x1a7c35286ad05c6 0x1a8c03386a90536) (w 0x20fc14f45af88da 0xec41dd869f0d32 0x11b42d7869d05ae 0x1a9435086650d2e)) (q (w 0x1aa4351829b05c6 0x1d92236c0670d5a 0x174c2de83dd0736 0x17a42f586250c32) (w 0x5c445c45af8612 0x185c23786190c37 0x187c288876d0be6 0xfac26585e109aa))) (q (q (w 0x1a84332869707d2 0x1a942128445095e 0x155a237c6a90612 0x18942e983dd0776) (w 0x10143bd85e909aa 0x1aa418486a5084a 0xa7405583788be7 0x10c1bd846f0be6)) (q (w 0xb8c01b869f0d32 0x19c35686a30536 0x220230ec46d0d5e 0x11bc2f9488385ae) (w 0x20fc237c6990542 0x1ab417186a5006e 0x187434f86af0d36 0x19c351829b08da)))))) (q (q (q (q (q (w 0x16ae0b885aa88db 0xf7430ec7730a21 0x15742ac83bb09aa 0x199434b85829173) (w 0x1ab417186a50d42 0x160c23786ae8b07 0x1aa417186a5107e 0x1a7c1ed869b0d5a)) (q (w 0x1a8c14d806708da 0x19e23680e3006e 0x11b61bd80a506e5 0x19c237c48b0acd) (w 0x129421c81148b07 0xbb417881fb0cae 0x137c03484cf0ab2 0x73c31548fb8916))) (q (q (w 0xa6c47d80c0921b 0x19c33386a3006e 0xc9c19188de91f7 0xbf41ae8429002a) (w 0x16ec2e484050816 0x174c2ee86250bde 0xa841ee88e50bb6 0x1a6c41f8907002b)) (q (w 0x117c34f83e907b6 0x22ac18282eb0d32 0x1a5c2c188fb0d5a 0x1a9401b86a10cca) (w 0x19c24586a30536 0xc9e1ec856680cf 0x19c34e83d90b05 0x10a61c3804280cf)))) (q (q (q (w 0xb3c31285bb0ec9 0xf041ee82d30ba6 0xdec1a780690d5e 0x1aa445682a10612) (w 0x199434b848b0d32 0x111425786a30d42 0x160e27086a5006e 0x159a2e4c3910a4d)) (q (w 0x10a434f869b0b06 0xd3c1d8442980ce 0x160e2458457115a 0x159a2edc0dd0771) (w 0x1a8c214869d0b06 0x10a603384e10996 0x149a2c1c8ed0ec9 0x9cc08a45dd8486))) (q (q (w 0x15641a781fb11ae 0x199c29986af00d2 0x138426780370d46 0x10a621480e300ce) (w 0xb4e1e0846b05a5 0x22aa15ac2b500cd 0x1ddc3ba48df8916 0x26406347778eca)) (q (w 0x173428a83610446 0x16fc31286050c2a 0x22ac18282fd0b76 0xa843bb86a90916) (w 0x1a64021869b107e 0xad434e83b1059a 0x10a435680370d46 0xd641a884d50d4a))))) (q (q (q (q (w 0xad634f806706aa 0xa7c1acc46b1209 0xc24212869d0782 0x122c22b86a90762) (w 0x1a7c35086650d2e 0xdec26586a50d32 0x155c3578567069e 0x1ab40338037069e)) (q (w 0x232a2dfc2b50852 0x199434b883f05a6 0x1a6c15086ad0d42 0x1a9435484af0d3e) (w 0x1a7c41f85f285a7 0x1ab422282d30d5e 0xa8424584cb07d2 0xb4e35286990d36))) (q (q (w 0x1a7c41f830907b9 0xb4c34e83b10776 0x10142f486250ba6 0x1aa434d84250542) (w 0x122c22b86990086 0x10a435686a5006e 0x16fc15a84cb07d2 0x216c2a2877a856b)) (q (w 0x1a9435484250612 0x16fe1e5855685a7 0xb7a15ac2b50acd 0x1816230845f00a2) (w 0x23ee352809d0d51 0x109414f830906b1 0x232c2a5877a853f 0x17aa14fc2a1053e)))) (q (q (q (w 0x23ec3b283599056 0x17cc357454b8d52 0x199434b86a9053e 0xa8426583e90d42) (w 0x155c357429f8d4a 0x542f5c3bb0782 0x17ce35086650d2e 0x38a2f4c7790bd1)) (q (w 0xa7c45583050be6 0x1a8c34c869f107e 0x1a6c2b286ad0d4a 0x10a415a84cb07d2) (w 0xb3422f40e3806e 0xad42d980e2853f 0x19e15a83db00ce 0xc24071c3e90be5))) (q (q (w 0x1aa41cb86990c0a 0x1a6c2b086a5006e 0x1a7c41f82950d5a 0xad6033850109ee) (w 0xe5c34c80e30c09 0x10a60a5827881c7 0xad4455830501c5 0x158435280370d46)) (q (w 0x20fc14a86ad0d36 0x19c28084f70d3e 0xad6184858281c7 0x158c34e84c51229) (w 0x1443e388408b07 0x160c230845f09a2 0x1a742b085630cce 0x38c34e85bf0d5e))))))) (q (q (q (q (q (q (w 0x15a2071c067006e 0x1a8433286970bd6 0x1aa4171869b088a 0xa8416945698d4a) (w 0x117c35783e90d32 0x15a434e82d71106 0xb4e34d86a50d46 0xec41f485f30d39)) (q (w 0xbac178869908be 0x20fc16988ab060a 0x1a8c071829b0d3e 0x158c3528037095e) (w 0x1ab4280869b0ac2 0xbf2071c06709ee 0xa843b242d38542 0x18642de86990ad3))) (q (q (w 0xb3426a87750c2e 0x192c1e483dc8b07 0xbf42dd86250ba6 0x1abc16686990542) (w 0xc14175829b09ca 0x20fc2c186a91156 0x38c25b845f0d3e 0x158435280370d46)) (q (w 0x140427b86ad0d36 0x5dc0b4406780ce 0x13fc2b340e384a6 0x14416f83d90b07) (w 0xfb422f881b052a 0x16ce0338491006e 0x4522ddc90707b9 0x199c219851f10ba)))) (q (q (q (w 0x4ba2f5c1ff0d46 0xdac00788a103ca 0x105c20c88ff0052 0x132c2ae84db0bd6) (w 0x13fc269805101c6 0xa6c17686671036 0xfb422f86a30b66 0x160c0338491006e)) (q (w 0x3aa033c0670922 0x1594071c0e7008e 0xdae3e8835c83cb 0x86a2d9c29d0601) (w 0xb7a2f5c21d004a 0x2244184617809e 0xfbe07f83ee8113 0x4ba0f6c0fd03d9))) (q (q (w 0x1004278412f81f2 0x13ce20084f289e3 0x7aa1f9c0ff07e5 0x3ec0b441eb81fa) (w 0x5ae07d816a82d3 0x5b20b7c0fb02dd 0x3e409a416d81f6 0x13be20084ee826b)) (q (w 0x1e320f4c0fd03d1 0x100427a46198802 0x12161ff848489eb 0x110a21fc3fd087d) (w 0xffc244444387fa 0x11061fe84408913 0x228a312c0fd0f25 0x3fc43e466787ae))))) (q (q (q (q (w 0x1dee07f887e8ef3 0x23723c6c0ff1179 0xd5445f47938a06 0xfc607f83f08f8f) (w 0x13723e8c5031185 0xa1416a43f987f2 0x3d607a815485ab 0xca20aac2870655)) (q (w 0x3dc1f54329850e 0xfae02f88b08657 0x1d1226ec0ad0f31 0x13e445047458fca) (w 0x1f9e2b087e68f33 0x52415c0ff1079 0x15ac00040158702 0x62b680008ad7))) (q (q (w 0x402041c57b0105 0x16b414641018afe 0x20e3118082851b 0x161a2b6c61f0bc1) (w 0x17ec2f1457b8c3e 0xa362fd828c8aff 0x16da2bec5d10af9 0x17442e245878ba2)) (q (w 0x15ae2e8856a8b5b 0x15da17cc5d105f1 0x169400045778b4a 0x3e607c800e8003) (w 0x3a083c107001d 0x3c400740ff81fe 0x3ee07d800e81e3 0x3a07ec0fd001d)))) (q (q (q (w 0x19bc0074105820a 0x16de340800e8b4b 0x3a2e2c689001d 0x192400745d18d0e) (w 0x178e346800e8bc3 0x3a2fdc683001d 0x1c08a400f8c52 0x2e0058114800f)) (q (w 0xcaa006c00d0229 0xfca08ac3f50512 0xfec3c6432b87f6 0xfd620087c687e7) (w 0x1fb21f5c49307d5 0x9dc3f3461f84d6 0x18a6026882a8c47 0xb4a1b5c36b0ee9))) (q (q (w 0x1c07e464985a2 0x1340b6466f8016 0x1404787d28d03 0x9740bb816c8d07) (w 0x24049868784c2 0xd843ec83028d13 0x234a346c09900aa 0xd2c269478d8692)) (q (w 0x12342b347c7899a 0x12ac0bf84868fa7 0x23c19d47e7894a 0x20ae04a833a8fdb) (w 0x5b2418c0010bcd 0x1c417483d8092 0x714420c00b001a 0x9ec13e823f0472)))))) (q (q (q (q (q (w 0x9ac2ae485d8d46 0x21fe154882e90fb 0xde2441c13d0435 0x2641b148a18552) (w 0x8ec12088409147 0x1dfc17e48b18d46 0x1d1413d477f8936 0x22fe234845e917b)) (q (w 0x1222461c34b0ab5 0x237623388d382f6 0x126a48ac77d0d49 0x15cc48cc55708d2) (w 0xd7426b85cd0d5e 0x135e21282a106d6 0x3aa48dc02101f1 0x22c417491d80b6))) (q (q (w 0x245248fc3730b4e 0x2456351829d0542 0xecc045804f105d 0x24861b985a70762) (w 0x2bc4174923865a 0x127a443c887124b 0x143c13f89278356 0x5f40e8450f8446)) (q (w 0x145a494c27f04f6 0x14442fe86150a1e 0x98c13d450f8c2a 0x714134827c9257) (w 0x24be2758556925b 0x1a0a498c475094d 0x81c2ae4683812a 0x24d610384f09267)))) (q (q (q (w 0x157249bc02306f1 0x117a49ac557126a 0xc142f9493985da 0xfb425e86a51156) (w 0xdc35686a307d2 0x21022f9c48b00ce 0x24ee0be88418d46 0x12f445582f110f1)) (q (w 0x1df249ec48b07da 0xfb4248816710fe 0xcdc01b86a31036 0x9ac45c477d80ce) (w 0x10bc273884090ff 0x57445584a510f2 0x117c23082eb05da 0x122c01b86a30c0a))) (q (q (w 0x24fe1ed85669173 0x11c424581cf0951 0xc2c48684a89283 0x23ac420490d860a) (w 0x25160e7831a9287 0x21024a3c3db00f1 0x2526138827f047e 0x127c0d5827d04e6)) (q (w 0x16024a5c309084a 0x127c0b881f30272 0x1dd421289050a2e 0x231e1a788c68b03) (w 0x9f2058c0b1025d 0x2ac1bb494d839e 0x18124a8c501129f 0x8e44204953851e))))) (q (q (q (q (w 0x140449f4955847e 0xaec15b84a4927f 0x12a416084a692af 0x1dbe248876e92b3) (w 0x136a4adc1cf0955 0x117a4aec4ff07da 0x2586248895f87da 0x258e28b81f307f1)) (q (w 0x1404272832f0995 0x14464b1851092cb 0xbf24b1c4e70999 0x2173c2e705ca) (w 0xc0417e803f0026 0xd8404081548003 0x252442e401386ba 0x2176077862b039e))) (q (q (w 0x2040aa80010b8d 0xa32040c35d06c2 0xc842e180670562 0x1a5c350835d0026) (w 0xcc403340138d56 0x21020aac6a30536 0x9ec13f82710392 0xa36077862b0f82)) (q (w 0x247a2e1c5070439 0xecc16e82d70ee2 0x171e1eb86a30762 0x247e23982d708bd) (w 0x21e449a83511245 0xb52491c3d708e2 0xfe18082fd007e 0xb5632589550519)))) (q (q (q (w 0x22823cbc48b0f2d 0xba42d548a1817e 0x16ae212849b093e 0xf5c19985011241) (w 0x5f413889429243 0x252616b81549287 0xa943b782c506dd 0xdec4a3495580ce)) (q (w 0x25a61eb856692cf 0x19c147829107a9 0x107c09e80b092d7 0x10b44ac878506ee) (w 0x248c3ee83cd054a 0x122c1eb86a30a0a 0x5dc0b440b188e2 0xecc2ae825712db))) (q (q (w 0x221e443837092df 0x1a8c4b787dd12ae 0xe9449a497187ae 0xb5c16e8971065a) (w 0x2c4433845f08c2 0x1f72058c48b08e2 0x1a8c1b785c7054a 0x218a2e3c50507ae)) (q (w 0x37445949718776 0xed2459c53b0d2a 0x1a9a4b9c0dd05ba 0x25d63558537112a) (w 0x25de29b846f0d4d 0x1dac1ae84b30ee9 0x12ce2e985d70f9e 0x173425885ed11f5))))))))) (q (q (q (q (q (q (q (q (w 0x25c4190835d06d6 0x1aa418484b307ba 0x25d435282a112ee 0x1a5441f869b0d5a) (w 0x16e2258c6ab0a76 0x7fc27840018002 0x12c61ec84b08b73 0x156442081ff11cd)) (q (w 0x25644a188eb038a 0x11c443e87dd085a 0x7c417442d8d46 0x3643fb80e901ce) (w 0x15416682fe9287 0x25d606c80ed076a 0x20ba4a1c9731285 0x3b405389778142))) (q (q (w 0xee416688ef00aa 0x14ec34a88b301b2 0x23bc3fb833c91df 0xf2c355853b0d2a) (w 0x10b435489430776 0x1a5429786af107e 0x1aac29b86a70a76 0x10b625885610ac6)) (q (w 0x76413683a904b9 0x117c1488841126a 0x22ac25481cd038e 0xc2c354862b08e2) (w 0x219c35183050612 0x24d41a5896e9157 0x23be238887908c2 0xc8426b84d506d5)))) (q (q (q (w 0x1aa425983dd12e2 0x20fc356897311de 0x1a9415088670ac6 0x10b428588ab0d36) (w 0x14dc35384b10ac2 0x14bc357853b0d2a 0x11c414f44d78d56 0x207c14fc6a905fa)) (q (w 0xeec1ee85d30966 0x142c15088ab09ae 0x158421686a510ce 0x1abc34a86a70962) (w 0x1aac297853b0a6e 0x10b641f869b0d5a 0xdc0bd828f0911 0x12441f6895f08ce))) (q (q (w 0x12ce211876e8963 0x12ca26bc4910b05 0x15cc1ae849b053a 0x13fc2e985d90f9e) (w 0x10b41ec84d68967 0x108415d84189157 0x257c1d085669287 0xfb424884cb0a9e)) (q (w 0x9bc0b643a189fe 0xbbc43e497184c2 0x3641da497985c2 0x14c4357897912f7) (w 0x25f6353853f0d2a 0x3744bfc9090769 0x1a9c29f869512fa 0xb824bec3d91156))))) (q (q (q (q (w 0x1a5406c83b91212 0x1abc4be83cd0a7e 0xf6445586a70a62 0x172e2e583e09157) (w 0x174c3e785a306bd 0x1f4c354830907ba 0x22ac190839f074e 0x1a6c27f897d0776)) (q (w 0x1dda455c42d107e 0x122c35487bd09aa 0x1ef616686a30ace 0x21e44b784b708c1) (w 0x15841d882dd08e2 0x1ddc439877e9213 0x24243548309084a 0x1a941d882cd0f7a))) (q (q (w 0x139c21d893a8eef 0x21e43cb855d12b2 0xc1418486a908e2 0x1a9c1ec87768f7b) (w 0x1a5429a853f0d5e 0x22ac43186a50542 0x1ab434d883f085a 0xd0c3ba477787b2)) (q (w 0x1f3c3b5808106ba 0xf742e985d7103e 0x1a9a439c2a10612 0x2426357853112d6) (w 0x1a36074868d01cd 0x24ee21689090eed 0x210427382710ab1 0x11c44ac81c50396)))) (q (q (q (w 0x25ae29f86a70916 0xee416682a10d19 0x1f744b5869501b2 0x21cc35486a31276) (w 0x22ac35287770776 0x20fc1cb842d095e 0x1a5c33286ad0d36 0xc4485468d87b2)) (q (w 0x154182830b0c56 0xc0c17e81550d52 0xed416682d70ad2 0x10b419c8973105e) (w 0x14c435385cd0f56 0x1abc29a869501b2 0xa84346832106ba 0x20fc34d88ab0d4a))) (q (q (w 0x122c3de403187b2 0x5542b482fd0d52 0xa841da88d1059a 0x11c430988788eef) (w 0x161c01f46138916 0x21cc08a82e70bca 0x184c35488fb0612 0x1a5c3538777075e)) (q (w 0x1eac25783970cca 0xc841ae85cd0bda 0x1662173c6a50542 0x3641da897900a2) (w 0xb9c222853f0d2a 0x10b4356803107b2 0x1a6c455883f0d1a 0x117c17a83d48063)))))) (q (q (q (q (q (w 0x1a9c24585670986 0x9f2173c6af0a62 0x217434a826f038e 0xb9c3ee864b12d6) (w 0xf74354830b0c56 0xe7c1d2887307c2 0x1f342eb80310776 0x1a34190833106ba)) (q (w 0x12bc45586a50542 0x1a5c3518397085a 0x20fc34d86ad0cca 0x5600a86a48063) (w 0x1ef430284d707d2 0x1a842458471120e 0xa3c34e86650d2e 0xf743b9851085cf))) (q (q (w 0x14cc29c83990646 0x1f342eb85ba8647 0x15b4305832306ba 0x10942d78405022a) (w 0xc2426b86a50542 0x1aac03382e70d52 0x1a9c29986af0a72 0x22e2191c69d0a7a)) (q (w 0x1a6c35682e70be6 0x1aac2a08695107e 0x1a9c29986af0a72 0xb9e018869d0a7a) (w 0x175c17e839b07b9 0xd742e687cd0f56 0x14e426b86aa8733 0xc434e853d0d4e)))) (q (q (q (w 0xe6c15086a48737 0xb9c35483090732 0x1a6c35683230642 0xb9e018869d107e) (w 0x241c1f483ed0029 0x199434b86a10c0a 0x154200ac5650d3a 0x2104092882f0682)) (q (w 0x134c4a181df03ce 0x19c2b2856307da 0x109426c885a824b 0x494352876d0542) (w 0x11a423884790d52 0x19c14787bd002a 0x22e200ac5650ac6 0x11c443c84bd12a6))) (q (q (w 0x2544b1800c824b 0xa44302833b08f2 0x1dbc48a8435051e 0xa7415086a507da) (w 0x49435483090732 0x158c2b280150642 0x1a6c35686a305ce 0x1aac2a08695107e)) (q (w 0x1a9c29986af0a72 0x56018869d0a7a 0xb9e1478291079d 0x1a9c29c86ab00ce) (w 0x54018869d0a7a 0x257c17686048647 0x24341cc434187da 0x11c41a086a50542))))) (q (q (q (q (w 0x1abc29c86ab0916 0x1a7429e86a70a66 0xd0423484b28737 0xe6415086a50922) (w 0xe6c354830907ba 0x20fc34d83230642 0x14f435385390d56 0x541dd80310d3a)) (q (w 0x122c1f888ee802b 0xc61eb86a31246 0x2252191c3d710c5 0x14dc353839b8a0a) (w 0x1ea416a83e487ab 0x11a423c849b0c0e 0x1a942128309126a 0xcb41ea86ad0d52))) (q (q (w 0x1a544b980310646 0x14dc35383d70a76 0x54355852f0d5e 0x1414154837685ab) (w 0x97c0fd81ea885b 0x207c4ba44b384c2 0xc24234849b0bfa 0x1aac1eb853b0d2a)) (q (w 0x10b43528425126a 0xcd4196882f015e 0x1aa416a837b0646 0x1a5435389730062) (w 0x14bc29d85370d5e 0x541eb86ad0d56 0xde404589248063 0x14fc35380670572)))) (q (q (q (w 0xec402786030a02 0xc419989210766 0xdba018c01507ae 0x25ac35742d592ae) (w 0xc8e29d86ab0a6a 0x18441fb828b0a21 0x4e40f9856f0bf2 0x127c3ba851702e2)) (q (w 0x17642eb85730ed6 0x4e621283dd120a 0xc2409c837b00f1 0x1f7435283230d52) (w 0x1a9c19985010742 0x14d429f86ab0d5e 0x199435086a30a76 0x1e5a03cc3bb07ae))) (q (q (w 0x2c40b8c2bf058a 0x1f7429b86a7002a 0xc4355852f0d5e 0x11a443f40b18d46) (w 0xf5435284250936 0x1aa4184852f0d5e 0xc241ee85d90ae6 0x1a8c44343238d52)) (q (w 0x207c2fe894a865b 0x36c1dc82cd0eca 0xcb414e82a7105e 0xc8c1bd85c70d4a) (w 0x14bc35783d71166 0xc8e35485370d4e 0xc8c1d3835b0f41 0x1abc3ee83cd0162))))))) (q (q (q (q (q (q (w 0xf5c35186ab0a5e 0xc403c86950776 0x2422058c6ad002a 0x5c416a43238666) (w 0xdba16ac48b08e2 0x97a196c501071a 0x154c06e866700a2 0xfbc26984cb0f12)) (q (w 0x140416a82a7054a 0x1f7419683d70666 0xccc1eb86a30646 0x1124223854a8743) (w 0x19943508139120a 0x1aa435284250612 0x1dfc22386a687ab 0x199c16682dd0a96))) (q (q (w 0xf54236882f01ba 0xa9c15286a5084a 0x150c3ee832d053a 0xe8435483090646) (w 0x2c425783330a02 0xc41dd80790d2a 0x5435686a307ae 0x183c3b585108063)) (q (w 0xef42d582f90c02 0x1e62128139077e 0x1dfc08a82cf0b51 0x2c618484251196) (w 0x1aa4184896700f1 0x255415882d50d4a 0x199434b86a100ce 0x140435386af0d3a)))) (q (q (q (w 0x122c09242cf8d56 0x1a844838138824b 0x14cc29e85390cca 0x229430d43238612) (w 0x2c4196c8fb07ee 0x4540558377053a 0xe0c17c85e50bee 0x1094191837b070a)) (q (w 0x1df414d86a505c6 0x140434b86a10d46 0x4943548309065e 0x1a9c3568015059e) (w 0x1aac29986af0a7a 0x1a742a086950a72 0x77c26643238062 0x11e442083a189ce))) (q (q (w 0xa943b78605086a 0xa3c28083ed0922 0x14e44a886aa877b 0x9821dfc37b0d3a) (w 0x12f42608465009e 0x20bc234855702ce 0xefc14e82a70162 0xef435280790706)) (q (w 0x1aa418483230562 0x1a841678337024a 0x5435686650d2e 0x14e435585410d2a) (w 0x14f435385330d5e 0x541ed80310d3a 0xcbc49e829a80f3 0x11c435180671172))))) (q (q (q (q (w 0xdec4a7412585ce 0x1a843be86a50272 0x140435386ad0cca 0xb9c35483bb0d56) (w 0x1aac35786a7024a 0x17dc08a832c8273 0xb8c05882f90bca 0xa6c21283850706)) (q (w 0x1df419786a507aa 0x1a5c35086a300ce 0x150434a85330d5a 0x1aac280853d0d4e) (w 0xb9c35483090a72 0x1aa41848139053a 0x1abc2a08695024a 0x1aac29e86a70a66))) (q (q (w 0x54018869d0a72 0x20ba018c0790776 0xf6c0184079814a 0x24c19e4015802a) (w 0x24410e4031876a 0x49627f87d28163 0xcf409cc0950d11 0x9740ba86808563)) (q (w 0xbe627f876e859f 0x9ec06588270199 0xcb60ae825e8647 0x11ac24d438584d2) (w 0xb841da4307860e 0x140c0f1821a877b 0x3340428096877f 0x5434f40858196)))) (q (q (q (w 0xc2c4ad862a802b 0x39c19088a2819b 0x22521eac3d90766 0x73c13f43f789f2) (w 0x119c17a88d2885b 0x10dc475443588be 0xb5c0bb829b1082 0x117c23084eb09da)) (q (w 0x11c424588790aba 0x16d43f544478d46 0xb94236c03f0893 0xc242b4837f0542) (w 0xa9c1bb44c3868a 0x1aa421b879689b3 0x9e2282c3050612 0x90c13f45118462))) (q (q (w 0x7c02c89768a97 0x154631580e701d2 0x4ba2b6c05501d1 0xa620c84170052) (w 0x522d5c2430a55 0xe2c26c4447888e 0xcf40f5829b017a 0x7ec04a84eb105e)) (q (w 0x113c12f82610aae 0x116e351856708b6 0x15a42de87cd07a9 0xed416684470d52) (w 0xf641fb86a50542 0x116c27d869b002a 0x23444b983b3076a 0xf641fb886701b2)))))) (q (q (q (q (q (w 0x1e41b943d5802a 0x1e61ec88b30b4e 0x3b41bb80550b65 0x11942aa825e888f) (w 0x111c05d882f02ce 0xf6403c83a5066a 0x14dc353852f0d5e 0x1e629d869501b2)) (q (w 0xee407680a10679 0x15a418082cd00aa 0x207c1ec869b0542 0x111c1c58078888f) (w 0x3642b3848b0d52 0x1a541fb88670d4a 0x14141e583d90a76 0x14bc35786a30fba))) (q (q (w 0x207c35585370d4e 0x111c150829e80f3 0x1e42b084fb0d36 0x219c35280d9103e) (w 0xf6429d869507ee 0x1a8c3ee85050796 0x14dc353852f0d5e 0x3bc2a840798d56)) (q (w 0x192c03c85d307c6 0xf541dd87dd0a0a 0x1abc34a86a701b2 0xf64297853b0a6e) (w 0x1a7435580150d46 0x10dc14d40798d3e 0xe2c1c3829a853f 0x11ec0268168870f)))) (q (q (q (w 0xf721eac45f08ce 0x23fa1e3c3c706fa 0xa6a223c4170572 0x1d9a22dc3930722) (w 0xec2282c34f05e2 0x147448c40318062 0xb5c47b451d8846 0x11e4137855c8aa3)) (q (w 0x13b4136855a8b5f 0x97c04881ea8b67 0x124443345b584b6 0x1aac29c80788b77) (w 0x171e10384f280f3 0xc1418487970d51 0x17de1c780148be7 0x15404c80cf01c9))) (q (q (w 0x111c1b38066819f 0x1dbc1f684910572 0x19c15d836e86cf 0x12c2223c33307ae) (w 0x1a2258c4311292 0x124421880370682 0x180e3ee80688bf3 0xec2305c6a3006e)) (q (w 0x1a2307c2f505de 0x11a44824611879a 0x1f7435480690612 0x1a8c21182c50856) (w 0x183c1c3461386f6 0xf92307c33307ae 0x192c303828d0f52 0x10ac35483090a3a))))) (q (q (q (q (w 0x972146c37b0a42 0xc2401f451d83c6 0x179424585870d52 0x10141f4811508be) (w 0xd742e687ab0bda 0xb5c4b086a50542 0xdc0aa832105c6 0x1a74257844500ce)) (q (w 0x186e29886a68b0f 0x1a7c21182c50b0e 0x1a6c03c853306f6 0xe4c03345878bee) (w 0xfc18884488c57 0xf741e382e50a92 0x1eac2b985d70ad2 0xc841ae85cd0f9a))) (q (q (w 0x1a5c35083090c56 0x1114299837b0d3e 0x161c1b386a50542 0x1a6c03c801509ee) (w 0xc8431542e58bee 0x11261bd835d0623 0xeec16683d90769 0x18ae1bd83dd05fa)) (q (w 0x36431583050199 0x1eac2eb85350d2a 0x122c22485cd0f9a 0x1a9415082e50d52) (w 0x1a7c00a84f706ce 0x1a6c03c85330d3a 0x202066c5870bee 0x33430d42e5878e)))) (q (q (q (w 0x17b420240cd8d5e 0xd7426685cd07d2 0xd1c19d82a1012a 0x17e403386a50642) (w 0xdec27b8423058a 0xe621e3c69b09be 0x1a94150837b0622 0x13dc1e383670be6)) (q (w 0x1e406680150d3e 0xc461cb85f70d36 0xc4434e83930c15 0xc4603c80cd002a) (w 0xd9e188853d0d4d 0xe661c3860f0c21 0x9bc1e3c0d904bd 0x7e412288410f2a))) (q (q (w 0x120c420444989be 0x1f7414d80690b66 0xd1c12283930d46 0x137c27b8449099e) (w 0x161e11e88408907 0x149429f84830d29 0x137c34f84f70c26 0x1a9c00a8079019a)) (q (w 0x120e1b3869d0622 0x60414688b10a49 0x120c1dd80690ab6 0x33426f869f09ee) (w 0x1aa2146c01500f2 0x112c034847d0eca 0xb1420287dd0536 0x1a5422485250846)))))))) (q (q (q (q (q (q (q (w 0x17343d585ed0a7e 0x1334190834706ba 0x1a941f782a10996 0x1a741cc869b051a) (w 0x137c18886a706ce 0x13dc351837b019a 0x33634f801500f2 0x2146c4f70b55)) (q (w 0x4c01f835d064a 0x174c235881f0f9e 0x1a5c1ee88e5120a 0x4e18486a70cca) (w 0x101418385a90229 0x16f440f88a50bfa 0x1354495854c8623 0x17fc12186210a4e))) (q (q (w 0xc44236846b060e 0xa84009837f06fa 0x126418484b10d4a 0x1abc25786970d42) (w 0x1a74223869b0846 0x149a009c4f70d4e 0x118c25e815d0b0e 0x19c01b891f05ae)) (q (w 0x10e421b848b02aa 0xb9201bc4f70d3a 0x207c3e787a90986 0xa8424d85fd0c0e) (w 0xc2400986a50a92 0x1a6c01b86a90962 0x1a5c3508423088e 0x1a7427b84af0cca)))) (q (q (q (w 0x14d434a85310d4e 0x334060828d0d5e 0x4e03c80150d3e 0x13dc06684df0bb9) (w 0x4e00a801300f2 0x133200ac47f0ab1 0x9e201bc4cb1056 0x78c274406784d2)) (q (w 0x3060a3843e80f3 0x22b2066c17b02d1 0xa6a0aac29109d6 0x11e42ac428d8696) (w 0x1f74497829a85cb 0xc46046825c860f 0xf821b3c20704b9 0x8c413d437d8ee6))) (q (q (w 0xe6617688a886ff 0x9ec13e81c30e89 0x36c1dc444784d6 0xcdc1b944498672) (w 0x5c4463829a8897 0x81c13d417188e2 0x11b621788ea88d7 0xf92241c1e704c1)) (q (w 0xf9224dc49b119a 0x1bc01d44b18702 0x161e1a3833e8987 0x24d22d4c61d07c9) (w 0x4ba23ec29508fa 0xa5424245dd827a 0x7d60fa85128be7 0xf4c2fbc8cd093d))))) (q (q (q (q (w 0x2cc07345f98626 0x4e00986988bff 0x1562303c4e70ab5 0x80c13d460b89ce) (w 0x18460bf85588c1f 0x86c10f80b303d9 0x186e27e852a8c27 0x1876012808f01f1)) (q (w 0x58c0d3812b07dd 0x4042bd80f48c57 0x4061e1864c81eb 0x1ae22bdc53d0d81) (w 0x14d429986b101b2 0x19960b182608c97 0x69a344c3ed08cd 0x3bc35d468d837a))) (q (q (w 0x98234cc64d0d2b 0x14d4358469d82ce 0x1a8e06c83b88d43 0x982352c563100d) (w 0x19aa353c25f03f6 0x1aa635e800d0016 0x18b2356c6bd0ee1 0x65c2ee46af8616)) (q (w 0x1c35441978042 0x1aa61ec86b88bbb 0x132a3b3c1bf0955 0x6923b6c351068e) (w 0xd1c19d476f836e 0xed404983b08ee7 0x1df608f84188eef 0x1dfe074805d0c59)))) (q (q (q (w 0x142a3d0c3470fd9 0xb7a3dec3ef09a2 0x1f4e233846105de 0x208417f47eb8ac2) (w 0x177635e85dc8fdb 0x724413c23f04fd 0x20fe11c827a9057 0x4d2420c1e704b9)) (q (w 0x1dac3ba485b8282 0x24142eb854510bb 0x2372439c42507ba 0xa6a43fc95f07da) (w 0x138c2664887858a 0x47c0d148a383be 0x97c048825a9157 0x1ad402e86ae9163))) (q (q (w 0xc2435a46938d26 0x8e411f85dc8d5f 0x22e62b0880c9167 0xd2e25c834b09e1) (w 0x7aa25cc7dd0765 0x11a424e48c783fe 0x23400f80fc9197 0x4240db8834919b)) (q (w 0x164e2c9818c91a7 0x207246ec2eb0635 0x2ec07548eb816a 0x161e2c3837691df) (w 0x7a247bc08d01f9 0x23ee26984cb03fe 0xdcc157c2b9055d 0xccc269490586f2)))))) (q (q (q (q (q (w 0x132c0ff84d2920f 0x7a426949098666 0x12ca485c3331212 0x4a410f490d82c2) (w 0x3ec07c81a8922b 0x2486212872a9233 0x117a42fc0d710bd 0xa6a066c467019a)) (q (w 0xbd41e74923854a 0x18ba492c55b0ab2 0x11a4231492b8362 0x24d641c8742925f) (w 0x24ee16282bb06ed 0xde41b98023055d 0xed417a8464855f 0x8c210493d85ae))) (q (q (w 0xc3437c49498042 0x253e4b8825c9297 0x176c19e83490769 0x86c05c88f692a3) (w 0xd2419e4953843e 0xf2c46184b892ab 0x29c33c48c38522 0x137c47c49578142)) (q (w 0x44c443852492b7 0x7a2443c1e90c4a 0xbb40fd846504a6 0x257e23b85570ab2) (w 0x15641d2825308c9 0x155444545578aae 0x119c2b283b49117 0x113c1d5856692cf)))) (q (q (q (w 0x156c12a8966889f 0xe7c2ad488b9116 0x222c22882530ace 0x14943128557089e) (w 0xa6c1c382c5006e 0x1334265809512be 0x155e27b876d09be 0x7a4445c26b0ab1)) (q (w 0x2542ab811307fe 0x137c27b84cd0996 0x11e413785588aaf 0x18940fc83fd0cde) (w 0x155c29388d70a46 0x137c26684cb012a 0xbbc233455789ee 0x94c13c495f88c2))) (q (q (w 0x42c0f481470a42 0x132c04a82c5087e 0x126a4b3c4f7099a 0xe3c01b449b8612) (w 0xa6c4af8565127a 0xff427b876d058a 0x25ac12a827892d7 0x133404a810b03d2)) (q (w 0x259c290843f028e 0x259e27b84cb058a 0x13dc4b382430a49 0xe14120866e92cf) (w 0xf6401b496b83f2 0x1db426584d706ca 0x14924b3c96709ee 0x10f441d896f8286))))) (q (q (q (q (w 0x5741ff866f0536 0x221c22f84671146 0xd9401b891f0756 0x1db44b3846f0916) (w 0x13dc26684cb012a 0x122c23a846086cb 0x185e30b825e8757 0xcc4230818108ce)) (q (w 0x19bc0ae895f0536 0x149c31288d703f2 0x148c1fe84cd012a 0x20ee27b84cb06ca) (w 0x113e265844f006d 0xa4422783330c2d 0x119c23081811076 0x19bc312815d12be))) (q (q (w 0xff446b852703f2 0x132c04a83650a46 0x3f2227c4f7099a 0x60412f80d50176) (w 0x9a40c2483b8c4a 0x1244456893b1076 0x19bc312815d0756 0x25446b852703f2)) (q (w 0x148c1fe84cd0996 0x113c2b284f706ca 0x5f430b8464830b 0xb7a30bc15d02fe) (w 0x6140c18465008a 0x22b414783330c2e 0x5741d5844f0922 0x149c0fc866f0c4a)))) (q (q (q (w 0x1334265809511ae 0xd9427b852307fa 0xff41d7896a8307 0xf1a0c2c0950c4a) (w 0xdc0c284650302 0x124445682910306 0x19bc0ae83ab089e 0x148c31281f907fa)) (q (w 0x2541b2852711ae 0x60e27b84cd0996 0x15a40c2c8230b79 0x1c2e243658542) (w 0x1a227c7410016 0x113a30bc1b90366 0x19b2411c1b90366 0x20ee36a800b000e))) (q (q (w 0x221e053806101d5 0x68a451c0d30fe9 0x2c00380fb01f2 0x68c023891a92cf) (w 0x3441d491b834a 0x100414c80369077 0x25c60b080fa92d7 0x246a4b9c0d504bd)) (q (w 0x344b349759162 0x25d64ba825e92cf 0x25de1d38349067d 0x25e62ac835509e1) (w 0x1f1c30c497d8aba 0x123c0d14619899a 0x12ac17984869303 0x18408342f3894e))))))) (q (q (q (q (q (w 0xdf428a498380be 0x261604a83b886fb 0x96a4c3c3ed0831 0x4fc0d149898402) (w 0x25e42d7498b8286 0x16d24bcc26f08f2 0xd2419d498d84de 0x227644e84f0931f)) (q (w 0x234a4c8c0910441 0x264e23f88d3891e 0x5644cac47908c1 0x224412f49978926) (w 0x7e44c4499982ae 0x50c09f81a09313 0x13be44e84ee9337 0x227618583130e01))) (q (q (w 0xf061e083c30cc5 0x1b4c06a80d10f6d 0x228645082ae933b 0x3ec110802101d5) (w 0xf6c02680d104b2 0xbfa4cfc0a90a12 0x11c425349a1903e 0x269628085669347)) (q (w 0x215a482c3371209 0x3b242bc3db01a2 0x3b61ed80bb00c2 0x364076884f01f5) (w 0x3b60b1816107b6 0x2282427c4930fa5 0x36440480230b0e 0x124420f458781aa)))) (q (q (q (w 0x19541e4872c9143 0x12412f43c18782 0xfba4d3c0d501d2 0x9724d4c48b091a) (w 0x1562466c0e9119a 0x122c24449ab89be 0x12449e886f08ca 0x269c466493d8096)) (q (w 0x39605080e4919b 0xcc06588510185 0x99c13d4851814e 0x121617a8484935b) (w 0x26be2ad855902c6 0x96a4d8c2031312 0x51406149b384da 0x39606880e4936b))) (q (q (w 0x213a4dbc0fd04c1 0x124c2fa484f82c6 0x1ef627f87bc8beb 0x9a4133898b12cd) (w 0xf6444288429373 0xf041e248858012 0x26ee120827e878b 0x133c0b184ff07dd)) (q (w 0x210404988b109a2 0x1564242855a9083 0x123c0b182f2890b 0x26c413d49bd9302) (w 0xe9c4c749b184ce 0x13342688501137f 0x7c01281a69383 0x86c47b85651387))))) (q (q (w 0xf3a4e2c563043e 0x271e1aa82f10fba 0xc624e4c1590755 0x272e2928527058a) (w 0x13cc1a88291084d 0xa3c18f44279396 0xc241f1431d863a 0x69c024816e863f)) (w 0x50c09f81091316 0x13ce25f886682df 0x1f661ae87d905f9 0x4e6c26b04f1))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6775144348107096136484854834585618),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1425454),(10,1139544862318100653),(20,609138438975003871658447847592),(24,73148203431966121018425546),(27,74357941011906633402073300),(31,827043686533867342118183862342),(33,74357424408491479600349384),(51,102816686669997),(52,1139547611231781084),(57,13577312604388730871887),(59,14899331095),(60,609139950058293232176796647592),(64,3813882065134267505692918882532686877061300258),(65,126033542186047456325828627),(66,972894080094077064),(68,14228545685),(77,8966176068551893532811),(78,13208413754460270772294),(81,1107988325019869331),(88,9076626847212252610707),(96,1080992019110232241),(102,71939757254709658328088714),(103,1812127759),(113,14899396747),(114,12550561934),(118,986406528444915883),(120,80273610948643),(122,2150183023526277184971203076702218),(124,91819019944070),(125,94018043199622),(126,98416089710726),(127,124804368777350),(128,819708464737247286),(129,92918531571846),(130,95117554827398),(131,99515601338502),(138,194621209395299),(144,136905507061982),(146,133606837903582),(151,819750800968704134),(152,1035927981531660455),(153,1035923583082487942),(154,1035927981128999046),(156,1053958323832209555),(170,626472924587552504399890415829),(180,837765199746654346),(181,1053944579064430763),(182,1053937981860438154),(183,8781704123665549222057),(184,9335137998015148269772),(185,18112759891526742782501742838389424141),(193,9187577560622870315190),(194,1508763056686546982),(203,100067437764751),(237,9076626847213997441171),(242,16040247435),(244,837769598330101906),(245,1089971177462849682),(246,1089973376486105234),(250,13872496536163193389109),(326,1103507267192979656),(335,9187564044325960188108),(343,74357424408490929508499599),(344,73148646126798443791212718),(346,34155733486843123370377286),(359,70729097265498520244568235),(361,12322888959833724805194),(362,626472017708697830293858042057),(370,1139544861915447469),(371,14832845001),(377,76171219038350535755694252),(380,1094503917638443206),(387,76473745632148873740386504),(392,846779544618852499),(396,8855486620552901755047),(398,16107839632),(399,12987016787981905813536),(401,121510531891336),(403,16510730459),(404,12470512453668972429395),(405,16242262243),(406,1058449279075852442),(416,73451025254746528289628378),(421,1117028513717313716),(427,121508115734677),(428,2941263),(434,279805884750272098667825020966),(435,1103484725191131290),(437,299616552525258930575983132742),(438,9113677978941969875086),(446,36574286124867380446691360),(447,16711647415),(450,129205167038618),(451,1121521666105204940),(460,1026942225639629000),(461,129208120230103),(464,9335160520411197169845),(469,1085496717980573866),(478,70730351792736861997449354),(479,1094477526137757862),(480,138553095626845),(482,16913219677),(483,120409141239978),(488,16913244378),(489,12987016787981636993041),(490,589330491430595040619483480219),(499,2454451367624149555046293497446417),(501,129204361674891),(503,15705358563),(504,135804988711127),(505,16040878255),(506,136355885326525),(507,136904970133726),(508,13724936101522781667380),(531,41875732796355807458372374231394975911),(532,128105722544297),(534,16174743697),(538,76171182144862937690120394),(543,1080992019110232232),(544,1117020816129196200),(545,1117024664621220008),(547,139100771459196),(548,8966117539350199099539),(549,74357904023837396048199827),(551,8929034874177625145458),(557,136904500256972),(565,16443179189),(566,1085498367919579305),(567,135256105378014),(574,9335169527061703000269),(577,1094477525197996179),(578,9335151511563211866284),(579,1135037413930401964),(580,1135039063399170220),(589,34156139369260888915304480),(600,12987052816778589241376),(601,8929066404872709161106),(604,76472970805842434749694106),(609,7379494858986439647366),(619,133606435250398),(620,74357129233564151787470983),(621,623996742277540349892034724050),(622,135252212523143),(628,74357424237336549335089320),(631,9150688575525389566132),(632,1117027414004367540),(633,134705611301043),(634,1135043461982617780),(642,125359158403281),(647,15200662114420969373776),(648,136901815623856),(654,1094478076094898330),(677,2039984),(680,9335124487216131956941),(683,9335174031210683580598),(692,100949475365906288218857546),(693,14942159955973048975366),(694,14899429391),(695,15089887040847405711394),(696,1896113853172211750),(697,3481969),(698,3547451),(699,3350793),(700,3514641),(701,128655075008566),(702,3318039),(703,3285347),(704,281390219126316311108330459184358956596295704282497058),(705,133606636576990),(706,133606636503223),(707,40878669763220610901454318233183207567),(708,3383599),(711,3481903),(713,34155991687194967395319822),(714,3383607),(716,139100771664026),(719,3547447),(720,3416379),(721,14899429399),(722,80273610948675),(723,9076798002144061571207),(724,36574286156395326617550880),(725,136905708339416),(726,3318099),(727,1139539913106481325),(728,15052993570294320398402),(729,1139547609687875765),(730,8929070911221921120426),(731,1035908187906162790),(732,1117027414004367539),(733,133056947904739),(735,1139544861982810325),(736,3514703),(737,1040432681274720406),(738,1089951383434608754),(739,1135041812513849533),(740,1121531563521777848),(741,29319845722928921511723030),(743,3514711),(744,1080944184179867760),(749,8191340772507713495179),(750,819754099772031030),(752,80273610948636),(753,1116972981198831736),(756,2941281),(757,1107986675685277831),(758,3481959),(761,1080994218402029740),(762,1058448728514674830),(763,1589832797848731696),(764,34155991763778151360233489),(765,1053922586415644778),(767,122058072866963),(769,76473745663678469782593736),(770,8781713157805590659276),(771,1139544311153000629),(773,1139544312226742453),(775,16443211957),(776,1139544858761240749),(777,74357866968202067710476454),(779,1026919682966675591),(780,76171477328801312108126386),(781,1121523865061097655),(782,116009685147786),(783,139100771786924),(784,3416445),(785,8818570591864337342639),(786,837771247731761298),(788,73148793799839022436278411),(789,589328072139979154378181427335),(804,100949254004974105169363023),(805,100065961025590),(811,1071985917487980717),(818,1058448728716075162),(819,1094495120404332698),(821,819735405792378934),(822,837749804301860922),(823,8412526043962317013138),(824,80273610948686),(826,963869287847886934),(828,981864992377716826),(829,810740300225708078),(830,125903880405126),(832,1053937981860438171),(833,9076834028190153687187),(835,8633918497494601515146),(836,8966189605742276329642),(838,1071952929722867854),(840,1135006073687965820),(841,6715258910908740976686),(842,819684821210210321),(844,100059182276625),(846,1058448728715903115),(848,102266796220470),(849,999919527894007995),(850,1112509517034340494),(851,102816485294234),(852,122607761047606),(854,977399330331082806),(855,819717261098623030),(930,102816753746044),(946,12322934001327489499206),(947,1085498367650955439),(948,3383655),(949,3449209),(950,1108019114164297941),(951,8892402596458196713614),(952,125358889951436),(953,981904030141407378),(954,13872496542763753201752),(955,999920078253801619),(956,136905775415523),(957,135804988711095),(958,74357719601440902301999273),(959,8191174120076824985616),(960,584376615431939793531317059724),(961,1108019111345447059),(962,74357350621514634268033159),(963,15705260218),(964,1094477525801844870),(965,999917327058419854),(966,1108019114164330709),(967,3023207),(968,71939794188715908004135051),(969,1094498968359362743),(970,139104596893867),(971,1139543212648366288),(972,9187550532427432263849),(973,130857387671767),(974,14899929230),(975,14899929242),(976,981904030141407383),(977,963850593868234838),(978,1761434),(979,6715272446999947296814),(980,3514721),(981,3481935),(982,16174743721),(983,2744623),(984,3449143),(985,138553096355898),(986,1134987379708313724),(987,80273610948704),(988,1135011022429913265),(989,138550948855988),(990,5030649197838462411066895628681394),(991,15906341037),(992,16980345005),(993,8966117539351138853062),(994,7822338331537795268742),(995,1108019114164265138),(996,968375087236792470),(997,16980418780),(998,3449175),(999,3383639),(1000,1094477526070509718),(1001,8781708649257623699594),(1002,12282134664),(1003,3547439),(1004,26599578134329822517215302),(1005,16979976365),(1006,1139536064883155144),(1007,1117010367546597430),(1008,2892119),(1009,7896057741189812011054),(1010,103916399698044),(1011,76171219038350535755956428),(1012,1135006074023149614),(1013,9113750042584395628682),(1014,1589814654229102606),(1015,16980418748),(1016,16980517037),(1017,122057535996043),(1018,14899429523),(1019,14899699859),(1020,1139547611231617208),(1021,102816686686381),(1022,1108019114365698226),(1023,135256239546546),(1024,139100771729562),(1025,16980074680),(1026,1589797059895279630),(1027,999919526350078094),(1028,7932924192900087103622),(1029,102814740168794),(1030,8781708627814328426662),(1031,999895334879674507),(1032,999901933358727307),(1033,8781713157803979792559),(1034,1107986125593845926),(1035,132503769120943),(1036,9335174032860487893170),(1037,1094504467595583658),(1038,122060488753299),(1039,3383631),(1040,2892111),(1041,8929034876926873976946),(1042,1139547611231748312),(1043,1441961),(1044,121508719665298),(1045,1384593),(1046,13208413754460270542886),(1047,783706608773414958),(1048,13097485548602093813766),(1049,135256239546578),(1050,614091106047893552814687125672),(1051,102816619602090),(1052,136905708314808),(1053,8412553066109837049914),(1054,1053937981860438159),(1055,1540277),(1056,73753440960891748728823955),(1057,8634076146023963771018),(1058,8486484108106875133991),(1059,8486484158686758821927),(1060,135797337276502),(1061,102816753819802),(1062,842258352066740240),(1063,8670987648018593210506),(1064,828761298825265287),(1065,842274295455563912),(1066,977373487780929670),(1067,14429937811),(1068,135797337145398),(1069,1049465169229701254),(1070,15532703509397612847192),(1071,120406926213216),(1072,138553297887436),(1073,999920078253867195),(1074,13208332681418425950255),(1075,16242229475),(1076,1071985919098314891),(1077,1121531563521802423),(1078,8892402629995381784720),(1079,1071985919098216587),(1080,9335137999664885547178),(1081,309521583996816496009782427728),(1082,134705007247564),(1083,9113750021141100355726),(1084,1139544862318485724),(1085,14899568779),(1086,139104060407995),(1087,623995230898882388571541045450),(1088,76472970805842434749710536),(1089,9076626847213796335785),(1090,128657558552723),(1091,14899601543),(1092,1139531664621740211),(1093,139104597409979),(1094,8191345281055680061587),(1095,139104060407989),(1096,1071960626908471438),(1097,8781438402490367533198),(1098,135255702692062),(1099,103366375375017),(1100,8892402629997193986249),(1101,120409074057386),(1102,131947905556497),(1103,139104597278907),(1104,9076856557736384053414),(1105,14899962003),(1106,3449191),(1107,9076798001593969860743),(1108,1026942225639637192),(1109,8781690607368437842089),(1110,616568497505117774933978185928),(1111,9187586552975295127721),(1112,103366643761299),(1113,101717040791606),(1114,1482928),(1115,131953543463056),(1116,9113750021141100355750),(1117,12349513907),(1118,103366643777660),(1119,1071985919098699885),(1120,131404257419407),(1121,76472970805842434950922394),(1122,1094477526070542490),(1123,1103514961828012178),(1124,119311374540934),(1125,1657454962584191024),(1126,999902483919880343),(1127,8966117539351138853014),(1128,9335110969269954388122),(1129,74962293209726508034547885),(1130,74357904041855093361516698),(1131,1121531563521802409),(1132,9076798001593970139286),(1133,999919527894032538),(1134,114912589840528),(1135,614091105974102072920221810888),(1136,1139544860908822701),(1137,8634076146574324023500),(1138,29319845722928921377816598),(1139,120409141239986),(1140,71032767724088456044306610),(1141,122060489285779),(1142,1508759207657799760),(1143,122060220252295),(1144,29319698144468883111936022),(1145,1121530463204991160),(1146,134702725243050),(1147,98416425255046),(1148,9076897096180008706231),(1149,74357904041848494076903570),(1150,84672462856331),(1151,74357719601440902302318792),(1152,1589814654229102662),(1153,29319698112943136233275424),(1154,609139950058450875203970031750),(1155,9076892583234062966962),(1156,9076892583234062966965),(1157,609139949910863411817827713170),(1158,73146911988719982226849931),(1159,14899429511),(1160,15637807273),(1161,122060287410311),(1162,9076838516946374090902),(1163,9187586567821520724149),(1164,8781438389294415822982),(1165,8781442908838840983698),(1166,122055858200711),(1167,8892402629447102718157),(1168,9150566907408158613594),(1169,8523422700980582056135),(1170,1139544860774793404),(1171,1657421977235554384),(1172,1080965077316993168),(1173,6862837375892594237487),(1174,16174768301),(1175,1071985917487825005),(1176,8892402629447505019053),(1177,1139545411738632373),(1178,135255299653752),(1179,74357129229057799958421639),(1180,8781713157805590683853),(1181,9076847545038497456278),(1182,5111749120251185224542072054341771),(1183,16309403863),(1184,1139543212648169617),(1185,9076870067985174831270),(1186,1085482422853238961),(1187,135254427492562),(1188,9076870067985174356103),(1189,62128850083857),(1190,16174776465),(1191,76473192009122789901680778),(1192,4908892835657731691631724427624587),(1193,1107986675685179530),(1194,1089992620221554834),(1195,119856901996634),(1196,1085498367919333552),(1197,76473745677193116820922551),(1198,623996742166823858302160109778),(1199,1071985919098724522),(1200,1094504467595583690),(1201,9335160520411197120690),(1202,1139544311555875029),(1203,71939498793112749145948328),(1204,135255903920343),(1205,9076892584883800195286),(1206,851282595832750218),(1207,9187586568371679142057),(1208,842269349062525062),(1209,103366643761291),(1210,8781496958631842013354),(1211,1089992620019769490),(1212,76473708765686170228523181),(1213,999920078253801659),(1214,9335169527061367193780),(1215,999920078253408395),(1216,1085464278964977830),(1217,99517547561103),(1218,8191340768108123209875),(1219,74357904095905436588105894),(1220,102816753819818),(1221,1071958427885191337),(1222,76473487157030168680571050),(1223,995415378779332754),(1224,9076622334266776404115),(1225,76473708761179824573505709),(1226,9335124487216131580074),(1227,1139539913509036205),(1228,8781492448434943377550),(1229,833262149740863630),(1230,85221144526906),(1231,968376736504176795),(1232,1860030631871332366),(1233,9335137999664885596336),(1234,133606636503255),(1235,122058408681611),(1236,16175194339),(1237,1139547611231781052),(1238,12550865077),(1239,626471413208682846405227020459),(1240,9335133468024087371948),(1241,1139513522210095274),(1242,828759649557856404),(1243,6899847980176219652230),(1244,589328374445270579424108339370),(1245,16711549097),(1246,623994626140594960057253593254),(1247,995413179554291858),(1248,73753441132047226266411154),(1249,1071953480082710663),(1250,67404403669590202182320266),(1251,9335156008564897226952),(1252,1085496717980590253),(1253,616568497505117774933977923751),(1254,139100771778736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2571229,get4 s2571229 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2571229 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0609f813d0501 0x24ce238893310f1 0x157244cc48d1131 0x11024e3c559138e) (w 0x273e25484ad091a 0x2746276826d0ab1 0x186a4e9c2411399 0x11c42ac461b846a)) (q (w 0x275e18b829a93ab 0x14840a582c50885 0x276621984188a43 0x97a3d7c7af0319) (w 0x8b413f49db84d2 0x17fa4efc1b913bb 0x3e24c8c0b31322 0x1d5a4f0c0d301ae))) (q (q (w 0x20243d149e385a2 0xdbc15d80429013 0x6cc139827893cb 0x27a602481a293cf) (w 0x1e424f5c4930acd 0x27a40d3479182ca 0x51c0a081a693d3 0x27be21c82f293db)) (q (w 0x160a483c501120d 0x1abc36149f1892a 0x70c0e485dc8d5f 0x1de61fd877893e7) (w 0xfc23bdc3fb0ef5 0xda43d043f187f6 0x1e86049897686d3 0x1f0a18cc3fd0631)))) (q (q (q (w 0x122c48f47c387ae 0x204e2498812923f 0x22ca3c5c3db0f15 0x13dc40c48b3845e) (w 0x11b6246846c9033 0x24222dfc4e50b7d 0xf6c47549098a02 0x256e281895a91d7)) (q (w 0x22aa337c00d0cdd 0x13f443548ab892a 0x25de053891c90d7 0x264a451c3d91145) (w 0x122c4d149938222 0x18a61fd86289347 0x1e2474c3d911d1 0x140448540798a06))) (q (q (w 0x25e608789789217 0x136a3c8c4930f21 0xa640aa44db9066 0x230e14c88c282ab) (w 0x272a4d8c10f1361 0x42c42849cb9072 0x2216069888490a3 0x18aa4f7c10913dd)) (q (w 0x11c49e462b87e6 0x1e0e2818782927b 0x21fa420c1e71081 0x444469487f8922) (w 0x2436004890c91a7 0xd02428c00510a1 0x15c18043418922 0x16e24fac2a10616))))) (q (q (q (q (w 0x1b5441d44bb8976 0x1f1c27a84cc8b73 0x24de00f89369077 0x191a4fbc4250a1d) (w 0x19424fcc7070616 0x9e2313c6270616 0x27f64b389fb8452 0x1022243c28f090d)) (q (w 0x2cc0ed49ff8542 0x28060fd821c83b7 0x280e14b83ff0c09 0x28160f680050265) (w 0x281e1fe83ff094d 0x282638382a10e9d 0x42c0fd85c30265 0x4a408d88348b87))) (q (q (w 0x121c2204a0b891e 0x13f409489ca890f 0x110a506c4fd043e 0x3ea4a1c4191286) (w 0x76c0064a0f8166 0x1d3c212876283b7 0x2cc05885fe9423 0x117c02881689427)) (q (w 0x2a410f4a1588c2 0x3e250cc13d142f 0x18e250dc953024e 0x81c292494b9296) (w 0x24562838914943b 0x287e230895f0911 0x2c48cc00d1231 0x28860d981b90c2e)))) (q (q (q (w 0x1c005800d0bc5 0x2cc0584a238e86 0x2ce2b988ca8163 0x17c465c0d701d1) (w 0x289e06b8036944b 0x259a514c1591301 0x972515c26904ce 0x43c41b8a2d8d02)) (q (w 0x11c443e4a2f84ce 0x225e0e588969463 0xfba30cc1e30c31 0x52519c83b0246) (w 0xefa00ac47f09de 0x25d223fc079027a 0x3407f4a3582ae 0x28de1fd80070016))) (q (q (w 0x3e251cc1d90cdd 0x6cc0334a3b801a 0x20dc0c8827880cf 0x6e413c4a3d84ce) (w 0x972520c241147f 0x25d24c2c0db130a 0x132a521c1630926 0x169a522c5010666)) (q (w 0x133a523c5010666 0xb742ed4a498a06 0x292e0e081a48bb7 0x16ee23185bb08c9) (w 0x29360e181c91471 0x872527c1e304b5 0x29460f183bf004a 0xdcc1bc82b91151)))))) (q (q (q (q (q (w 0x57452789788573 0x17cc278497984d2 0x149a278c48512fa 0x87a2f9c4eb069e) (w 0x119a529c021003e 0x5fc4be4a558926 0x5fc2304a5789e2 0x121c1794a59943e)) (q (w 0x296e0dc88aa890f 0x25a252ec0db1235 0xa8404049698a02 0x296e0b18a5a8103) (w 0x28da52fc24111e5 0x28da530c9891316 0x23ce4798a5f0476 0x8ae1158235146d))) (q (q (w 0x23e211ac26d04b9 0x144333436786ce 0x23842ad4a5f809a 0x2c00385fa91c3) (w 0x3ea531c73d001a 0x20ea532c00d000e 0x299e118822d146e 0x3400580070ce1)) (q (w 0x1fb41ef4a698df6 0x16e2168c05705a2 0x113c13583df8a76 0x28dc33788190fdb) (w 0x9cc2868935001a 0x1292535c27b04e2 0xff41ff8a07128a 0x1fb24a2c293052e)))) (q (q (q (w 0x9cc1388a6b09ee 0x228c1e747ed84f6 0x3414b82990f96 0x9ec13882730fda) (w 0x13dc26f85248fdb 0x1b341e182d094d7 0x193c36986d10c5e 0xc5414d42d18db2)) (q (w 0x1fb40e589ba94db 0x9ac12d47ed8486 0x21c6245887094df 0x1c0a538ca0712cd) (w 0x14dc36c4a7380ae 0x1c3db4a758a76 0x3a53bc00b001a 0x3a53cc5e101de))) (q (q (w 0x1cbc53b4a7b8016 0x3400385b694ef 0x9ea39dc73b0016 0x342274a7d84e2) (w 0x1b3418582d0889f 0xb46327862f01de 0xccc46d82b90765 0xb143e14a7f87ae)) (q (w 0xafc3e14a818576 0x10344f24a83856e 0xa6c1cc878d0f86 0x236c28086671502) (w 0x103619983d70766 0xdca40ac5031029 0x5744ca4a8191ee 0x2a160ae8a4e932b))))) (q (q (q (q (w 0x1fe03f81d70425 0x3ea543c2310435 0x11aa052c0a5015e 0xff4291446b8406) (w 0x6f413e4a898802 0x96c10a81a29517 0x9a40ad8a4e842b 0x29260f18a48951b)) (q (w 0x2a3e1f9845902d9 0x9f2525c05d1495 0xa841804a918386 0x2a560b189749527) (w 0x194a466c8cd01cd 0x6044ba4a978792 0x2a6e03986f49533 0x2a7620c89ed1285))) (q (q (w 0x89611382250add 0x1c22113c05d01d1 0x11741dc456f8a66 0xce426784d10ac6) (w 0x276608f89d8953f 0x2a860dd81b70ce9 0x2a8e26987c70675 0x149a552c23f0ce9)) (q (w 0x2aa62718aa78476 0x1c2a555c1bf0e29 0x2ab631a865301de 0x19d2557c5350d9d) (w 0x9ec0dc81b303f2 0x10bc4d14ab184fa 0x30c00d88549567 0x21561008205018e)))) (q (q (q (w 0x216a55ac9590fb9 0x10e4296485b8042 0x137c2ad4ab7848a 0x123c4d1816e9573) (w 0x2aee13f816f8296 0x22d413988270ce9 0x2afe29d8716957b 0x20fa55ecabd04f9)) (q (w 0x6cc33a8ac184e2 0x2abc38d8abd0372 0x2b1613986749587 0x1c4c38b84791355) (w 0x101a563c53f0a76 0x29c3d14ac9822a 0x3ac074808b01ae 0x2abc38d4acb87b2))) (q (q (w 0x2b3602a818c955f 0xfb42ab4acf8356 0x2b161388ac495a3 0x12a44ac85bf14d9) (w 0x1c5431a84710916 0x6ac38781af035a 0x63c02a8aca835f 0x268a569c11914db)) (q (w 0x108c21287150396 0x45400b883095ab 0x182a418c4070812 0x1c54562867508e2) (w 0xfe2305c42515aa 0x4541c1857f0c1a 0xfe620385130a2e 0x182c38a81c51345))))))) (q (q (q (q (q (q (w 0xfe22bfc423084a 0x2b4a305c76b114a 0x1c642a1860b0b1a 0x1bd20eac1d50232) (w 0x21443d142a38546 0xf413d88a3158a 0x4542f282a30ad6 0x163445284070812)) (q (w 0x46433986e514da 0x9340ea822303ae 0x1c2438987170afe 0x1c2c29f853b0a82) (w 0x1b3c561869b155e 0x2af201ec6b70e32 0x119a0eac1890356 0xf642b080e7075e))) (q (q (w 0x1f40f484d1099a 0x19cc37280991062 0x101c1f487170e26 0x2b0c34d86b70232) (w 0xa8c041856a80fb 0x53c0a9824f00fa 0x17942d6832903aa 0x13541c181ef03ee)) (q (w 0x144c28b83f9022a 0x17b430a84070812 0x166c2cb85950b1e 0x150c33986e5041a) (w 0x4642a087090e16 0x15fc561869b0d6e 0x14fc389853b0e2e 0xf455787190d9e)))) (q (q (q (w 0x84c067825080fb 0x101c2f8859f0aea 0x6bc11285e7022a 0x19cc386818f0312) (w 0x20e08c87170e26 0x4542f2857d013d 0x101c204807f002e 0x1ec445282510426)) (q (w 0x20c2c5858d0b42 0x2b3c13f40178232 0x101c2f887d71596 0x54411285e7022a) (w 0xf403e8223002e 0x19cc38681190afe 0x2abc561869b0d6e 0x1c2429f87130e32))) (q (q (w 0x1b3c29d87170a82 0x21242488326802f 0x14ec00b803d8e22 0x14fc38985410e12) (w 0x10cc47940178d9e 0x1fe3ee855a80fb 0x9045628ac70ce9 0x17f454d40838476)) (q (w 0x101c301876908d2 0x1fe45358423058a 0xfa438881190106 0x1c2438b855715a2) (w 0x14fc2a0853b0e26 0x1c3c00b87ed0e2a 0x2b0c34d86b70d9e 0x2b2200bc70b155e))))) (q (q (q (q (w 0x27e25784450afe 0x194a067c09503d1 0x7d41fc411584ca 0x166c2ca85ed0c2a) (w 0x1f5c5364151841a 0x8942f3809f0be2 0x4642bf811502a2 0x150c35b86730e1a)) (q (w 0x1a6c01e87170e26 0x9243858aaf1586 0x14fc38980170496 0x1b3c29d85410e12) (w 0x29ac16287dc807b 0x20c55c809f8ff2 0x1c2438b803d0e32 0x5c13185410a76))) (q (q (w 0x5e55786cf0e1e 0xf6238848b0951 0x20e26880931381 0x118a08ac4fd122d) (w 0xa7a0a8c17502fe 0x54e25484ab0902 0x54c0d7c31513ad 0x27a44e188f682a7)) (q (w 0x75609489150436 0x5ba0ebc2010ab1 0x282c4c0416f8376 0x75e10181d683df) (w 0x3020fac9e91389 0x3063fc8a6b058a 0xfb40fbc1dd12c5 0xc5c44c42258a0e)))) (q (q (q (w 0x7de28181f68493 0x92e0fd82010435 0x7ec08588550431 0x10ac0df84e8849f) (w 0x1c92128c4fd0462 0x1ca2132c5310a66 0x55c179429f8a5e 0x2c07c82208547)) (q (w 0x158c51c800d000e 0xe041858704862b 0xd8a194c3e107c6 0x118a1c1c283050e) (w 0x14cc14f43f988f6 0x14c42978752853f 0x120615088648813 0x145e26084c90305))) (q (q (w 0xca41f083810c89 0x198431384b08653 0x1d8c4fc84b08ad7 0xca6194856b0792) (w 0x227431983090c81 0x1cb429c87608ad7 0x14c4399429f853e 0x15f644981a88aeb)) (q (w 0x6922bfc1cd0955 0xeaa0dac157036a 0x158c2f543ab82ba 0x163e0058a648b17) (w 0x16562b184ed154d 0x165e29c853d0ea5 0x166e0e381cd0cdd 0x96a2d0c8330e81)))))) (q (q (q (q (q (w 0x1d0422745ad945a 0xcb6137832c889f 0x179637b853d0dfd 0x2c2f3c0f90435) (w 0xf3c3e545eb800e 0x1cf2301c2970532 0x17dc18f460b8a6e 0x14bc38b45f78612)) (q (w 0x4643d78a928c1b 0x190629a872c8c4f 0x16d23d7c1230c25 0x77c2d6483182ba) (w 0x1c9429b87289067 0xd4c04445978b2e 0x162c044c0cb0186 0x8d21a9c02f015a))) (q (q (w 0x29ea42ac00b1472 0x222449c007001a 0x2b42c5821f0036 0x237425440898ac6) (w 0x14d436d458b92b2 0x14ec38148998eba 0x23ce21c852a913b 0x17aa058c5630161)) (q (w 0x179a2f5c5630cde 0x150432045e781fa 0x11ae23584ee8c83 0x1f4a48ac3d90ded) (w 0x4b408247d38aca 0x158c12288f2922f 0x207c3e7808091e7 0x270608c89fe8103)))) (q (q (q (w 0x270e3ae85310ea1 0x994396853d0ead 0x1d4429e872684cb 0x15ee2bd86a8938b) (w 0x972354c2a10815 0x14cc39349d783be 0x28dc3e9475d8eba 0x27a61ec858f0016)) (q (w 0x2c003800d0bc1 0x129c0c082f28bc3 0x11840bb8a1493ff 0x11ac2ac4a0b8aca) (w 0x96c25f855888d7 0x29962b28994945b 0x114e22e84531459 0x1ca22ec4e30a49))) (q (q (w 0x200c00b48bf917e 0x29b60ba858e945b 0x9ac2354a7b828e 0x16e429f8a6288d7) (w 0x1b7429f87529537 0xf642cb475394ea 0x13c40e5866e94eb 0x1c4a553c26b0fde)) (q (w 0x52557c7170a6e 0x14dc3ab4abd84e6 0x2b160e485b89587 0x2a8a563c23f14ed) (w 0x1e1a564c66f001a 0x9c451b4acb87b2 0xa440424acf84e6 0x4f420f82ad1192))))) (q (q (q (q (w 0x2b3c4288145028e 0x158c13d827f04e2 0x106220fc3db0aca 0x8fc13f8147027a) (w 0x2a6a464c5650ac6 0x1d52569c27304e2 0x121256ac6df0a7e 0x189a56bc10f04e2)) (q (w 0x18fc3898ad980ae 0x2b643844adb8e8e 0x2b6c29e87230c6e 0x15ac2f283db0af6) (w 0xb2401280c48af7 0x250c2908443025e 0xd5c25f857b0052 0x276c537888b0746))) (q (q (w 0x1f040e1817502fe 0x8e43a281ab125a 0x9ec13e8243047e 0x150c00985650ac6) (w 0x19bc2d6452184d6 0x71441981cb038a 0x2b2c2908a748af7 0x17963378aa28a43)) (q (w 0xf641ed85631591 0x276e10384cc9067 0x1b62564c56303f6 0x14c43704ad98a6a) (w 0x14fc3604adb8a7e 0xc6c3f34add8d62 0xc6e149829707fa 0x209c3f3ca371065)))) (q (q (q (w 0x20ce2b28a07116a 0x15ee08982670af5 0x15ec3f38a3712d5 0xf6c1ec88330396) (w 0x2b2c53a892d0ac6 0x20ce133883e8af7 0x148629083d904c9 0x9fc45a8273158d)) (q (w 0x14fc369496b84fa 0x2b7e2908ac78e66 0x16641d1853d0e39 0x9ec3a287c102ea) (w 0x25ae2a1896b04d6 0x1ccc4b585310e71 0x9ea290cadf0a42 0x9fc50c822f15a6))) (q (q (w 0x17aa4b5c22f0ac6 0x25ac29045eb801a 0x2866117827e92d7 0x159418d4adf8a42) (w 0x17ac054824e8637 0x7144b5842d0636 0x14841178adf0396 0xc6e290822f04f6)) (q (w 0x9d412580a90b85 0x9ec13f817d06a6 0x25ac290822f0ac6 0x24a409e821e8497) (w 0x158c10fc0a904fe 0x24ac36d4353845e 0xc6c1258352885b 0x23f433e424b8a42)))))))) (q (q (q (q (q (q (q (w 0x22410e8255149a 0x2a41a9827b04fe 0x15ec11785630146 0x27a2044c5210496) (w 0x9ec0be82710c06 0x282a051c3d904fe 0x92e4f48a3707fe 0x28c12ac6410f65)) (q (w 0x9fc0e5808907b2 0x18bc2a086368637 0x107e20f88c88a43 0x15ee32686270cb5) (w 0x170e35c86270e45 0x150435886270dad 0x190629080570b86 0x190436685411229))) (q (q (w 0x5c415856b083e 0x6ac1ed83d90146 0x4c18d808904fe 0x5c31387308147) (w 0x1aec0d583db083e 0x29dc415863900ae 0x9fc13d817d04e2 0x1cd4415894b0df2)) (q (w 0x5f413880a314ee 0x4c18d827f04f6 0x1c1c29989148147 0x107e1ec82548637) (w 0x14d436940a38146 0x162c32b46418e72 0x9f44f4856508ea 0x28522c5c565140e)))) (q (q (q (w 0x28dc4f487b387fe 0x16e429a86909193 0x14ec29a876091fb 0x1b8429786dc922b) (w 0x3bc3224915922a 0xca41ee83810cc2 0x9cc12a46618ad6 0x2241ec827d0496)) (q (w 0x24ae0518239047e 0x21d2464c5651191 0x9543e0855905da 0xf64464817f02a2) (w 0x8e411f80890aca 0x28e051892b04ee 0x20cc4968a0713d1 0x21d62b281cf1056))) (q (q (w 0x21d441388330b15 0x21d629986368b17 0x20cc4f48a371405 0x714464c56507b2) (w 0x28c044858b0396 0x2324134827a8b17 0x25ae05180891257 0x192c29988450419)) (q (w 0x15cc3ae849f1422 0x192e2ef85d90b3e 0x1bd431a80ef063d 0x192c33087150ca6) (w 0x14cc38e464b8ad6 0xf1432586618e72 0x1f4c22981d31036 0x6ac0bf81c302a2))))) (q (q (q (q (w 0x9f406a85b504b6 0x2324134838502ba 0xe162b283db07b2 0xe12229c5330e45) (w 0x25ac11182430472 0x162c05180130112 0x9840688102870b 0x287c23184bf05b6)) (q (w 0x392231c5650212 0x192e0b380fb00c6 0x118c2ec80b30eb9 0xe4422d85c707ba) (w 0x158c2d5852506f6 0x51c0d58851021a 0x9ac1ec83c5104e 0x20ac2b5823f04f6))) (q (q (w 0x118e43a86468167 0x14cc0778a110bed 0x15ee02b85c30af6 0x118c2bd856f0e35) (w 0x15ee3ae829f07da 0xc6a2e1c5330e0d 0xf6c2b580b30af6 0xf1441381ab1056)) (q (w 0x4242b28a1f07b2 0x198411f827b04d6 0x9ec415826b0c96 0x162c04483d910a2) (w 0x28c1c2823f0026 0x5f40fd824a8147 0x2a413f827b043a 0x28c044822f0ac6)))) (q (q (q (w 0x28c11780891256 0x209c0e583528113 0xb7408140b39056 0x28c05980888497) (w 0x43c27384848113 0x2ce1348a908147 0xc6e29c85410db9 0xc6c368853b0e51)) (q (w 0x1ae42a086b086a7 0x3451b85e4870b 0x2c00386788af7 0x11c4236458b801a) (w 0x171e150874888db 0x29ba2c5c7210b15 0x1fbc51c85e58b1e 0x192e116827a8bef))) (q (q (w 0x2a4231dc63b1125 0x5ec4b046dd84e6 0x8b43d647d38d12 0x1bdc02b86368f5b) (w 0x21160c380888c6f 0x2b6243ac9350cdd 0x19bc40c489395b6 0x23841388acf1193)) (q (w 0x1b6a495c4df1572 0x2af23a8c7510a7e 0x11c450a4961821e 0x9a4542496b8916) (w 0x282e00f87d09407 0x10262048ac30ec1 0x1d5a3b0c5071129 0x1d1a3abcadb1126)))))) (q (q (q (q (q (w 0x134a449c6d70a7e 0x1056281821b082a 0x299a44ac76d09b5 0x284611485030cde) (w 0x42c2818a331029 0x140c1148a66942b 0x2dc05f80fe9467 0x1c0c1858642816f)) (q (w 0x42c28387ae949b 0x299e0ec8a2e8f5f 0x26862e9830b1341 0x28ee00580071475) (w 0x132a308c6110909 0x2af626f87f906d2 0x1bda172c27305c9 0x2222561c6cd0a82))) (q (q (w 0x7b60f6888984e2 0x9cc23c84ef05c9 0x8b452880fa89df 0x7dc3c9858f0d06) (w 0x1fbc24b8a0308b2 0x78c12e804d0a06 0xbca0fbc26b149e 0x4240e58683885e)) (q (w 0x2a141f786189407 0x2b7e103837e95b3 0x109418981b1093d 0x13a4502861295c3) (w 0x17e60d885f8940b 0x1872571cabf0d9d 0x1fec53384150016 0x8743b089350b0a)))) (q (q (q (w 0xefc091850703c6 0x20ec5468a36882b 0xefc50a8a2f01f2 0x3e628381e309ae) (w 0x1a4220cc1470831 0x2b962278a2f8a5e 0xc22f0c6590bc1 0x10d614a82d7086a)) (q (w 0x232a32cc87b02d1 0x4b44a94ae780b2 0x2e448e49538bce 0x284c52985e695d3) (w 0x2a407380eb008e 0x9fc12787b89427 0x179a3dcc0a904f6 0x25dc48a85030f06))) (q (q (w 0x39c07580470f72 0x10723dcc8450152 0x4cc4c84a538992 0x4145084133800a) (w 0x1ee24c8c67d045a 0x29cc32147b9845e 0x291e1eb8a469423 0x1032539c4fd150d)) (q (w 0x1244344440d87fa 0x1f4e24887d28d13 0x2b4a525c48f1495 0x1fb44b04a8784d6) (w 0x13be08784ee92c3 0xd9a569c3d915cd 0x140453f436783b2 0x29861f98a6094ff))))) (q (q (q (q (w 0x9420eac49503a9 0x15940fa42518872 0x20d6503883483eb 0x93a00ac10f0029) (w 0x13dc55e424f8402 0x54e0888152957b 0x132a213c839084d 0x1e72573c3ed09fe)) (q (w 0x140c5284aeb87b6 0x23e628188f894a3 0x7521b3c50306cd 0x140c30c41d58a0e) (w 0x28f61148a3c8c33 0x10d20a9c1c702a5 0xc2c17f4435923e 0x2bbe025895095db))) (q (q (w 0x118412d83ff0cdd 0x161c0754af1906e 0x283a2c3c85701ce 0xa541de48578172) (w 0xef6421833d0692 0x254a507c1751079 0x215c4db49538016 0x39c2ff801f15de)) (q (w 0x1ee414f80d901d2 0x26c50a45ff908a 0x3e42f3807901aa 0x1e0c52881e30a06) (w 0x105423f827e80f3 0x61c2ff80790a1a 0x1e611787b9108a 0x14243dc88450b0d)))) (q (q (q (w 0x264204dc079017a 0x2b6412e812d01a2 0x28cc1188269151a 0x26c0f187d10f92) (w 0x1ee403c8509017a 0x5b4553825a80f3 0x9ac533897d02fe 0x2f60bd858e8137)) (q (w 0x25e407cc66f0bc9 0xdfc04d822d0452 0x1fbc4d3827b04fa 0x1e4422818704d6) (w 0x21c1ab81ec8137 0x1f5405480e70432 0x9c413f813d028a 0x26c3a941ed84f6))) (q (q (w 0x16e429d844e8433 0x9ec13881ed082b 0x864277809b108a 0x254a0f6c22f00f2) (w 0x184c09e8a0503b6 0xdfc13f827104e6 0x7b411884fd1072 0x26e03c81870136)) (q (w 0x5b20edc44d07dd 0x9f44d381ed82ea 0x277210cc26b149e 0x61c24b447f8392) (w 0x17961148a7c8b0f 0x17fe31780ef0c9d 0x140c10fc22f043d 0x2a6a3dcc1870136))))))) (q (q (q (q (q (q (w 0x17943dc87f10f5a 0x211403c809b0432 0x11fc54d47b9830e 0x61c10c87b90dba) (w 0x1e42f288450136 0x864237821e8433 0x61c422809b0a06 0x2b4c11785e6843f)) (q (w 0x16e409985410b16 0x87c57486dd08fe 0x86426b846f03ee 0x26c2c28503030e) (w 0x1e603c85e5108a 0x26e36b82a10d99 0x190c099c53b0c5d 0x141c1178a128433))) (q (q (w 0x11fe11489ac843f 0x288a10bc21704b5 0x113a2f3c26904ce 0x14923dcc26904ce) (w 0x13f40fd820704a2 0x14ec36942518462 0x29ba3eac7370f93 0x295c23c80bd1472)) (q (w 0x1b9241cc7ef12fa 0x60450f43838706 0x254e2378756908b 0x293c13e81750bed) (w 0x20324bcc5e504d6 0x2bc2406c11b0926 0x1b4a4c8c49302c6 0x287a367c6cf0702)))) (q (q (q (w 0x26de249826902c6 0x2172243c4871069 0x26dc20448358702 0x4c433822f04f6) (w 0x141c24a856690bb 0x141e03c801310ba 0x9ec13a80a9049d 0x28640de81b3045e)) (q (w 0x93e03c80130a0e 0x6fc24788b514e1 0x7ba283c7ad0026 0x9f4009818102ee) (w 0x93c2838111038a 0x28f41df41ef80f2 0x4c1f986191076 0x93e281858503c6))) (q (q (w 0x1c6a283c4930b09 0x161230cc7390702 0x9fc13d81130c46 0x9ec0d98275045e) (w 0x93c009822f04fe 0x1d8a0f7c1ef00f2 0x37a127c75f0a5e 0x1eba0f2c0e703ca)) (q (w 0xccc1d847ad845a 0x8b40dc81d48f5f 0x9ec116883883ab 0x7bc135827d08fe) (w 0x20e40fb85849073 0x17942fb41f783de 0x25e41358897002a 0x7bc13581f7112e))))) (q (q (q (q (w 0x20360dc880c83ef 0x20e613584ef1322 0x9ac13e847f14ad 0x7bc0fb88671072) (w 0x123c4c989fc88ff 0x17da41cc897037e 0x258c0cf8157102a 0x16140f18a4f07de)) (q (w 0x20e423f85030a0e 0x7bc13587ef03ee 0x7de44184e8833f 0x11fe36b85410e45) (w 0x27ea274c0790025 0x6e420a45f784e2 0x279c0cf85e504fe 0x286a40ac4e903de))) (q (q (w 0x3a42008299144e 0x9ec13f819b0c46 0x141c2c2878307de 0x8bc27488150a06) (w 0x288c1c08a768337 0x14ec36b45078cea 0x15541da45858e96 0x1e0e29d86da8c47)) (q (w 0x14ec36f48158eb2 0x2afc367475f8ebe 0x1b3e3ea875f0702 0x2a6a3afc1b904fd) (w 0x67c2f287db13be 0x13a40cd850913d6 0x96a0cdc21f03de 0x163a0c8c21b0322)))) (q (q (q (w 0x28e40c8419f82ae 0x7be4f080e88323 0x215210fc0fb143d 0x2152284c25f04de) (w 0x3ea284c50902b6 0x20e612f825d03c2 0x215638185390ded 0x172a305c60b0e81)) (q (w 0xee41da83210776 0x217644e86cc8b97 0x19e633685410cf1 0x1b32441c32f099d) (w 0x150439348978a76 0x5dc00a489d8db6 0x20ea4b1c96b10e2 0x3ec08380fd10e2))) (q (q (w 0x46c0d1497981fe 0x234e23a88d29323 0x264e438817712d5 0x97c028800912a1) (w 0x155455a48399072 0x203e40782e0936f 0x1d1a306c60d0e35 0x26a3a5c74b0a6e)) (q (w 0x19b204dca090a6a 0x134a4eec5fb0a7e 0x1c1a4efc0910126 0x50c0cf49fb8a6a) (w 0x1eca0cfc1a70352 0x220a3d9c3fb0222 0x7844a7488389ca 0x2406e895093fb)))))) (q (q (q (q (q (w 0x284e16c83b092a3 0x28561fe83ff0949 0x2332509ca1311c5 0x2ec48e48cd81b2) (w 0x112e05a844a923b 0x163a10fc105043d 0x10ec12e823504de 0xa4c3cb896310e2)) (q (w 0x87e07f821e8877 0x29aa491c9230f85 0x22ec0f44a1b8846 0x3542e846258c4a) (w 0x1ef426748bb81a2 0x288e23886048f7b 0xdde011801f06ed 0x159a225c5010895))) (q (q (w 0x26841f14a27891e 0x237a4d0c30b00ae 0x129a46fc2f105ea 0x5dc32c4a339222) (w 0x22b654488ac947b 0x22be12088af1375 0x1d7a007c057001d 0xa9c3c2475f847e)) (q (w 0x11c42458958854f 0xbd44b283ce8f0b 0x13621a0c34107da 0x10a425644d9817e) (w 0x2ac0f24429939e 0xf6c4d2844b048e 0xb9c1a088de83cb 0x1e1a0b8c171095b)))) (q (q (q (w 0xb8c2c048df848e 0x150c1a083cf0e46 0x15cc22286770e3e 0xf742eb876b0bb2) (w 0x1c741dd86f70612 0x1cac46f81710e4e 0xdec1e885410e42 0x26ea0b8c1e5069e)) (q (w 0xe3c0b842e38392 0x424341417183ca 0x7342dc41e5891a 0x1e2434341c7838e) (w 0x4b405f87d0839b 0x160624a89d8817f 0x78c11581230435 0xbd417688128d07))) (q (q (w 0xd241a780428e3f 0x1b4429e86d88087 0x52403d46d182e2 0x1b7413885b904fe) (w 0x5260d5842d04fa 0x18243eb8acd15d5 0x1b6c1848149093e 0x12b408c86db084a)) (q (w 0xf3c00982f105ee 0x1b54280804313d6 0xb9c36986df0d9a 0x5c41e883410dae) (w 0x5c435886d107b6 0xb9c1c788ac8293 0x2b443f684df0a02 0x5261e886d10292))))) (q (q (q (q (w 0xabe05582af01d5 0x269413588c115d5 0x29ba1a0c3d10292 0x110c154893714a6) (w 0x187c11f810502ea 0x9f413d89a7032e 0x14040928aeb0fee 0x110e1e8814904d6)) (q (w 0x10a40e581c501f1 0xe841e782f105ea 0x14041f78043092e 0xf4413587ef134a) (w 0xb9c0a483410886 0x29bc25f888a8087 0x22f2178c459089a 0x57413583418a86))) (q (q (w 0xf3c17a82ed08ca 0x269402182f112ca 0x187a021c3d10292 0x9ac40b81bf146a) (w 0x10e1ed804285e3 0x25d40ef81b90cdd 0x9ac3f7816314de 0x110e0a180c08853)) (q (w 0x1fe2226ca371191 0x1fbc17a83870486 0x137c0a4826b1116 0x293a021c3d10086) (w 0x2a120a4c51d009a 0xf6c0cd44ad84de 0x1a0c51b46098086 0x3fc0a4826d04de)))) (q (q (q (w 0xcdc4ad8501017e 0x87205fc4df1492 0x12b411587f906d2 0x78c52480bf07de) (w 0x2fe26f850112b6 0x2af405b879107dd 0x16e450681d50372 0x1e413882730026)) (q (w 0x21ac1c382f51356 0x2fc36a82310fda 0xf44021860909be 0x262410e404382e2) (w 0x4a05bc3151472 0x13dc55440bf837e 0x756010813482e3 0x8ae120823b12cd))) (q (q (w 0xc564c0885b0349 0x1e721b4c4fb0acd 0x1bc2a543d18aca 0x2ac57580cb1252) (w 0x1be0c38243071e 0x17f41f182e90939 0xa32174c30f0ba6 0xa362958527086e)) (q (w 0x10fa036c31300d9 0x123c3b7430f9276 0x182641083e2895b 0x1a0e02d80590b89) (w 0x1b4605380a10b89 0x3a439480d50635 0x190c368805915a6 0x113a18dc65f01de))))))))) (q (q (q (q (q (q (q (q (w 0x1c9e11f87238472 0xd4a394c31b01cd 0x190c34180d101a6 0x1ca4075865f01de) (w 0x35434e431b8636 0xc6e18d87368cbf 0x1d042278a391365 0x18a41d182de8d3b)) (q (w 0x299419688130e3e 0xcb62b284790b5e 0xcb40b1880d0d39 0xf6414f432d94ea) (w 0xf641a9432d865a 0x22c130432d865a 0x9641de43a383c2 0x23c421425983c2))) (q (q (w 0x15f4005408f81b6 0x12aa314c1611332 0x15942b1843912de 0x149c100855a8d3b) (w 0xb7a38fc56309da 0x1c48c472985da 0x564256476f8016 0x8f42c744ad8ede)) (q (w 0x26242da4791848a 0x203627b84ca8f3b 0x204e0b6805112a1 0x1344267877b0f79) (w 0x1dee04b80c489a3 0x14220b5c81302d5 0x11c44e347bd81aa 0x117c17586049027)))) (q (q (q (w 0x114e229874e85d7 0xade47f82b7082d 0x105e2b28a21034d 0x9e2302c22d147d) (w 0x19c2b186050322 0x9fa0c8c11304ce 0x58c0df89751372 0x24c433a485b8916)) (q (w 0x2a840d188ab081e 0x209c515440f82c6 0x6f450c801690d7 0x22f600b80790026) (w 0x20ac33a48c19066 0x2ab445e80b31182 0x10bc24684aa917b 0xa4415f877a9183))) (q (q (w 0x1dee1008a1c857f 0x25d21e1c3c30ca5 0x23260ab82690366 0x19d222ec23b08b9) (w 0x1c4a46fc26704d2 0x24c638d89198a62 0x25461e3853d0e11 0x18440a1820314da)) (q (w 0x1c3c135827d04f6 0x12644988713002e 0x24c1d6833a92b3 0x2b2412e84d30f8e) (w 0x22426b43ad83be 0x5fc521495b92b2 0x1064455496f8302 0x206c4b78675023e))))) (q (q (q (q (w 0x12441d6895b02c6 0x13fc4ac83ed09ae 0x10a450f411f802e 0x159424c801702c6) (w 0x206e11f82788833 0x106608484191261 0x106400b823f1399 0x7540d144198372)) (q (w 0x232433a41d5834a 0x158c00b83ad0832 0x159446444198aca 0x96a4b7c01712b7) (w 0x58c4c0c1df04ce 0x25bc33a49a5802e 0x10641f789a50372 0x29742b7496f823e))) (q (q (w 0x15be0b185650cca 0x1c2c18f854900e5 0x1da43d485fd0dea 0x152645e84070bde) (w 0x1c644e584bf0add 0x1c4424c8549084a 0x68c08b83e90ac6 0x15262b283ef02c6)) (q (w 0x4fc2a484290e35 0x25bc0ea81090346 0x5c20c83ef02c6 0x9ea0d1c11f0aca) (w 0x364074441991be 0x22f41e183e28a93 0x286c38c43c38626 0x2b8424f87170e36)))) (q (q (q (w 0x17642b985390a66 0xf0e0d883130786 0x106613f81c90831 0x152438483c30c6a) (w 0x22402a869b002e 0x152622d87f88787 0x5a1e1c3c30e15 0xacc016456f8832)) (q (w 0xc4c03685930276 0x6c40c685910af2 0xb42bb85b0805b 0xf8c00882b3068a) (w 0xba403683d30b26 0x1b94386870b0626 0x16443d48579117a 0x18d40d8818d0b12))) (q (q (w 0x5ca008c69b0232 0x1ac09d82b3068a 0xf4c2c9849d07c6 0x15e418982e900da) (w 0x16242fe85910f52 0x7c438581b1031a 0x1ec400882110426 0x18d40d8818d0b1a)) (q (w 0x1c3408c83c30ade 0x1adc45e86e50ce6 0x28b430640118d36 0x460088711023e) (w 0xf8a016c09503d5 0x5ec4be406b8626 0x1ca4232406d8f3a 0x222c4a884f30e26)))))) (q (q (q (q (q (w 0x47c0ba817f14de 0x9f446687c1134e 0x8e43a2808900da 0x9ac2a180110486) (w 0x26ac3ce413b802e 0x2a920b9c17502fe 0x15c412d41f18472 0x1bd2109c18d0b1a)) (q (w 0x18d410982b380ae 0x1a6c13e80b30356 0x7c400b82230d6e 0x57448c42138022) (w 0x4ec38d80170426 0x9f209dc01103e2 0x1c4408f879d14da 0x8e411f813b0232))) (q (q (w 0x4434d870f0d6e 0x9a40f8411f802e 0x460088017023e 0x239a08fc30907c9) (w 0x1f8c13f413b84d6 0x287c2628a6104b6 0x91c0d1842913d6 0x23240b181870932)) (q (w 0x5c00889590926 0x287c52d88668347 0x23240b1826b11be 0x2ac412d42138926) (w 0x25640b181a30426 0x4600b80110932 0x7fc2788a410b1d 0x12120d1c157090a)))) (q (q (q (w 0x21c2109c10f09da 0x123c17842e982c6 0xbc600b80110e2a 0x1d9a189c45b0a59) (w 0xd160088715091e 0x12841e1c8df12e9 0x4438a848f002e 0x123c15b834487a7)) (q (w 0x22321a2c0110e2a 0xb7c33280930752 0x8443781fb0f46 0x128c43b88b912ea) (w 0x58c230895f08ce 0x2aaa0fdc563091e 0x7ec25542df8022 0x22ac33a83d3068a))) (q (q (w 0x27240b1846105be 0x4438a848f002e 0x129c54c82f283f7 0x237c13e4345891e) (w 0x1c540df88ab002e 0x22d433a43d38022 0xf4c0ab82df03ca 0x4438a801703f6)) (q (w 0x244417941e585e2 0x123c0b18157090e 0x9fa0fdc1bf0a1a 0x6fc24781d51316) (w 0x1c5400b81fb07a7 0x7ee0f282f10022 0x27bc11588df04f1 0x123c387816302ae))))) (q (q (q (q (w 0x7ec38c83d3037e 0xbc40088715002e 0xb7c1e141e583ca 0x123c433840f0216) (w 0xcac0b180110e2a 0x11aa0f2c01703ca 0xcac00b84710fda 0x9ea0fdc0110e2a)) (q (w 0x7ec306422b8f3a 0x1c54518801683f7 0x268431a42df8022 0xeec1e581af0e16) (w 0x117c16686f505be 0x2abc306870908e2 0x1c5438788bd0a72 0x79434d87170022))) (q (q (w 0x7fc21d42df83f6 0x274444587dd0752 0x117c0a38675111e 0x11c401e879702ba) (w 0x14e4306870910e2 0x1c5c00887150e1e 0xb7c00b81fb03ca 0x128418941e5955e)) (q (w 0x16cc27689d105ea 0x7942458aae83f7 0x1a020f2c0110e2a 0x75c4c4884b08e2) (w 0x19d40e5881a83ff 0x4438a801704d6 0x1c54496801685bf 0x21044df42f18022)))) (q (q (q (w 0x134238816d09a2 0x29bc11a888b113e 0xbc416f81df09ce 0x4438a87ed04d6) (w 0x1a7216fc01703ca 0xcea178c8d70a0a 0xbd61a483a70126 0x1c5446f81cb1221)) (q (w 0x9f4189c0170022 0x14cc06c87088677 0xe9e33a81df04ba 0xb7c38d81e5038a) (w 0xc4c00b80110e2a 0xe9a189c33b028e 0x7940e581c511be 0x4438a82df0e36))) (q (q (w 0x88c20c433b802e 0xe9e00b86b7041a 0x22f41e1ca9707c5 0x122c255870b060a) (w 0x16743d485310e26 0x1c5416f871b074e 0xe9e19d83130022 0x12ac207c48b1231)) (q (w 0x1040d680f48833 0x15c576818d031e 0x18842a681f30dea 0xf8c2e985d5103e) (w 0x9e413186530792 0x1f5c2cf820d0446 0x91c45e86730e1a 0x46418284450c6a))))))) (q (q (q (q (q (q (w 0x1042ef83c28083 0x24c423a8675026e 0xc1420784a708d2 0x74c1d3870b0832) (w 0x1c5416f871b117a 0xcec18980170022 0xf0a020c6b70232 0x1c4c24584ab060a)) (q (w 0x1c6c45e85df0a62 0xc4c008871505be 0x24b40f840f58676 0x5c00887150ade) (w 0x53c159818e826f 0x14cc38480d904c2 0x3d43eb81370c6a 0x46400b82df0e36))) (q (q (w 0x10407ac70b0d6e 0x26a44ed85ac8083 0x77c08785610916 0x1040ef80f4826f) (w 0x2462020c01703ca 0x129c16f871b08ea 0x1c540208711091a 0x3d619d83130022)) (q (w 0x3d417983ed056d 0x12bc424848d0956 0xc4c19d80410e22 0x4438a81e505be) (w 0x123c15183448083 0x3d4387885a81eb 0x1c5419d82df0626 0x5c020869b0022)))) (q (q (q (w 0xcd419981ea8023 0x199401288f6802f 0x50c53640418bea 0x106a07ac27d04f6) (w 0x6b62b084ff0656 0x4d20f2c05106d9 0x210a09ac1a90afa 0xef20f8c5630672)) (q (w 0x1a944868041011e 0xfaa020c56301b2 0x221c3d3866b03de 0x23e0c385631146) (w 0x221c3d388cb0cd5 0x7be0c385631146 0x7be0f785390d71 0x3a20f9c8ed0c91))) (q (q (w 0x1ae408081f30d26 0x120c0b186c103e2 0x61c2b1800901a2 0x140427b87df0d76) (w 0x1ad436284ff0d7e 0x14a0f8c1ef10b2 0x6c2208075051e 0x69c255866b023a)) (q (w 0x6d452581c102c2 0xc2c184862d0d86 0x61c2b083050d26 0x13dc27f86bb0d6a) (w 0x6e0f881ef0d8a 0x19ac030856301d5 0x404472405383e2 0x26440880528203))))) (q (q (q (q (w 0x1aec2b186b90202 0xa8428084f70fbe 0x1ad436284ff0d7e 0x14e00d81ef10b2) (w 0x204435280610cd5 0x40602981f10ac6 0x26447886990efd 0x6c02980d90202)) (q (w 0x13dc3ef86bb0ac6 0x13fc35f82a10a02 0x7bc42c86b50d8a 0xe140478adc8037) (w 0x401f401b8036 0x2041ae828b064a 0x150429f881f0f9e 0x615083e50ba6))) (q (q (w 0x66a01fc49308c1 0x1e4a029c56309fa 0xefc094861d07de 0x215a047c16102c6) (w 0x146c13c410182c2 0x6461148190836b 0x6cc0ab82690429 0x261a0f7c56500ce)) (q (w 0x115453741f189fe 0x12dc26283ef1116 0xb1421f41f389fe 0x36c09c8842842b) (w 0x22c188428b8012 0x7140e5844e8547 0x50c101844e8567 0xc216fc27d04f6)))) (q (q (q (w 0xa5416b855107e2 0x51c3cb42958ac2 0x1e446342f3807a 0x4f42fa43119116) (w 0xc4e0b18493034a 0x11a4238849d0eb1 0xb7a192c597053e 0xd4c135889f0b5e)) (q (w 0x2152195c597053e 0xf43ac83358612 0x165c39b829f060a 0xfc45588668677) (w 0x9b41378555089e 0xd162498163152a 0x1e43ce815d0e4d 0xd14009826b04f2))) (q (q (w 0x165c14f83530356 0x15cc19243a78656 0xf8c4be83258bb2 0xa7c1a9833b13a6) (w 0xe9c19583bb0e6e 0xc941f143c38216 0xe9c19583bb0e6e 0x9e419d81d7064b)) (q (w 0x1d0414f83c30b1e 0x9ac2cb835302ba 0x118219dc353053e 0x1e721e1c5610ef2) (w 0xcec135827900f2 0xa7c1a983450026 0x8aa13cc32b0b2e 0xd4c14f822b84d6)))))) (q (q (q (q (q (w 0x20dc41186aa8677 0x9e4458833b00f2 0xcee14f835304d6 0x177c3eb8a110315) (w 0x1d640e4864300d6 0xeec3a082b30b1e 0x53c13c83a70656 0xcec0b1801302ba)) (q (w 0x62e39b83530b2e 0xa7c13582df1115 0xd4c2cb833b02ba 0x9e419a832484f3) (w 0x7fc13d42798e6e 0x5740c582790eb2 0xd4c135833b02c6 0xc6a0c5c597053e))) (q (q (w 0x8aa13cc18b0112 0xc6c13c8163065a 0x165c14f83530316 0x9ec117879c8317) (w 0x165c0b1829f04d6 0x2dc0cd422b86a6 0x8c410b822d09de 0x14e439085970f3a)) (q (w 0xa7c1a9826b0316 0xa7c4018352816f 0x166407080b6842f 0x1c8410b81f901ea) (w 0xd4c135818b0a72 0x7fc0e840b7853e 0x9f407a80650286 0x62c29c8721109a)))) (q (q (q (w 0x574135825d0456 0x165c1a9829f14de 0xa7c1a9826b04f6 0xb1c45440b7816e) (w 0xd4a070c0c3018e 0x25ca0aec29f04d6 0x255c07541d182ce 0x8ac0c585390112)) (q (w 0x165c0ae81d1016e 0x21841dc40b786a6 0x1a8c05b415d876a 0x7fe1ec88628317) (w 0x85e2b5894b0e69 0x19ba0f7c1ef0111 0x76413587ef0c96 0x6e44c8422b83de))) (q (q (w 0x7640f1856515ca 0x7bc13d82530112 0x58c01f41ef8456 0x7be11781ee807f) (w 0x2240c8811b0bd5 0x7bc2b1821b0ff6 0xfec47c8ae48323 0x1fec08681130802)) (q (w 0x64420083ff1116 0x6fc503419183de 0x646117819083df 0x10a115c9e70bd5) (w 0x8aa129c56512d2 0x1fbc30285e5045e 0x132c1cf80368457 0x7d201bc5630f1a))))) (q (q (q (q (w 0x7d60dc811b045a 0x9cc2a98037146e 0x9dc2f5422d84e2 0x105213bc56512ce) (w 0x9c413b87cb045a 0x9dc30183d704e6 0x8ac139827103ea 0x28043dd41f58322)) (q (w 0x158c11780a904f6 0x1d3a0fac1f50322 0x184a115c6d70a6a 0x27d2116c13d0886) (w 0x7d4044422f9042 0x9de2a0871c83eb 0x9e609f884b0b1d 0xc6214fc14704fd))) (q (q (w 0x5c422e8a73058a 0x7da0eec4fd03ba 0x644533876100a6 0x7662fb81d90452) (w 0x8c40fbc4fd142d 0x860108a0a8567 0xb1e1d181770545 0x9e416fca370ff9)) (q (w 0x78c28188c502ee 0x3ea13cc201027e 0x1472151ca4f0546 0x140c10e822104f2) (w 0x142440441e383c6 0xe1c49d84d90c36 0xd6c2b085650536 0x9e6177855c8443)))) (q (q (q (w 0xc662b283cd076a 0x2a60f080a90441 0x9620f0c5650335 0x78405488390006) (w 0x102430588c30632 0x97c28e825d0b2e 0x12ec47340a98aca 0x1d4c2cb835507ea)) (q (w 0x81c101881683c3 0x78423e88e30696 0x7862048a270b2e 0x782101c1bb089d) (w 0x10220f0c4090fda 0xf640f042218fda 0x1d4c204889f0b2e 0x9bc10189b683c3))) (q (q (w 0x102101c48f04da 0x26142e280ed00c2 0x25d40b08a75144e 0x102430581e10406) (w 0xb843a9848f0b2e 0xf34247897502c2 0x182c3a981e10406 0x66c0df85970812)) (q (w 0x159a020ca750442 0x66a076c4fd14ea 0x7aa076c0ed14ea 0x12cc028894f1112) (w 0x7fc06c897b0272 0x786087898c8273 0x10243a981390b2d 0x792076c0ed0082)))))))) (q (q (q (q (q (q (q (w 0x159c0b5816d107a 0x26dc00a80d9078e 0x182c204859701da 0x10243f680410ea6) (w 0x4e200ac59707b2 0x165c3a9856700a6 0x3b60208a750812 0xa2c17080510965)) (q (w 0x79615883b902d7 0x5ac2598a0f06d9 0x3640cd81e50516 0x5453a87530ace) (w 0x3b41e583cd0082 0x79200ac4090b2e 0xf2c00a84fd09f6 0x3642b380ed079a))) (q (q (w 0x1d4c204859714ea 0x1a0c1e840158082 0x159418d83e3149a 0x15b40c740ed8e6e) (w 0xac407685df0fae 0xf2c0a7816b0316 0x12cc08c83bb079a 0x4c20486c50272)) (q (w 0x104145848d0e96 0x1d4c06c80150aca 0x9ac05440418b2e 0x1d4c2cb80d90082) (w 0x171200ac0150812 0xe043ba404181ba 0x36405c80e681db 0x5b408781ea8173)))) (q (q (q (w 0x4e60028003129e 0x4e40b5c06101d1 0x165c06c80b90966 0x2e600287530812) (w 0x10209cc0db13f9 0xa2c2e2404181b6 0x165c3a980b9030e 0x12142a783108317)) (q (w 0x24028815b076a 0x9ac2cc825d0316 0x2e402080150812 0x972028c5970ea6) (w 0x4c13585990346 0x165c05c804100a2 0x543a9860b0812 0x12aa00ac59707b2))) (q (q (w 0x13ac03f4041891e 0xe041f040518522 0x2e6004813880ff 0x10209cc4f90b01) (w 0x3643cf40418872 0x1d4c135840882b7 0x298c06e89168317 0x4f405480b9092e)) (q (w 0x14442b382130332 0x66c02982b30fda 0x14dc3a984090b2e 0x16d200ac18b002a) (w 0x3643a9405381ea 0x212c13d40a98b2e 0x14c3a9818b0152 0x62c3a9860b002a))))) (q (q (q (q (w 0x87200ac59707b2 0x16b41148503011e 0x99c0878015149e 0x9bc06e826480a7) (w 0x46c1d18a630bf6 0x140c52883bf043a 0x95c2748053002a 0x6840be8a62811f)) (q (w 0x17ec01081271336 0x95c04780d501a2 0x862748053002a 0x840f181011189) (w 0x215a010c01509d2 0x14e00a8a4f0292 0x4b41f7899f1545 0x364068808f81f6))) (q (q (w 0x147428180530fa2 0x540108a4f0292 0x14e0a482a28043 0x4a41d182c702d9) (w 0x18743c983ef01fe 0x99c51b40a9802a 0x48c00a805302ee 0xd9c200858e8173)) (q (w 0xefc09180b9099a 0x874029817704ae 0x2e600a8a510a06 0x1e2c55183d901d1) (w 0x12405c83ef0a06 0x2a4004805304ae 0x29441df8503043a 0x202c46240a9802a)))) (q (q (q (w 0x14f400a8a510152 0x2b440540a98042 0x8429e8015118a 0x50c16f819e8173) (w 0xffc05e4101832a 0x48e16f858e817b 0x14c10081770466 0x5428180b9015a)) (q (w 0x36413240538152 0x2e600a805303c6 0x293c4c4826f0b15 0x36406a80d1011e) (w 0x1f440f1813f0172 0x8429e80a900a6 0x852010c0150a06 0x29ac3f681410822))) (q (q (w 0x66c1188a730ff2 0x541ec8503064e 0x8601087870eae 0x14e317853f0c7d) (w 0x23e4bb8ad313b9 0x2a6327853f0cb9 0x23e3c388a3011d 0x2b1c05480ef00a6)) (q (w 0x2e63c380a987b2 0x7b407a81bf1361 0x9f43f7825d009a 0x49e05c826b14de) (w 0x9a4133823f14c5 0x52429887e48293 0x3bc39941498172 0x197453181c90c7e)))))) (q (q (q (q (q (w 0x191c077873882db 0x14c433186910392 0x9a40a4827f02da 0x239c05c812704ce) (w 0x2e605c812704ca 0x49e2fd85310f69 0x112a0a4c3d70f5d 0x137c406416d87b6)) (q (w 0x65624881f08317 0xda09bc48f026d 0x1234501403784a6 0x68e1ec88cc833f) (w 0x1420f1c3d90d45 0x12543be40518532 0x7c614782a683cb 0x10d2101c5630759))) (q (q (w 0x123c18a42158aa2 0x88616182be843b 0x12b20b9c17d02e5 0x35431442298916) (w 0x94e2b182f08467 0x692036c26f00d9 0x220a12cc1630926 0x13dc22e428b8a02)) (q (w 0x7c614981f08547 0x8ca153c48b1445 0x43c036423380be 0x7ee11e81fa80db) (w 0xac611f8239000d 0xf640b0816b024d 0x49e3ab826501b2 0x49c15fc83d01d1)))) (q (q (q (w 0x984473817707b2 0x49e3ab826501b2 0x112434388db101d 0x49c00483390142) (w 0x99406c83d9002a 0x15d439c41278eae 0x15841f98aa28587 0xb7e29e85fa858f)) (q (w 0x202a09dc13b024d 0x156a170c0d105be 0x49c00a84d105ea 0x39c44382e085e3) (w 0x29c16f431182c2 0x58418880a112ae 0x14f42c542df8276 0xb1c030857d14c6))) (q (q (w 0x344170826f04da 0x54130825b01aa 0x40442842c7824e 0x40603081570246) (w 0x139c05181fb05e1 0x1ffc09382570202 0x4ac16380610c56 0x540028aa307de)) (q (w 0x8d420b40a38ac6 0x2a8c1f7812b0146 0x1ffc093800500c2 0xb1c16f80150ac6) (w 0x2002051c13b06b6 0xb1c0b080a305c2 0x28e09d835b024e 0x40613e826b024d))))) (q (q (q (q (w 0x28c044887b03d9 0x28e0938a6f0202 0x406030811d0341 0x1bb4091c53f0d95) (w 0xfbc470807c8277 0x5440c84df1256 0x27a03ec1270f96 0x13dc121807d0ffe)) (q (w 0x1f63c38127002a 0x384190809906bd 0x9ec2a9882909a2 0x543ff88a306b6) (w 0x1f3c0938787079a 0xe041dd83e10ba6 0x2e4051807d15aa 0x13543df8558813f))) (q (q (w 0x8e41be8a871536 0xeec04f8223047e 0x2b541c081270172 0x2a6a04fc0a300fa) (w 0x25fa070c23f0472 0x2a1c428810301ae 0x27c3e080e104f6 0x1e1c451812707b2)) (q (w 0x10942fc409f8146 0x1d7c0e580130ea2 0x68613d827f150e 0x1fc41dd83e70ea1) (w 0x68411180e10f82 0xe0404f84ff1126 0x23c029807d15aa 0xf6409380b9002a)))) (q (q (q (w 0x28c56380a30f0e 0xbd40f984ce80a7 0x9ac12e889f0106 0x2a3c0c98a2080fb) (w 0x28da041c17503da 0x238a047c26f04da 0x22c07f409f8aca 0x248c25c888105b2)) (q (w 0x1f0c1b983ef054a 0xf5c1998907148e 0x14043ff81270516 0x5401080530022) (w 0x9ac405825c8147 0x22da05cc1270f0e 0x18441e80f50fe2 0x3861ed8aeb12ee))) (q (q (w 0x4428087ff0172 0x29bc010801500a6 0x2e63c3812704d6 0x1d12070c26b01c1) (w 0x10c4e6887d02f6 0x277c26784e70106 0x150c07085fb066e 0x14c00885010ffe)) (q (w 0x97402680150042 0x49c3c38a6f04d6 0x3fa041c0b90a7a 0x284c1d9808b0176) (w 0x27a05cc3d70aa6 0x27e199814904f2 0x2e404f83cd0ee1 0xfbc2b3841306f2))))))) (q (q (q (q (q (w 0xccc48380a3099e 0x1ffc093808307ae 0x8402980110a02 0x7d40cd4021802a) (w 0x28e13886068107 0x2e60d9889104f9 0x2ee13587ef01f1 0x20c11884fd0459)) (q (w 0x29ac3d640e18216 0x3e604182310866 0x24d443a8a3b0435 0x20c27e82310a1a) (w 0x38607c80e0824f 0xdfa07cc2b30105 0x3842f2812704e6 0x1ef2070ca190106))) (q (q (w 0x4f427e850d126a 0x20c50c823103ee 0x1e4417419b81c2 0x29b4458812d0336) (w 0x6442b3819903b2 0x4f427e850d126a 0x2864041823103ee 0x1ca203cc0e104d6)) (q (w 0x125c2dd81d10752 0x293c0bf887d00f2 0x76453681270b32 0x64409e85670332) (w 0x286407081f704d6 0x13f4118850d126a 0x4a415940798106 0x19c3dd40e18106)))) (q (q (q (w 0x20c11881dd024e 0x38407c811b00f2 0x2b7c213406789d2 0x13f44e5807900ce) (w 0x3e404180e10462 0x9441bf406789d2 0x28640e281cb024e 0x2a4a033c0670106)) (q (w 0x69203cc2a1030a 0x29ec252408394b2 0x257c23982eb0952 0x3e629986c881c3) (w 0x46e0f281471155 0x1e02093c15903a9 0x278c39641298596 0x38607082a6825b))) (q (q (w 0x1a20c2c35109e9 0xea0c0cab90302 0x3e4423403b871a 0x9820c8c4530232) (w 0x36e06d81e7153e 0x1cf20ccc2a106b9 0x9ea0cdc7210a7a 0x6863e0866f047e)) (q (w 0x1e1c01081df0336 0x9ac05b804304ca 0xee20cdc78704ca 0x119a0d2c3b512aa) (w 0x20b205ec45f017a 0x1c020e2c30106b2 0x90420a41d18b8e 0x14ec36241d98402))))) (q (q (q (q (w 0x85422d41dd8d62 0x434088841483cb 0x158c0f241f38226 0x1de42b081f3016e) (w 0x116a0f2c4fb002a 0x11dc1c341f583e6 0xd1c02680310b76 0xc616e83b1076a)) (q (w 0x11dc2ae896d0b75 0xf3401881f785ae 0x5405b89eb03ea 0xf640f281f3122a) (w 0x27ac0fb4031816e 0xf3414a88d1009a 0xb5c48a84770b76 0x5a2026c015016e))) (q (q (w 0xab40018023034e 0x14ac09f81431142 0xf5c2a888670866 0x105402685630aca) (w 0x15742dd888f02ee 0xa3c16b8477079a 0xc448a8015016e 0x4fe1ec80b6809b)) (q (w 0x10520d3cac11229 0x14423c81d9053e 0x5405b829b060e 0x69c02681f3122a) (w 0x14643ca846080a3 0x7720ecc4790ac2 0x2b8c1b28119046e 0x16ec16683a506de)))) (q (q (q (w 0x2dc3ca88e10a4e 0x5423c813f0062 0x9cc2ae41e5922a 0xd9400889e5074a) (w 0xb3450281dd0232 0x108c40a80b70b76 0x11e442e85850faa 0x5420a89970026)) (q (w 0xc3a0fac867122a 0x57e00a815f014a 0x15402b80750431 0x46403381dc83ef) (w 0x57c57181f700f2 0x147c0fa8a6d02f2 0xc2400981d903ca 0x161420a885d132e))) (q (w 0xaec164843d10ce 0x1f5402884310582 0x7cc48a80150846 0x20540d3813f0062) (w 0x14401885aa80a3 0x1e540f98a6d036a 0x24540d3841502ee 0x2bf))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1271282688770091462077457424766480533688680471),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,44131105699797614385815567),(8,14362787926),(9,1425454),(10,1982698),(11,8080642294215360282803),(13,135801901277238),(16,1917106),(20,609138438975003871658447847592),(22,1089987120515678387),(24,136905439781050),(27,1099011914909606109),(29,8006855294278471590022),(30,1139543212648169648),(31,1062978719843836079),(32,9187564030578574876841),(33,133605495619799),(38,136905439682746),(40,1121529364230250682),(41,15704932439),(51,183),(52,1139547611231781084),(53,12987016787981905428497),(54,76473708765659781815255213),(55,1121528263040368687),(57,13577312604388730871887),(59,14899331095),(60,31435871731116696058249230),(62,9335151513211137122482),(63,12987052816778924843040),(64,562165413741641321675455296180960576946210),(65,623994324130717185554378997902),(66,972894080094077064),(68,1826990),(71,1139535512979595432),(77,1135033562417520711),(78,13208413754460270772294),(79,626471110940541638328268284092),(81,139104530170037),(82,118208976838794),(84,128657558814753),(88,1004403884255568019),(89,12550774929),(91,1982682),(92,130853629173902),(93,1139513522142937256),(94,8781708649256550039720),(95,16174686254),(96,76473745663680668939780273),(102,71939757254709658328088714),(103,950361788171845811),(109,9003105611887026856083),(112,626470506440742850864405495988),(113,14899396747),(114,12550561934),(118,113643491678320666228826199),(120,80273610948643),(122,125356943507627),(124,138550679658550),(125,94018043199622),(126,98416089710726),(127,124804368777350),(128,792729753094529159),(129,92918531571846),(130,95117554827398),(131,99515601338502),(138,1121529913046130869),(141,9076838540035581362345),(143,12987016787981637378080),(144,136905507061982),(145,12483125315),(146,133606837903582),(147,589330491578065396123341004968),(148,321265106610177820609422879338280969666696),(150,9298212975317508284491),(151,819750800968704134),(152,1035927981531660455),(153,102264246001680),(154,71939572589095693147291782),(155,1094507216642728117),(156,1121523315976298665),(157,15704997955),(159,1982687),(164,1094495670428688586),(168,1071985917487882413),(169,9187564047073665196177),(170,76473745677191467822153941),(173,122060489285819),(174,9298158932677105369242),(175,9187568551771059347624),(180,837765199746654346),(181,122057535996039),(182,133605160050835),(183,9335137971074227364009),(184,136905506881717),(185,76473745411448850015985837),(192,1139547611231649965),(193,9187577560622870315190),(194,1135043461982658740),(197,1139547611231699154),(200,9298194960922890854439),(202,1094503917638443174),(203,100067437764751),(204,12618036865563303231567),(205,15705260247),(207,1135039612953878697),(208,9335079442970970587315),(209,14698381499),(210,73148203427459771806204050),(211,16241868981),(214,9113745542284175786150),(215,1085492868750647441),(226,299615645461855750389538013198),(227,8892168412026620747834),(230,73450877460084016599351430),(232,1080990361923018823),(234,71939572589096243238879400),(235,139104060121269),(237,131407546204387),(238,133053390700598),(240,9335142475223409205418),(241,120410617757883),(244,837769598330101906),(245,1089971177462849682),(246,1053939631262097546),(247,132507124932783),(248,1108007568553877639),(249,16242221242),(255,120960977617083),(257,8966135555948537143477),(265,9335174029561348718773),(267,16107307089),(270,72846377850447738093035690),(271,76171182144862932320731270),(272,941362835119849618),(274,9335147005214604058805),(275,122057535996049),(276,72846451628415734097707150),(277,138553901662310),(279,106691504047167206748184593),(281,8781677102617205268619),(292,1085497268072161425),(293,8670956114573656211590),(295,138555110080632),(297,75264635367611505875591337),(298,16913219770),(300,1058448728581857422),(306,16913350874),(315,14630518843),(320,12617851047),(326,616568497394383259598470086840),(337,136905507012789),(339,9335137998015014060236),(343,1108011967070265554),(344,125356742115463),(346,34155733486843123370377286),(347,74357719601440902302318801),(348,609135416291474911569611686038),(351,8634076121282402148506),(353,16913350752),(359,70729097265498520244568235),(360,579421831705564333041326178351),(361,12322888959833724805194),(362,626472017708697830293858042057),(368,1053945127544897670),(369,16711491729),(370,139104597401773),(371,14832845001),(372,9335137998015013806255),(377,1139543212648169641),(380,1094503917638443206),(393,1058448728514699406),(397,133055806062625),(398,16107839632),(399,12987016787981905813536),(401,121510531891336),(403,16510730459),(404,106394770402072395923513376),(416,139100838912172),(427,121508115734677),(428,2941263),(436,136905171386583),(437,299616552525258930575983132742),(443,9076798002144061022343),(449,188030850195478),(450,119859251167286),(451,1121521666105204940),(460,1026942225639629000),(461,129208120230103),(464,9335160520411197169845),(469,1085496717980688557),(478,599233709365912283561411625098),(480,138553095626845),(481,1121532112740901034),(482,16913219677),(483,120409141239978),(489,1085493966248730794),(490,589330491430595040619483480219),(495,837768498281513075),(503,15705358563),(505,16040878255),(506,136355885326525),(507,136904970133726),(508,8781708637711677890730),(518,1094502817254269082),(522,1089973376486047912),(527,16913260730),(534,8855274904080005603375),(543,1080992019110232232),(545,76473745663680668939722921),(547,139100771459196),(550,76473745663674068514472104),(551,1089970077414260850),(553,138553901924454),(557,136904500256972),(561,138553096011792),(566,1139543212648358057),(567,135256105378014),(575,126458468450406),(576,108202661326189092844003375),(578,9335151511563211866284),(580,1135039063399170220),(589,34156139369260888915304480),(600,12987052816778589241376),(601,8929066404872709161106),(605,1117028513717321907),(609,7379494858986439647366),(619,133606435250398),(621,76171477328801312108347602),(622,135252212523143),(631,1139547061408850093),(642,125359158403281),(643,9150548929847785488473),(647,15200662114420969373776),(651,9187573052623585460403),(656,119859250855952),(676,9335174031210213638328),(677,2039984),(680,9335124487216131956941),(683,9335174031210683580598),(692,100949475365906288218857546),(697,3481969),(701,609139949984645883962880000168),(703,8892402627796626907281),(705,133606636576990),(707,1080995317913796655),(709,981883686357368922),(711,1026919682631098536),(713,34155991687194967395319822),(714,1139547609889439925),(716,139100771664026),(717,8892357563211104788625),(719,3547447),(720,135255299866738),(721,14899429399),(722,80273610948675),(723,9076798002144061571207),(724,36574286156395326617550880),(725,136905708339416),(727,1139539913106481325),(730,8929070911221921120426),(731,1035908187906162790),(732,837768498281513018),(733,1090000867967975594),(735,1139544312226996437),(736,3514703),(737,16912179278),(738,1089951383434608754),(740,1121531563521777848),(741,4503237210804313755287719671758870),(743,3514711),(744,1080944184179867760),(749,8670969634171383144587),(750,819754099772031030),(752,98967590600732),(753,1116972981198831736),(755,1116996623987441784),(756,2941281),(758,3481959),(761,9335174032859011391672),(762,1058448728514674830),(764,34155991763778151293124625),(765,1053922586415644778),(767,837748702038147105),(772,1508759207657734176),(775,16443211957),(776,9335151511563211866289),(779,1026919682966675591),(780,1135024762164027481),(783,139100771786924),(784,3416445),(785,76473302847235760984662170),(786,102266796662930),(787,255041945181199821217651351566),(795,981863889644150799),(797,810742502202146832),(800,16912957536),(811,1071985917487980717),(812,999901383535984811),(815,129205167079563),(816,16913219680),(818,1058448728716075162),(819,1094495120404332698),(821,819735405792378934),(822,837749804301860922),(823,1026919683100868776),(824,80273610948686),(826,963869287847886934),(828,981886983147176070),(829,810740300225708078),(830,125903880405126),(836,1094503917571096746),(838,1071952929722867854),(840,1135006073687965820),(842,819684821210210321),(848,102266796220470),(851,102816485294234),(852,13208332681419566997542),(854,977399330331082806),(855,1080963972637270070),(871,1117025762857664601),(872,133051041529970),(878,16979959953),(911,9335174020214560587957),(913,1089972826193330290),(915,133053323509874),(916,121510666264714),(925,1035926881885814886),(930,102816753746044),(939,16913350842),(942,138554573013104),(943,1433769),(946,12322934001327489499206),(947,1085498367650955439),(948,3383655),(949,3449209),(950,1108019114164297941),(951,71939498793112199188775054),(952,125358889951436),(953,981904030141407378),(954,13872496542763753201752),(955,999920078253801619),(956,16712130787),(957,1121531562716274869),(961,131953878524016),(962,1139543212648112304),(963,15705260218),(964,1094477525801844870),(966,1108019114164330709),(967,3023207),(968,1121521663957369003),(971,1139543212648366288),(972,9187550532427432263849),(973,130857387671767),(974,8929070911222122463402),(975,14899929242),(976,133055739748507),(978,1761434),(980,3514721),(981,3481935),(985,1071985919299895470),(986,1134987379708313724),(987,80273610948704),(988,1089975026223218802),(989,138550948855988),(992,16980345005),(993,1094495120471548102),(994,7822338331537795268742),(995,1108019114164265138),(996,12483190880),(997,16980418780),(998,3449175),(999,3383639),(1001,1094503917571096749),(1003,3547439),(1004,26599578134329822517215302),(1005,16979976365),(1006,1139536064883155144),(1007,1117010367546597430),(1008,2892119),(1011,8966144563145510060200),(1012,1135006074023149614),(1013,9113750042584395628682),(1014,16980582641),(1015,16980418748),(1016,16980517037),(1017,122057535996043),(1018,14899429523),(1019,14899699859),(1020,1139547611231617208),(1023,135256239546546),(1026,1589797059895279630),(1027,999919526350078094),(1033,76473450479740094089068732),(1036,1139547611231699122),(1038,122060488753299),(1039,3383631),(1042,1139547611231748312),(1043,1441961),(1045,1384593),(1048,73148682903179255057121453),(1049,1532085),(1050,127243907148985244444270679),(1053,76171477328801312108085426),(1055,1540277),(1057,8634076146023963771018),(1058,623994324130726197704858771626),(1063,8670987648018593210506),(1064,12349415559),(1065,842274295455563912),(1069,1085496718114906287),(1071,120406926213216),(1074,13208332681418425950255),(1075,16242229475),(1076,1071985919098314891),(1077,8781677103717186666671),(1078,8892402629995381784720),(1080,1139543212648317098),(1081,309521583996816496009782427728),(1084,1139544862318485724),(1086,139104060407995),(1087,76171292834334579537576138),(1088,76472970805842434749710536),(1090,15705268371),(1091,14899601543),(1092,139102986346675),(1098,76171477328801312108388562),(1099,12483190862),(1100,138554572750960),(1101,120409074057386),(1102,131956026589296),(1105,1794195),(1106,3449191),(1107,9076798001593969860743),(1110,75264709168105197135397064),(1111,136905708208297),(1112,103366643761299),(1113,12416548918),(1114,1482928),(1116,9113750021141100355750),(1117,1080966725309087856),(1118,14362001441),(1119,7464516064635245297493475303628879),(1120,1085494517749383337),(1124,130854434496685),(1127,8966117539351138853014),(1129,9150670557278186627245),(1130,74357904041855093361516698),(1131,1121531563521802409),(1132,9076798001593970139286),(1133,999919527894032538),(1134,114912589840528),(1138,29319845722928921377816598),(1140,8670992152169519997106),(1141,14698602643),(1143,122060220252295),(1144,29319698144468883111936022),(1145,1121528813333446825),(1146,134702725243050),(1147,98416425255046),(1149,74357904041848494076903570),(1150,1135009372759752872),(1151,74357719601440902302318792),(1152,1589814654229102662),(1153,29319698112943136233275424),(1154,609139950058450875203970031750),(1155,1094498968963571890),(1156,1094498968963571893),(1157,73450582456316567458594962),(1158,8929066404873044705419),(1159,14899429511),(1161,122060287410311),(1162,16913416378),(1165,8781442908838840983698),(1166,122060220276871),(1167,1085496717980950733),(1168,9150566907408158613594),(1169,601708682971479263127449272524),(1170,1139544860774793404),(1171,1657421977235554384),(1172,1080965077316993168),(1174,16174768301),(1175,1071985917487825005),(1177,1139543212648267957),(1178,135255299653752),(1179,9076798001593969664135),(1180,8781713157805590683853),(1182,623992812530662258855233314955),(1183,16309403863),(1184,1139543212648169617),(1185,614092617278964055144869986470),(1186,16175186149),(1187,135254427492562),(1188,9076870067985174356103),(1190,16174776465),(1193,1135042362202636474),(1197,122608097288365),(1198,623996742166823858302160109778),(1200,139104463233197),(1201,626472622208528154501192302766),(1202,1139544311555875029),(1203,71939498793112749145948328),(1204,133606636478679),(1205,76473450479738993033724076),(1208,842269349062525062),(1211,14899355783),(1212,614092617389658032579663708294),(1216,133603213615274),(1217,99517547561103),(1223,995415378779332754),(1225,76473450479738993235148974),(1226,9335124487216131694765),(1228,8781492448434943377550),(1230,85221144526906),(1233,1139543212648366256),(1235,122058408681611),(1237,1139547611231781052),(1238,12550865077),(1239,626471413208682846405227020459),(1240,1139542659670909103),(1242,828759649557856404),(1243,626470506440711321818253205680),(1245,16711549097),(1246,623994626140594960057253593254),(1248,108202698242195238399959087),(1249,138554573144176),(1250,131957100593264),(1257,1139547607473193129),(1258,1139544862318485692),(1259,1094478076094881946),(1263,1108019114163789971),(1264,120407731691654),(1268,8670996657966157234344),(1269,135255702618287),(1270,1071984816164249742),(1272,133606166741167),(1273,819754100107386934),(1274,100949106403997718168330257),(1275,15200662114420902264912),(1276,1134986279256858705),(1277,16912072763),(1279,76171219038350535755800752),(1283,132507124932784),(1284,1135033558256771143),(1290,132507124932816),(1296,8781677098768713244814),(1298,122060488958091),(1299,135256105271471),(1300,8892389086209204658342),(1301,71939498833651193173369000),(1303,1135006073687965811),(1305,1085498367919128745),(1307,124806650757288),(1309,1026919682631073959),(1310,999903033608749227),(1313,1058449279075877039),(1314,1099011914909573335),(1315,1094495120471548039),(1322,1058470170803429546),(1324,76171182144862937689759914),(1325,1058472918575866025),(1326,71939166783244619765596315),(1327,1094495120404078731),(1329,1053941280395296874),(1332,98967590600782),(1333,1139547611231748280),(1334,1026919682966642856),(1335,139100771729578),(1339,98967590600800),(1340,5387097863744826122273),(1343,8966144560948835467414),(1344,609133602681357536392710799494),(1345,1094495120404390089),(1348,136905708314840),(1349,12617900177),(1352,12617883793),(1353,12322888959833724805134),(1357,1053944579467083944),(1358,5030646720749273539746775398924430),(1361,74357904041852894002430098),(1369,9335137998015349260457),(1371,1121530463808848041),(1372,1139547611231649980),(1373,9335137971073623384233),(1376,2072757),(1377,14631256142),(1378,6862999540671202861114),(1379,15704997984),(1381,15705301178),(1383,139103456174248),(1384,9335174031210683621558),(1385,14698029195),(1387,1139544862251368629),(1389,16912957547),(1390,128655344189494),(1395,1099011915513651410),(1397,1761422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2571229 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11e40af83c30b55 0xc448a8015082a 0x9140afc051034e 0xa6c01c8084836b) (w 0x69c0af81f3009a 0x1440da852d09d6 0x24543f689150062 0xe635086c88063)) (q (w 0x1d5c02b89eb0025 0xc5c2bf88fc809b 0x122c21b829102a6 0x116c2d540518eae) (w 0x13dc3f68952810b 0x19c00841538062 0x1f74121893482bf 0x1b520d3c4f70a1a))) (q (q (w 0x14820dac7210a82 0x1ea41f080ef00f6 0x53417b84070bde 0x29ac03dc29b0846) (w 0x9041bd834f0a0a 0x11fc1f481190886 0xe140098a37115a 0x27ac1388ad10aae)) (q (w 0x1e1c0a983bb00ce 0x137c0da86550e3a 0x53601881a709ee 0x1dec21f822515a1) (w 0x5320ecc4f70216 0x69c3c3854105ca 0xb920a6c03109be 0x7963c3803109be)))) (q (q (q (w 0x11fc1f4811900f5 0x3042f9837b0a0a 0x155c1c2801314d6 0x27ac12088d715a2) (w 0x1b4c0f285b900ce 0xeec0ec814d0c9e 0x69c0da878702a6 0x1ee01884f709be)) (q (w 0xd3c1a48ae702a9 0x69c3c3807b124a 0xc427b84df02a6 0x1132060c2e700f7) (w 0x137c27b88d702e2 0x11e41c982930062 0xfbc0c5414d80f6 0x20940f484310672))) (q (q (w 0x84c1c98549046e 0x54c060814d0042 0x26ac03d8293051e 0xe4c03d40c18062) (w 0x235c139844c829b 0x13dc26f81d7029a 0x155403d82930062 0xb143fc40c18182)) (q (w 0x1ec0608a6b029b 0x1014115407b8062 0x3063ab83e907da 0x26c0af838b0f85) (w 0x954018829d05f2 0x27ec36641558eae 0x108c15187ba834f 0xc42ec8573093e))))) (q (q (q (q (w 0xdec0b887ba836b 0x9fc0d581b507ba 0x6d644c83090062 0x6d2090c1210061) (w 0x69c32081530776 0x57a03dc24300f6 0x95414e809b0f86 0x144271852282a7)) (q (w 0x14601884f7086e 0x7520dac41f00f5 0x8f447e815902a2 0x15940448245046e) (w 0x195c4d541e58eae 0x1fb421f41f388f2 0x165411e839314d6 0x137c01b878707da))) (q (q (w 0x42c018807b036a 0x7de18486da83eb 0x7ee12984430a95 0xfb40f981f5089a) (w 0xdc36a85650f0e 0xc403d81b509be 0x15220fac07b07b2 0x7d417686d50486)) (q (w 0x162a0dac031036a 0xbb40f9827103f6 0x15941a78925079e 0xdc3c383ed07f6) (w 0x1504018807b09be 0x2b3c01b41b5836a 0x13dc26f807b11ae 0x22b20f9c031036a)))) (q (q (q (w 0x6d40f989d505ce 0xdc3c383ed09ee 0xf64018807b09be 0x1e6405e403780f6) (w 0xdc20f41b587da 0x44447e403780f6 0x3aa03dc113021a 0x30a0f9c0a70032)) (q (w 0x41405381f30486 0x1ddc1da80d7012e 0x116c16b8391006e 0x7d63ab825500f6) (w 0x1594044815907f1 0x1ec22d82d703ea 0x1020fac2550eae 0x35c08140418376))) (q (q (w 0xed43bb824510a2 0x95401b875705ae 0x116c0fa88fd083e 0x30448f41f580f6) (w 0x1d5c12a8423087e 0x6642e685ed0546 0xc4085822b0136 0xb5c20f83b10642)) (q (w 0x69c12a80370eae 0x133408a851683f7 0xe4c27b81fb07da 0x107c1d8803109c6) (w 0xdec1c7815f03ea 0x1d5c03d845b05ae 0x60a0fac255006e 0x226208ac4e3022a)))))) (q (q (q (q (q (w 0x14d432341838612 0x3fc26941fb8c5e 0xdcc1d988f70116 0x52419985a705ba) (w 0x115c090421387b6 0xd406541218eae 0x190402881828197 0xbf4181804d03f6)) (q (w 0xb340fa803109ee 0x8dc0654051834e 0x10c40aa40ad815a 0x7d4109815f0136) (w 0x13dc01b82550eae 0x19c47d40cb8062 0x34c01884f70242 0x48612a80370766))) (q (q (w 0x16f43e685a306c5 0xebc14d80cb00a2 0x1ec09083210662 0xdc0fa821302be) (w 0x1d5c16b803109ee 0x14612a83d904aa 0x32e32785350cc5 0x4861f681150369)) (q (w 0xf54210812b01f5 0x10ac344887f10d2 0x13dc24883ed05f2 0x1594090809a82ab) (w 0x1d5c0fa821302be 0xc427b803704aa 0x5540a9412180a2 0xa7409083b50eee)))) (q (q (q (w 0xdc12a875703ea 0x23f2090c0510062 0x7f42664153820e 0x9c06488fd09c6) (w 0x3ec3c88139003a 0x1a240aa8869019a 0x13dc24883ed0fa6 0x7d403d87570062)) (q (w 0x14412a8777076a 0xa34244401d806e 0x189a064c17b0f22 0xaec042404d809a) (w 0x84c03d82ab051e 0xdc27b875703ea 0x4e600e82550062 0x1e402a80a70055))) (q (q (w 0x4a432084230612 0x7d4109815f00f6 0xec419884f70eae 0x954018803700a2) (w 0x741158119034e 0x4a405382208253 0xd405680390262 0xdc028877703ea)) (q (w 0xd6009801d04aa 0xa6c17d89770639 0x5a40848179006a 0x124c22881151132) (w 0xcc43ab807b0916 0xc401b80510762 0x14a201ac13904aa 0x13dc47e843f09c6))))) (q (q (q (q (w 0xaa094c1f50062 0x47401980a700c2 0x1e44147891f0252 0x117c066817b0192) (w 0x7d403d8139006a 0xec401884f70eae 0x7412a803700a2 0x1541ac83008057)) (q (w 0x108c4f683090182 0x5a444c85290c82 0x13dc0848ab7048a 0x116409081f50062) (w 0x7d429340358eae 0x1441d884bd09ee 0x3260188255006e 0x15c0fd802f00e1))) (q (q (w 0x17c43eb818f00aa 0x5e400984810232 0x1e44536803902b2 0xd4064823d046e) (w 0x53c01583e9097a 0x7d4109815f00f6 0xec401884f70eae 0x69c12a803700a2)) (q (w 0x322015c01d0456 0x1e3c039402f8486 0xe421186411382 0x57c12284dd0a56) (w 0x9543ab81f50426 0x69c01884f7006e 0x2264234801d0456 0x85c0d8804c806b)))) (q (q (q (w 0x2b401c897703f6 0xd447e847b0536 0x122c00981151132 0xbc2338a5508ca) (w 0x84c0af807b0056 0xcc427b875703ea 0xc401b80510762 0x7411581a704aa)) (q (w 0xae0828152803b 0x1ddc00e802f8206 0x35c01b805104aa 0x14401b8255076a) (w 0x17f406088be803b 0xc042de881f114a 0x108c4f6830900aa 0x914479852b1132))) (q (q (w 0x7d43ab803109ee 0x2242b2812100a2 0xd600e8641034e 0x752026c1150179) (w 0x5640a8891b0162 0x138c25e88fd076e 0x1341f681e50a4e 0x742b28089006a)) (q (w 0x9543ab81f500a2 0x7601b803109ee 0x84162847103b1 0x13dc38f88890ef6) (w 0x116a01acab900d2 0x113446b806908ee 0xdc3e58181006a 0xc427b801d09be))))))) (q (q (q (q (q (q (w 0x19c0f440359596 0x1a422d82ef0eee 0x222433788d7006a 0x1f2c3c381810042) (w 0x13dc00e84df006e 0x116c46b40358062 0x11dc27b84df0f96 0xc400e8069006a)) (q (w 0x5340ec404d806e 0x13422682010ef6 0x2ae43e5803508e2 0xdc00e818100d2) (w 0x66200ec03109ee 0x1caa018c11f0fc2 0xd600e86df0a82 0x2c003800d0cf1))) (q (q (w 0x13616b8770806f 0x18b431e86270c65 0x15c0d8862680a3 0x1c626f88d680d3) (w 0x2412039c6670085 0x3d203dc00507b6 0x2b612e825f03be 0x26b2058c1cb104d)) (q (w 0x77c01040c18476 0x80422640c9802a 0x2ae43fc80711512 0xcbc1c4837280e3) (w 0x1db454040cd87b6 0x45619783db0f8e 0xf5c1998501126d 0x4a63c486648243)))) (q (q (q (w 0xa9a038c18100e1 0x4c624584711272 0x274a09cc26713ad 0x1f44c0866f0886) (w 0xd1c062407d89be 0x44454d40c5869a 0x9dc369414d821a 0x55644a85a682a7)) (q (w 0x5664a4812b1539 0x97a0b4c84508c1 0xecc47d8a4507ea 0x19b20bcc33307b6) (w 0x5ee07487f300c2 0x1ea0c0c3db11dd 0x2604433407b8a02 0x9640df8a210106))) (q (q (w 0x9f2041c1630926 0x52c4b3418390d6 0x281c13f88b5125a 0x9a4418414b891e) (w 0x63e03387270472 0x6d603380090965 0x124c0b48a591485 0x1840d4416982c6)) (q (w 0x35407f412b8256 0x1ee4458825f0256 0x219c0b1849314b6 0x224073412b82d2) (w 0x19c0f5808d01a2 0x99c0fc827a8353 0x1240da41a98352 0x6d607380e90da2))))) (q (q (q (q (w 0x3ac00c818f10a5 0x6d406a85c50da2 0x9f20c7c0890fee 0x6a60d4825b03da) (w 0x9a43dc872710a1 0x3542e2818f0352 0x63e04487f7036a 0x1ae0d8880500d5)) (q (w 0x17142dd80d70c45 0x9c420a88510496 0xf64451872704f6 0x245400a801d09de) (w 0x245400e84ef0cb2 0x2dc0c783d9002a 0x6a6393827e831f 0xb341dd860905fd))) (q (q (w 0x1c8a0dac3b90766 0x63c3af827b0fb6 0x9400f85f483ab 0x7660b188f4804b) (w 0x113a0f2c9b710f1 0x1e1440941ed9576 0x24cc4b081ec83eb 0x1d043c2818f0fba)) (q (w 0x113c13881d483db 0x7560c781b90366 0x63c095826b1485 0x7427781a88257) (w 0x4ae00a812b122a 0x2dc00a81ed1229 0x12ac18281b48353 0x1541308141005a)))) (q (q (q (w 0x28ac45c8a5d04ce 0x6a4521825902c6 0x4fc18d8741144e 0x63c00a8493016e) (w 0x4ae095870300ce 0x113a09fc1f50079 0x5f40c782670372 0x63c0b183c70256)) (q (w 0x4aa0a0c0b7002a 0x1cdc0a0891503aa 0x9f20a0c9070257 0x139c4d7418f84d6) (w 0x6e40d980bb1302 0x63e135818f037e 0x6fc0dc89b10175 0x7820d4c26b04fa))) (q (q (w 0x19c0c781a902ae 0x19c07a81e082af 0x63e087826b0fde 0x13941ca89130f11) (w 0x36412d855905ce 0x3d4121817f06ae 0x9ec13e89a7015a 0x43c13587ef0f82)) (q (w 0x2b60ab8089031e 0x2b442ab845500f9 0x19c26f89ab090a 0x1fb4056826b0fde) (w 0x1cd403486f880fb 0x1a7c39886bb0c72 0x2b41a0417f842e 0x49409540ad84d6)))))) (q (q (q (q (q (w 0x63e2c1812a824b 0x2b5a0d4c2cf14dd 0xe6c05641d589ce 0x7b630789d483c3) (w 0x7d61ba856306e1 0x4aa0fcc1bf04f9 0x52c4ff41fd896e 0xc34034414b84fa)) (q (w 0x1a9c3a1823280d3 0x8042b287f28403 0x185c08085e68403 0x97c10087890e86) (w 0x210a080c2610d4e 0x1664127420187b2 0x25444d41018202 0x52109c3d91086))) (q (q (w 0x2400280210f12 0x1ee03d812a842b 0x158c1d5842f0af5 0x8661f683db0406) (w 0x1bfa09ec13d1181 0x1f210dc7070a62 0x741ec826507b6 0x2824298874680fb)) (q (w 0x28a2110c21b0542 0x15c31741b7836e 0x50c2dc86cd0386 0x6a60c3827b0352) (w 0x16e402b81c90c5d 0x70e13582730d9a 0x3a405689df11f5 0x2bac25f84c10976)))) (q (q (q (w 0x19c0c381a90112 0x6a627281c300aa 0xf1c2da80430b5d 0x2b40338a6d0176) (w 0x2b120e4c27b0286 0x1b3402b862f1522 0x6a430842258386 0x1e7405d892d02e6)) (q (w 0x72413d80f50286 0x19c0e187ef044a 0x3e00786708287 0x4aa0b9c3330255) (w 0x13dc09541a98a02 0x7260ef812a8387 0x4aa0efc4cf0255 0x1e24095422587da))) (q (q (w 0x8c625f812a845b 0x4aa11ac4c90255 0x12bc0f54237897a 0x8ee257833e83d7) (w 0x4aa11ec4af0679 0xcdc09542418672 0x93e263812a848b 0x142a128c4ff0255)) (q (w 0x13840954253895e 0x79e0f3812a84af 0x219a12cc6670255 0x2354095425d895e) (w 0x9b626d812a84bf 0x4aa137c95d0255 0x1e34095427792ca 0xa2e2df812a84f3))))) (q (q (q (q (w 0x4aa146c7c30255 0x242c095429189ae 0xa7e484812a852b 0x2432151c4af0965) (w 0x12bc3d042a5895e 0xaae40c812a854f 0x4aa159c83b0255 0x291409542bb948e)) (q (w 0xb164f8812a8583 0x4aa163c9ab0255 0x25a409542c994be 0xb3e206812a8597) (w 0x4aa16bca830255 0xe8409542d994fe 0xb9e25785ba85bf 0x4aa175caa30255))) (q (q (w 0x1f9c09542ed95a2 0xbc625784ee85df 0x258a17ac4af1229 0x25e409542f7895e) (w 0xbee25786ce85f3 0x4aa180c9df0255 0x52409540438086 0xc1e491812a8293)) (q (w 0x4aa0b6c16d0255 0x734095430d8a2e 0xc3e221812a839b 0x4aa188c4af0779) (w 0x12bc3ce43158af6 0x62e0c5812a862f 0x4aa0b8c1710255 0x65409542038406)))) (q (q (q (w 0x1b6257806c832b 0x4aa09bc1370255 0x12bc05b409f813e 0x562578014816f) (w 0x69218cc7ff0255 0x1cc09541a5895e 0x28e051812a80e7 0x4aa0eec4af03b9)) (q (w 0x4e409540db81b6 0xc6e49f812a8273 0x4aa038c0710255 0x45409541298252) (w 0xc76467812a822b 0xb2066c0cd0255 0x554095402d895e 0x5e60bc812a82ab))) (q (q (w 0x4aa090c1210255 0x86409541d583aa 0x1f603e812a8433 0x5a2095c0610301) (w 0x3f407f81bf14de 0x124c06880d51236 0x974094418182c6 0xfec51b823314b6)) (q (w 0x60435384931192 0xffc42d432582c6 0x1664192803f02d2 0xc9609581630302) (w 0x52e24781bf0295 0x4ac06a832505c1 0x59409a412b8f4a 0x596249800300be)))))))) (q (q (q (q (q (q (q (w 0x19aa170c3091205 0x27ca192c8a315a6 0x22cc13f827b04e2 0x1a54316432b8dba) (w 0xcae326832b065b 0x17445a80b90edd 0x1594044882b037a 0xc9429986b88173)) (q (w 0x2e419586c912ee 0x2e6326832d0d7a 0x5a2192c4d50a29 0x1354289432b844a) (w 0xcbe0df813e865b 0xcc611c823f0015 0x4be0338281025d 0x1d12140c0ad0f91))) (q (q (w 0x24dc13d84fb00da 0x150c369899d04d6 0x2ac0738aeb00ce 0x39c153853b07b6) (w 0x1b614083db0156 0x31c0f981450075 0x2ac07383570186 0x3bc2f0403b87b6)) (q (w 0x14ec16842818c76 0x29e406b804f05ce 0x4c1ab80c30142 0xee405b42a786f6) (w 0x28411e8a790096 0xd3c15380e701d2 0x51404486590646 0xec14088510ebe)))) (q (q (q (w 0x9cc135855504e2 0xee036827b04fe 0x8f632e80ef0c7d 0x8e414082f10029) (w 0x1b401d823f0486 0x197c15f82a28077 0x111a036c0d5054a 0x135416042a78a86)) (q (w 0x1afc04e877507d2 0x1af41468307053a 0x5cc16a86c30ee2 0x1af43ee83cb079a) (w 0x175c3b585d30ed2 0x1b1c05c83bb07c2 0x2041a18198857f 0xb62040c7cf0612))) (q (q (w 0xa540a08301011a 0x236c35641998352 0x1d214ac3db02e6 0xc2c361862d0b36) (w 0xf8a03ac6bd0612 0x1aec05c80751202 0xaf435a804b008a 0xaec146866b053a)) (q (w 0xeec16682d7052a 0xecc12c88db0536 0x5cc1ed81a904be 0x6640a081e7053e) (w 0x7fa022c6bd07de 0x1d635e819902e6 0xc1c33585db0089 0xf6c46d83870576))))) (q (q (q (q (w 0x6640a081e702e6 0x3640cc41ff8d7a 0xafc02242598d7a 0x229c013837b083a) (w 0xb6416783db0576 0x7fc13686bb0d7a 0x9e0d4817304f2 0x9c33582c902f1)) (q (w 0x6640a081e703fe 0x9640d482790d7a 0x1341f7402780ea 0x6a435e83790552) (w 0x524013817307b6 0x19aa022c0af0576 0xecc027804501a6 0x1160b983db0292))) (q (q (w 0xe6403980d90071 0xe3435e80450fba 0x22c06b866a809b 0x104c1f7845700e6) (w 0xaec146831d0596 0xf6c0138045009a 0xa4c1fe88fe804f 0x27e407783e2808b)) (q (w 0x2da026c7390c8e 0x354152407387b2 0xce01980c280eb 0x602045c0d50fe5) (w 0x3a40758015004a 0x296c0cf402580e6 0x6fc50381f91456 0x84c3904179892a)))) (q (q (q (w 0x3440d6819d0a66 0x11433e8169055a 0x28dc348829307fa 0x22c24a882712ce) (w 0x99c0bc806100e6 0x5a42988a62808b 0x1140dc87e9146e 0x2b4012817904ce)) (q (w 0x19c18b827a808b 0x5a40c9827c82d3 0x960098025008a 0x19b2022c8a302f5) (w 0x1cfa0b4c0d301ae 0x25dc33e417983de 0x44c14088a315a6 0x1cbc2b18111021a))) (q (q (w 0xa5c14c87cb079e 0x1bec2b4817882f7 0x53405e87b3059a 0x19d41f085d3103e) (w 0x70c0d4873b0a0e 0x4341fd811304a2 0xf7c39785610222 0x444086811302f6)) (q (w 0x44c05d87cb0776 0x70a0a6c111021a 0x44c088814d145e 0xc2437d4179821a) (w 0x15841828a150e7e 0x28bc128417b8e5e 0x534088810d0226 0x4440a68a2e8303)))))) (q (q (q (q (q (w 0x1bea0c9c113021a 0x207c05e82cd05a6 0xf9429885d30e7a 0x64c0d486750a0e) (w 0xfec0bd81810e76 0x534348872f0ac2 0x5e40898111021a 0x5342998690817b)) (q (w 0x536089810d0222 0x228c4bb8ad30f89 0x44c0a687210502 0xa5c088810d0526) (w 0x2f439785630532 0x5361ec8806817b 0x4341fd84910051 0x1682014c0bd07fa))) (q (q (w 0x2f40898319019e 0x44403380bb07be 0x21ca05dc10d0226 0xa84184836b0a8e) (w 0x141c01486fb0e76 0x5c01f87430cea 0x1c8439e8321061a 0x14cc29883190b42)) (q (w 0x2f41ff83fb145e 0x43405d869100ce 0x23f439f81130222 0x2ec088810d0226) (w 0x1cf2014c945002f 0x2ec348848b0a62 0xa40898111021a 0x1d8a00bc72f002e)))) (q (q (q (w 0x70c03840298c32 0x1c600b829a807f 0x1f7205dc0170ee1 0x5c13740bd802e) (w 0x3600b800c819f 0x1a005c0170015 0x5c4404007802e 0x44600b8616821b)) (q (w 0xae2089c01712cd 0x5c16c4179802e 0x60600b858e82f7 0xbba0c9c01713d1) (w 0x5c183419d802e 0x6b600b8228833f 0x1dba0d7c017035d 0x5c18a41ef802e))) (q (q (w 0x7fe00b823283f3 0x28ea07ac01701e9 0x5c1584213802e 0x21600b80848453) (w 0x68201bc017006d 0x5c07041a1802e 0x60e00b818281c3 0x792041c0170105)) (q (w 0x5c10c41e5802e 0x4fe00b813e8433 0xcc2119c017065d 0x5c0cc4259802e) (w 0x2b1c0ab82c2802f 0x9f4135814a8333 0x14c4379414b837e 0x4941ed80ad04df))))) (q (q (q (q (w 0x1e6c056427980e6 0x123413c826f051b 0x9e618186e284df 0x652137c26f0245) (w 0x8640c982b7027a 0x123409283d90406 0x1bb411283ab04a2 0xf6c092413d84de)) (q (w 0xf6c1cd413d827a 0x9bc14886ec8327 0x80e2a086e6832b 0x4f4365819507b2) (w 0x7820cac53b027b 0x654365813d00e6 0x1ba20cac26f0dda 0x1bca0f0c35d0702))) (q (q (w 0x4f40ca82198a5e 0x1b2c29a86f2827b 0xc1421185f50f2e 0x102c202811700aa) (w 0x1eac2f6830305fa 0xa2414282830b9a 0x5c402081ac832b 0xdec37483810de2)) (q (w 0x1b9c0ec80da8083 0x14d4299800d0d96 0x1e5c25586f30376 0x101408b8423036e) (w 0x16942de88a50816 0x10402a80610606 0xd742458289050a 0x1061418287032a)))) (q (q (q (w 0x1bcc4de85350d95 0x108c0db81bf1346 0x22942058405022e 0x10418282fd0b7a) (w 0xa0c37286e302ca 0x1bac1048289050a 0xf6c5134041827a 0x10602080db8352)) (q (w 0x8620b8c53b0d95 0x5c40d6c25d05d2 0xcb2020c13d0082 0x129c09f81e50846) (w 0x1b9c0c484710356 0x150412686f10de6 0x122c365801d0a6a 0x9e402a814c82e3))) (q (q (w 0x2642f785c1050a 0x167c10681710422 0x17c43eb87690c2a 0x46414182890816) (w 0x4f437580410d2e 0xbcc047825a829b 0x21c437182fd060a 0x74c2f785c1050a)) (q (w 0x18542cf820d02e2 0x1bcc2f887d70ed2 0x102c0a686e70a66 0x1a5c14182890232) (w 0x23e09e86eb0082 0x6240d5826b027d 0x14cc379808f029e 0x8340b8814d0dce))))))) (q (q (q (q (q (q (w 0x1da43eb859f0c2a 0x1a5c08c840b0be2 0x1bac14482830082 0x122c3b3408f827a) (w 0x8240df821c829b 0x36a0a7c163027a 0x102c1058383035a 0xc1417e85bd114a)) (q (w 0xa0c0ca814f029a 0x1bac0478289050a 0x1dc1c1408f827a 0xc0c02a8aeb0112) (w 0x17bc2e785c1050a 0xa2434b81190816 0x1b8c09e86eb0506 0x1dc04786e280ef))) (q (q (w 0x15c4a08630811f 0xa0c17e8303060a 0x14d437986e3050a 0x46420585ef0b82) (w 0x23c36580410d2e 0x4f437582890506 0x1bb4091814b0083 0x2192020c0770082)) (q (w 0x1ba203bc2890506 0xa14141808f8eca 0x124403b86ea81b7 0x16f445285310dda) (w 0x4f404786e2827b 0x10437782850506 0x52e3d5808e827b 0xeec1bd82b50dd1)))) (q (q (q (w 0x27c1e583cd033e 0x1bac24880150336 0x2294142828300ee 0x10437780db0b7a) (w 0x1bcc056826b0dc6 0x70c2b3409f827a 0x14cc1ec86e6827b 0x14bc09e86f0829b)) (q (w 0xa0c18487d90702 0x27c3748287050a 0x1b9405686f3029a 0x1a5c02086ef0dc6) (w 0x53e05b831a829b 0x1bac2de88a500ed 0x53c1eb828d01b6 0x5c602086ef013e))) (q (q (w 0x176c06781550229 0x1dc37686eb044a 0x1d942de88a50a62 0x14bc0d481730dd2) (w 0xf5c1b481710de6 0x1bbc1428283029e 0x1b8c0a6809f0082 0x1704047409f8d2e)) (q (w 0x1dc067c5ef011f 0x80c00b82250dd6 0x1a5c10482850506 0x1bb436580410dde) (w 0x1b2c29d809f0246 0xa0c0f04077813e 0x173208ac6e5050e 0x1bc4091c1150296))))) (q (q (q (q (w 0xa141418077003a 0x1b8c04f80410dde 0x1bc4067809c80ef 0xa241428283003a) (w 0x1b8c02086ef0dd6 0xa14141808e813b 0x23e37180410dde 0x1842d280d10251)) (q (w 0x1dc10485f502ca 0x17bc2058117013a 0x1bac1418289011e 0x23e298852f0dda) (w 0x27404781570de5 0x55c03b408f80ee 0x14ec365852f0de6 0x46c1098942813b))) (q (q (w 0x58c17682df132a 0x89412884950656 0x1eac06d86e2813f 0x1b9c00b81150b9a) (w 0x1b2c00e85410de2 0x1bbc1048225013e 0x8b204fc0770082 0x48a067c07703fe)) (q (w 0xa14141884307ae 0x36437180410dde 0x33c0018159046a 0x1dc12884950de2) (w 0x1f40c740418082 0x32429e86e70082 0x27c376813b0042 0x1dc0478495013a)))) (q (q (q (w 0x10403386b28083 0x1de0d784a88083 0x2dc1ed815b05e9 0x266435381ee80fb) (w 0x23e24981630626 0x11dc22a827700e1 0xdcc12280fa80e3 0x6a405d80a503e2)) (q (w 0x2dc0b383db051e 0x1c4021887c813b 0x1c604e80b70eba 0x49a04ec1770301) (w 0xe74170409f8212 0xf0402640318062 0x4343ab404d8cc6 0xaa407e80dd009e))) (q (q (w 0x5ec46c83790122 0x6a40cd802102e6 0x221c0b4404f87b6 0x4c44994045808a) (w 0x2ee04c85ca814b 0x3cc07b86a90cfd 0x29605280e0819f 0x1c63ae807114dd)) (q (w 0x50203dc0b500f5 0x1c6038817311d2 0x10c3ae826b0341 0x2dc4e280710392) (w 0x2d60e1832680e3 0x1400488f71039 0x1445d889c81b7 0x3ce3fa80e19146)))))) (q (q (q (q (q (w 0x144e281291139 0x228c05b88a30012 0x386079808901c2 0x2038c0711139) (w 0x10404040018082 0x2060d480cc8083 0x1892066c3db1239 0x124c04f40f380ce)) (q (w 0x1d7c4ad8690813f 0x3de07588330112 0x16443d4804d0e71 0x191c02a81b1031a) (w 0x1fa2026c74f0232 0x152c06081ab0c4e 0x207c2e983e50052 0x19c364871b1526))) (q (q (w 0x22c2b281348213 0x4c05387b512e2 0x15402b80e501ee 0x22e3a780670212) (w 0x174c1f2801d0051 0x35c0964029903e 0x3a405087b502ca 0x1cb2050c88701d6)) (q (w 0x4c05083d90a82 0x2a4c17e805513ea 0xc2c04586e10052 0x82438d82a10806) (w 0xa403386c88053 0x194407786328053 0x25ac236825c8117 0x8a401980068143)))) (q (q (q (w 0x27ac0cc4033815e 0x18c0908042815f 0x3641f9801681cb 0x11c033804301ca) (w 0xc6c1ed879f15d6 0x1d7c14080ae81cb 0xce04b8032815f 0x2bc03180f7800a)) (q (w 0x20407287c10146 0x2bac02380ab0352 0x26d2051c3db0f3e 0x21c0068827047e) (w 0x8a44288006801b 0x1e7c575804700c6 0xec3e0808787b6 0x217a01dc0a31582))) (q (q (w 0x221c00680df14f2 0x2ac01d812b0fb6 0xf6c3cf8aeb008e 0x50406f403b9582) (w 0x3fc33681e90a76 0x33415386dd001a 0x2ac0338ac10076 0xf6c3cf8aeb008e)) (q (w 0x504299858a8077 0x3fc3da80fd0206 0x3343cf8047001a 0x28e1ed80ab15d6) (w 0x2cc08288eb04a9 0x3343cf80470146 0xaca051c3db15d6 0x37a057c0ff01fa))))) (q (q (q (q (w 0x24842c940cd925a 0x13422981910a66 0x66c03881b10736 0x19c066821708c6) (w 0x28c090800500aa 0x184009879f008e 0x6a45758377071e 0x204002803307b6)) (q (w 0xa043db40058156 0x2bac023800d0206 0xf6c05580a30f3e 0x19c05c803b000a) (w 0xe3c0c281de801b 0x414122809102da 0x19c05c8005001a 0xec3cf8aeb008e))) (q (q (w 0x130a002c3db0352 0x31c061838d03e6 0xf6c45a827b040a 0x8e408580ab15d6) (w 0x1601d807d000a 0x8ea006ca3d01e9 0x64c0274033818a 0x13608380ae8077)) (q (w 0x17ea027cad30479 0xf6402780d9121e 0x1405681e704ca 0x3ca027c0150042) (w 0x1c63c38acb01b6 0x992027c021009e 0x150436c819b015a 0x1c4010407d8e4a)))) (q (q (q (w 0x22bc1038a6280e3 0x17ea048c27b0a4e 0x242049c0470126 0x90c2a5827b02fa) (w 0x1e7c1bb80928123 0x1c4c1ed8aeb128e 0xdec04887550702 0x1c612380708123)) (q (w 0x1b453188510bf5 0x70c13d81eb02fa 0x19c121854b0182 0x7d2036c5630fee) (w 0x17ec01180190066 0x1e7c0d480d501b2 0xe043898aeb0156 0x158c3fb806d0eaa))) (q (q (w 0x1f200cc37b0122 0x1c436c80e701b2 0x4440c14023814e 0x8c2b280891066) (w 0x298a011c0710db2 0x20cc4ad81830372 0x992019c5650112 0x12c38980ad0b96)) (q (w 0x39c074879f0132 0xcc3fb85fb01aa 0x1c436c80190046 0x88c1924019809e) (w 0xce18980128047 0x4a000c00111e1 0x6cc04f404f811e 0x374080406d80ce))))))))) (q (q (q (q (q (q (q (w 0x952038c5e302c2 0x1f6c12a407d9582 0x1cc3af807d033a 0x70403b407d8112) (w 0x1d7c41981f8811f 0xf6c2b1807d12b6 0x1c12039c08900e6 0x1ca03ec31f00fe)) (q (w 0x170c37b407387b2 0x71c55985b88113 0x1fc412480bd1266 0x1f43ad409188e2) (w 0xa4323407d80fe 0x157411b89928053 0x23741d8847110f2 0x1e1401e8077017a))) (q (q (w 0x1cc238828b0916 0x1b7c29a8762807b 0x1804020883480ef 0x1b3203fc3810bfa) (w 0x5d409f409383ee 0x27e4c9887112d6 0x28e238855110d9 0x4ca057c1990025)) (q (w 0xbd4049830b0122 0x95c2e44091802a 0x6600c87328127 0x29a205ec75f0e75) (w 0x7f405140c58ebe 0x289c119808f03ca 0x11c4145848b037e 0x1a4317408f80e6)))) (q (q (q (w 0x3ca051c6d70d9a 0x256155818b012a 0x9fc45a816f0225 0x31e3f682f7037e) (w 0x1cc45188870ba1 0x28c043815e819b 0xf7c3af882b0026 0x14ec3c182f11582)) (q (w 0x31a043c2f5003a 0x9f2051c48b0fe2 0xbd2063c8b504ea 0x21e12e80870146) (w 0x1cc006810f0cb1 0x17602e868c801b 0x178a06dc07301c5 0x14ec02240df910e))) (q (q (w 0x24bc24e404580e6 0x16c17f842d059a 0x39c075816900aa 0x5a40da40e380e6) (w 0x9fc56080a70286 0xc8425a820f0446 0x34071809906be 0x1f3c2b980450026)) (q (w 0x174c2ec859f103e 0xbec048811f0bbe 0xfdc44b853b0f06 0x1cc1cd815f0922) (w 0x2892006c2f5010e 0x343e4404580e6 0x2b3c0f68a36801b 0x2463f8846d0146))))) (q (q (q (q (w 0x28e03989770651 0x2406b82dd0349 0x1cc443400980e6 0x3404882f481c7) (w 0x3600a80b7010e 0x9f2043c06707a5 0x6fc04388b5013a 0x72c56789d4810f)) (q (w 0x1d7c33d409183fa 0xf340558178813b 0x5cc18d84570292 0x1cc03381a9002e) (w 0x1b456080c4802f 0x20ac5608a68818b 0x4c2fc86330dba 0x5c0af8381018a))) (q (q (w 0x1c0438281a7084a 0x3b2072cac30dfa 0x2f2076c3810082 0x33c07680bd9582) (w 0x174c2eb87690ed6 0x1b40668381023e 0x3d61cb806702ca 0x2ee06d80d70175)) (q (w 0x8fc42881030496 0x24a207ec0731146 0x1cec36e82e50046 0x3b41c08ac101fa) (w 0x175c3b4876b019e 0xe041cb811f0ba6 0x25dc2e8402381ea 0x410b80cf95a6)))) (q (q (q (w 0x1b6c342874903a2 0x57c1c0802301c2 0x1cc00680e5002e 0xdc07b81028047) (w 0x2ac3e080db0102 0x1ee560804300f6 0x16a401886770081 0x57c1c082a10a1e)) (q (w 0x11fc184842500f6 0x340728023113a 0x1cc0b280de8047 0x1b7441585068063) (w 0xc400980690c8a 0xa840008ac11146 0xd4184801702be 0x1b7c3a6868b0eb6))) (q (q (w 0x3407280670046 0x6a40b982ae8047 0x1a3c020403580e6 0x126c2d485d30a8a) (w 0xd40af83810962 0x8ac1cb8309084a 0x8c12a80771132 0x272011c00d01ca)) (q (w 0x20ac53b4035830e 0x2b0401a817f0dba 0x5c0af803580ce 0x1b4c0a986410a6a) (w 0x26ea00bc00d0046 0x76c1638acf061e 0x7400b4023812a 0x5e039800d0522)))))) (q (q (q (q (q (w 0x23c01e8091013d 0x2b3c0e58a32807b 0xf405281fd13aa 0x1cc237848b08e2) (w 0x7ec40f89f4807b 0x69c05189770ba6 0xb7405d404180e6 0x104015407b80e6)) (q (w 0x21c009807b1146 0x8ac03b83810162 0x57c245813d024a 0x5c01e846f0352) (w 0xf43208073001a 0xf412a800d002e 0x33a006c00d002e 0x5e03982170612))) (q (q (w 0x3444280f30041 0x18ea006c00d0f0e 0x27aa015c275129a 0x6e03980670036) (w 0x106006806703b9 0x43ef80230169 0x1ac4013815f0542 0x19c35f86bb0cd2)) (q (w 0xa4401c8067070a 0x1ad435d86af0082 0x60398067001a 0x2b3c2ee81d704f5) (w 0xf400d82f70142 0x19c3f687f108e2 0x19c00680010072 0x6033800d15ba)))) (q (q (q (w 0x3aa006c0730acd 0x1cc073401b80e6 0x9e03980e88047 0x97a01cc0730fed) (w 0x1cc237404180e6 0x206039812480f7 0x25da043c0730521 0x1cc49e408f80e6)) (q (w 0x25603989ea8123 0x89a04ec073144d 0x1cc188409f80e6 0x28e039815c8143) (w 0x5aa052c0730589 0x1cc09e40b580e6 0x2ee21289c080e7 0x124c45180e3043d))) (q (q (w 0x6f400940cf808a 0x37e249801281b7 0x4a072c1630025 0x18400940e7823a) (w 0x18e0c3806280c3 0x4a02fc05f0025 0x61c49440e98366 0x3b6152801281d7)) (q (w 0x4a071c0e30025 0x213c00940f39236 0x3de089801281eb 0x4a07ec9830025) (w 0x234c0094095812a 0x27604e80128203 0x732083ca8b0025 0x27c0094109830e))))) (q (q (q (q (w 0x42e3328012813f 0x4a086c1ff0025 0x294009410f8ebe 0x2d605a8012814b) (w 0x4a088c1290025 0x61c0bf40838106 0x4560c3812e8227 0x4a08bc9710025)) (q (w 0x4ac009411b82ca 0x1d603a8012823b 0x4a090c1570025 0x1b4009407180e2) (w 0x316062801280db 0x4a018c0310025 0x334009405d80ba 0x2f605e8012819b))) (q (q (w 0x4a022c0450025 0x1445e4013819e 0x209c1398280819f 0x3da091cac104fa) (w 0x36c4f080e704e2 0x17604f805d020e 0x109407b807f124d 0x2b0401a80cd01e2)) (q (w 0x228c018810f01c6 0xe5c033811b0a86 0x37c036805d042e 0x94c03680cf017a) (w 0xc60028067012a 0xc40878ac1006d 0xc6000806d018a 0x29a42f180bb0ba1)))) (q (q (q (w 0x228c560808f1056 0x27da02ec6dd15a6 0x17442838769002e 0xd402e8a690bc6) (w 0x228c560808f1056 0x1436e8ad30a86 0x194200bc001019e 0x7142f1403581de)) (q (w 0x189a007c00f0ba2 0x6c09180550356 0x22c150800f014e 0x3e4518119019e) (w 0x6ac313803500a1 0x35c013812300aa 0x44c0678067001e 0x33c0338017042e))) (q (q (w 0x16da007c0310002 0x5e56988a3011e 0x5c31e80ef0cb5 0x3e000800f0e62) (w 0x1b74560882b006d 0x22740348520802f 0x406780171586 0x3e018800f08fe)) (q (w 0x2b4c451808f005d 0x1a40fd4017801e 0x5c0098899034e 0x8ac0078001019e) (w 0x3e0078255001e 0x19c03d82530079 0x4e0078001000a 0x5e05f8101018d))))))) (q (q (q (q (q (q (w 0x34c08181050055 0x19400d802300b6 0x6e0e788b515a6 0x1dc1b083810c81) (w 0x8442ce85cf0136 0x9fc111801b0132 0x6e00080cf039e 0x19040fd80ef0195)) (q (w 0x400b81190036 0x4c12a8013001e 0x3e00e80130456 0x3c3c380010152) (w 0x228c047866c801f 0x2429d87c90bfe 0x3c0438001000a 0x260078087016e))) (q (q (w 0x7a40294013802a 0x19c00080cf110a 0x24007808103aa 0x2b6c00487870026) (w 0x2004c0090032 0x603380090172 0x263b9898f007d 0x62a007c0290e9d)) (q (w 0xb410040098012 0x4353826101da 0x560e480008027 0x200bc2670001) (w 0x394000401b82ce 0xa61168000803b 0x2015c0dd0001 0x354000402d81b2)))) (q (q (q (w 0xc60688000805f 0x201ac25b0001 0x9ac000403784c2 0xfe1348000807b) (w 0x201cc0390001 0x24b400040518c3e 0x176076800080a7 0x2032c0f50001)) (q (w 0x22ec00040698166 0x1de084800080db 0x203fc65f0001 0x434000408b8216) (w 0x2a60d180008137 0x2019c0330001 0x78c00040b3826e 0x2ee15180008173))) (q (q (w 0x205ec0c90001 0x44400040bf8272 0x20e0418000818b 0x2056c0ad0001) (w 0x30400040c7842a 0x32644d80008183 0x2065c1170001 0x1d400040cd823a)) (q (w 0x96012800080eb 0x2068c1210001 0x1c4000404f809e 0x1ce400787068003) (w 0x1c607c86b8801f 0x34e06f886900c9 0x176069805d00c9 0x37c04a80730ef2))))) (q (q (q (q (w 0x66c063800880cb 0x97402e40d5816e 0x1ee0e1807a80bb 0x22c05d808d0045) (w 0x236016801d0117 0x1d404688850141 0x1d605b80cd005a 0x46c0628061009d)) (q (w 0xe0405a8000809f 0x26c1004001805a 0xb401080bd049e 0x2744e140218ac2) (w 0xd743e785d3023e 0x86c13682210642 0x104063800101a2 0xfbc06680110042))) (q (q (w 0x2bc03a802d009e 0x603a802d009e 0x1edc08181050501 0x9c442806101fa) (w 0x13c0008045013e 0x157a000c075005a 0x28dc23c81510e52 0x2b3c01a80150462)) (q (w 0x1cac2998762802b 0xcc00a80828043 0x3cc06980ff00c2 0x7408d804f0062) (w 0x56000807501be 0x400a80d104c9 0x22c027400180ce 0x32a00ac02d003a)))) (q (q (q (w 0x540168013110a 0x7601680268027 0xa412080cb0191 0x4c00e805f0402) (w 0xb405a8015005a 0x5602e804e8027 0x541f780d504c9 0x2200ac0130002)) (q (w 0x992004c06507de 0x2dc0e18009012a 0x33400080150062 0x84a000c0670026) (w 0x2004c017007e 0xfc13e4013814a 0x4009802501d2 0x3ec05d4001819a))) (q (q (w 0x8c00f80628027 0x1640134015804e 0x2ec0248026803b 0x4e01c80670026) (w 0xc00a805b004d 0x2da009c0010026 0x209a009c013005a 0x19c08a8009032e)) (q (w 0x260118027003e 0x7e200ac0fb006d 0x3040e1806905c6 0x960098086803f) (w 0x23c036801d0ba1 0x1fac175403181c2 0xb407d802901fe 0xbe2019c013005e)))))) (q (q (q (q (q (w 0x23c0d48aeb00b2 0xd6009807b0072 0xcc00e80290029 0xe40478013006a) (w 0xb45698076802b 0x99404780130002 0x9ec3e08050806b 0x4c0548043007a)) (q (w 0x2a01bc03d015a 0x2e009802b017e 0x1e200bc017107d 0x114c0c88021084a) (w 0x1d72015c0670002 0x1984231819100d6 0x401b8067078a 0x3ec01480c8807b))) (q (q (w 0x8c05380390026 0x51c20e4029805a 0x26000827f0012 0x640048531001d) (w 0x93c11a82ad0122 0x32405180b9051e 0x2c12c80490096 0xfc053802915a6)) (q (w 0x2a401187a5004e 0x660098037005a 0x11c081806f0099 0x40d48aeb0f4a) (w 0x8e04780390026 0x64020c02504c9 0x4c00f4043806e 0x10942f489c0803f)))) (q (q (q (w 0x224229802100fa 0x7c03880430cc2 0x19c01880230022 0xdc00c83c50002) (w 0x2ac009803a8043 0x645758055007a 0x6413240238042 0x14cc31b4031806e)) (q (w 0xc4012800f007a 0xdc00c80210046 0x161c193400f8002 0x93c04882ad0012) (w 0x28c05c8235051e 0x964024804b0192 0x9c01f80030016 0xdc01680a90052))) (q (q (w 0x3c00280010026 0x13407d87ea8007 0x7c019801d01fe 0xe4009808f006a) (w 0xc0204005800a 0x18842a64009806e 0x119450485d508d2 0x8c404c88e507ba)) (q (w 0x1fc1bd82db09aa 0x21429280c30036 0x98c4288103115e 0x3ac0a28147012e) (w 0x152c049858704f6 0x70c03982430182 0x6601c80130002 0x118c3ae80570055))))) (q (q (q (w 0x44c00c80890002 0xf1400282170012 0x400780cf0006 0xa2001c03700ce) (w 0x5413240058016 0x2c40298005006e 0x1c03140098006 0x2bac006802f0166)) (q (w 0x4c00081a90f4a 0x7e2003c0530162 0x2e00981c30182 0x118c229822f0651) (w 0x401b86610112 0x4c04080670022 0x1400480070016 0x600180b100a6))) (q (w 0x400b828114ed 0xc05880530012 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h55 h59 h61 h76 h78 h79 h95 h96 h97 h103 h112 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u76 Z809 76) 79) 96)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2571229 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1325 82),(R u98 (R u82 Z2587 82) 98),Z3828⟩,⟨(R u1 Z421 1),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2795,Z4006⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1983 u47 47) u55 55),(R u127 Z3056 127),(R Z4110 u103 103)⟩,⟨(R u82 Z1120 82),Z2229,Z3491,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1393 u95 95),Z2646,Z3874⟩,⟨(R u79 (R u76 Z539 76) 79),Z1763,Z2898,Z4026⟩,⟨Z951,Z2064,Z3117,Z4126⟩,⟨(R Z1176 u95 95),Z2304,Z3591,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 Z1438 96),Z2697,Z3914⟩,⟨(R u76 Z599 76),(R u98 Z1837 98),Z2948,Z4045⟩,⟨(R u82 Z1000 82),Z2117,(R u63 (R u61 Z3140 61) 63),Z4148⟩,⟨Z1218,Z2332,Z3686,Z1218⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1499 u95 95) u125 125),(R Z2748 u125 125),(R Z3959 u78 78)⟩,⟨(R u79 Z761 79),(R (R Z1901 u97 97) u103 103),Z2994,Z4064⟩,⟨Z1063,(R (R Z2195 u47 47) u59 59),(R u127 Z3257 127),Z4166⟩,⟨Z1273,(R (R Z2458 u47 47) u64 64),Z3765,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1341,(R (R Z2619 u55 55) u59 59),Z3832⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1669 1) 34),Z2805,Z4012⟩,⟨(R u82 Z906 82),Z2019,(R u127 Z3063 127),Z4114⟩,⟨(R (R Z1151 u31 31) u55 55),(R u76 Z2253 76),Z3536,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1421 96),Z2655,Z3899⟩,⟨(R u79 (R u76 Z544 76) 79),Z1792,(R Z2909 u128 128),Z4030⟩,⟨Z961,Z2085,Z3121,Z4130⟩,⟨(R Z1181 u95 95),Z2311,Z3632,(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),(R u61 Z1454 61),(R u61 Z2708 61),(R Z3942 u78 78)⟩,⟨(R u76 Z615 76),(R u98 Z1841 98),Z2958,Z4049⟩,⟨(R u82 Z1010 82),(R u98 Z2148 98),(R u61 Z3185 61),Z4154⟩,⟨(R u96 Z1225 96),Z2345,Z3716,(R u96 Z1225 96)⟩⟩,⟨⟨Z361,(R u96 Z1528 96),Z2753,Z3983⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R u34 Z1922 34),Z3001,(R Z4085 u112 112)⟩,⟨Z1070,Z2200,Z3317,Z1070⟩,⟨Z1282,Z2488,Z3784,Z1282⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z1366 u31 31) u59 59),Z2627,Z3849⟩,⟨(R u65 Z449 65),(R u98 Z1736 98),(R u127 Z2843 127),Z4016⟩,⟨(R u82 Z912 82),Z2028,(R (R Z3092 u59 59) u64 64),Z4118⟩,⟨Z1156,(R u76 Z2265 76),Z3542,Z1156⟩⟩,⟨⟨Z174,(R u96 Z1427 96),Z2681,Z3904⟩,⟨(R u76 Z548 76),Z1799,(R u61 Z2917 61),Z4034⟩,⟨Z965,Z2096,(R u63 (R u61 Z3126 61) 63),(R Z4135 u112 112)⟩,⟨Z1192,(R Z2323 u125 125),Z3641,Z1192⟩⟩,⟨⟨(R u65 Z239 65),(R Z1468 u31 31),Z2730,(R (R Z3949 u78 78) u103 103)⟩,⟨(R u79 Z656 79),Z1866,(R Z2963 u125 125),Z4055⟩,⟨Z1025,(R u98 Z2157 98),Z3221,Z4158⟩,⟨Z1231,(R (R Z2378 u78 78) u112 112),Z3756,Z1231⟩⟩,⟨⟨(R Z400 u80 80),(R u96 Z1539 96),Z2781,(R Z3994 u103 103)⟩,⟨Z830,(R u98 Z1942 98),Z3015,Z4099⟩,⟨(R u18 Z1089 18),Z2218,Z3333,(R u18 Z1089 18)⟩,⟨(R u18 Z1290 18),(R Z2538 u97 97),Z3792,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1388 u95 95),Z2642,Z3861⟩,⟨Z512,(R u98 Z1742 98),Z2859,(R Z4022 u103 103)⟩,⟨Z935,(R (R Z2058 u103 103) u112 112),Z3099,Z4122⟩,⟨Z1162,(R u61 Z2282 61),Z3575,Z1162⟩⟩,⟨⟨(R u76 Z187 76),(R u96 (R u76 Z1432 76) 96),Z2691,(R Z3909 u112 112)⟩,⟨(R u79 Z555 79),(R u98 Z1827 98),Z2941,Z4040⟩,⟨(R u18 Z981 18),Z2109,(R u63 (R u61 Z3136 61) 63),(R Z4140 u112 112)⟩,⟨(R u96 Z1213 96),(R Z2328 u125 125),Z3670,(R u96 Z1213 96)⟩⟩,⟨⟨(R u79 Z328 79),Z1490,Z2739,(R Z3954 u78 78)⟩,⟨(R u79 Z660 79),Z1887,Z2977,Z4060⟩,⟨Z1053,(R u98 Z2163 98),(R (R Z3225 u125 125) u128 128),Z4162⟩,⟨Z1262,(R u127 (R u79 Z2424 79) 127),Z3761,Z1262⟩⟩,⟨⟨(R Z404 u80 80),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2788,Z3998⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1950 98),(R u127 Z3049 127),(R (R Z4105 u103 103) u112 112)⟩,⟨(R u82 Z1108 82),Z2222,Z3397,(R u82 Z1108 82)⟩,⟨(R u82 Z1316 82),(R u34 (R u18 Z2561 18) 34),Z3817,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1329 82),Z2594,Z3829⟩,⟨Z429,(R u34 (R u1 Z1663 1) 34),Z2799,Z4008⟩,⟨(R u82 Z901 82),(R (R Z1984 u47 47) u55 55),(R u127 Z3057 127),(R Z4111 u103 103)⟩,⟨(R u82 Z1121 82),Z2235,Z3495,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1394,Z2647,Z3875⟩,⟨(R u76 Z541 76),Z1765,Z2901,Z4027⟩,⟨Z952,Z2065,(R Z3118 u128 128),Z4127⟩,⟨(R Z1177 u95 95),Z2306,Z3596,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z226 65),(R u96 (R u76 Z1439 76) 96),Z2699,Z3915⟩,⟨(R (R u76 Z612 76) u80 80),(R u98 Z1838 98),Z2952,Z4046⟩,⟨(R u82 Z1007 82),(R u34 Z2125 34),Z3177,Z4150⟩,⟨(R u96 Z1222 96),Z2333,Z3703,(R u96 Z1222 96)⟩⟩,⟨⟨(R Z349 u103 103),Z1500,(R Z2750 u125 125),(R Z3960 u78 78)⟩,⟨(R u79 Z768 79),Z1905,Z2995,(R Z4079 u103 103)⟩,⟨Z1064,(R (R Z2196 u47 47) u59 59),(R u127 Z3258 127),Z4167⟩,⟨Z1274,(R (R Z2459 u47 47) u64 64),Z3771,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1349,(R (R Z2620 u55 55) u59 59),Z3842⟩,⟨(R u65 Z443 65),(R u34 Z1723 34),(R u127 Z2834 127),Z4013⟩,⟨(R u82 Z907 82),Z2020,Z3068,(R Z4115 u112 112)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2257,Z3538,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z139,Z1424,Z2678,Z3900⟩,⟨(R u79 (R u76 Z545 76) 79),(R (R Z1793 u97 97) u103 103),(R Z2910 u128 128),Z4031⟩,⟨Z962,Z2089,(R Z3122 u128 128),Z4131⟩,⟨Z1182,Z2313,Z3635,Z1182⟩⟩,⟨⟨(R u65 Z233 65),(R u61 Z1456 61),(R u61 Z2717 61),(R Z3943 u78 78)⟩,⟨(R (R u76 Z616 76) u80 80),Z1850,(R Z2959 u125 125),Z4051⟩,⟨(R u82 Z1011 82),(R u98 Z2151 98),Z3194,Z4155⟩,⟨(R u96 Z1226 96),Z2361,Z3719,(R u96 Z1226 96)⟩⟩,⟨⟨Z377,(R u96 Z1530 96),Z2767,Z3984⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R u98 Z1932 98),Z3003,Z4091⟩,⟨Z1071,Z2201,Z3325,Z1071⟩,⟨Z1285,Z2513,Z3787,Z1285⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1367 u31 31) u59 59),Z2632,Z3854⟩,⟨(R u65 Z450 65),(R u98 Z1737 98),(R u127 Z2847 127),Z4017⟩,⟨(R u82 Z914 82),Z2031,(R (R Z3093 u59 59) u64 64),Z4119⟩,⟨Z1158,(R u76 Z2269 76),Z3543,Z1158⟩⟩,⟨⟨(R u76 Z175 76),(R u76 Z1428 76),Z2682,(R Z3906 u103 103)⟩,⟨(R u79 Z550 79),(R u34 Z1815 34),(R u61 Z2918 61),Z4036⟩,⟨Z966,Z2102,(R u63 (R u61 Z3127 61) 63),(R Z4136 u112 112)⟩,⟨(R u96 Z1210 96),(R Z2325 u125 125),Z3652,(R u96 Z1210 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),Z1478,Z2732,(R Z3950 u78 78)⟩,⟨(R u79 Z657 79),Z1867,(R Z2964 u125 125),(R Z4056 u112 112)⟩,⟨Z1037,(R u98 Z2158 98),Z3222,Z4159⟩,⟨Z1235,(R (R Z2379 u78 78) u112 112),Z3758,Z1235⟩⟩,⟨⟨(R Z401 u80 80),(R u96 Z1541 96),Z2782,Z3995⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),Z3016,Z4101⟩,⟨(R u18 Z1095 18),Z2219,Z3335,(R u18 Z1095 18)⟩,⟨(R u18 Z1303 18),(R Z2539 u97 97),Z3810,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1389 u95 95),Z2643,Z3862⟩,⟨Z528,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2880 u55 55) u64 64),Z4023⟩,⟨Z948,(R (R Z2059 u103 103) u112 112),Z3101,Z4123⟩,⟨Z1165,(R u61 Z2284 61),Z3577,Z1165⟩⟩,⟨⟨(R Z190 u66 66),(R u96 Z1433 96),Z2692,Z3911⟩,⟨(R u79 Z556 79),(R u98 Z1828 98),Z2942,(R Z4041 u112 112)⟩,⟨(R u18 Z986 18),(R Z2112 u97 97),(R u63 (R u61 Z3137 61) 63),Z4142⟩,⟨Z1215,Z2329,Z3680,Z1215⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1495 u95 95) u125 125),Z2742,(R Z3955 u78 78)⟩,⟨Z663,Z1888,Z2978,Z4061⟩,⟨Z1057,Z2170,(R (R Z3226 u125 125) u128 128),Z4163⟩,⟨Z1264,(R u127 (R u79 Z2427 79) 127),Z3762,Z1264⟩⟩,⟨⟨(R Z405 u80 80),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2789,(R Z4000 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1955,(R u127 Z3050 127),(R Z4107 u103 103)⟩,⟨(R u82 Z1109 82),Z2223,Z3403,(R u82 Z1109 82)⟩,⟨(R u82 Z1319 82),(R u98 (R u82 Z2577 82) 98),Z3823,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1331 82),(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨(R u65 Z434 65),(R u34 (R u1 Z1666 1) 34),Z2802,Z4009⟩,⟨(R u82 Z902 82),Z2011,(R u127 Z3061 127),(R Z4112 u103 103)⟩,⟨Z1126,Z2240,Z3496,Z1126⟩⟩,⟨⟨(R u65 Z128 65),Z1398,Z2652,Z3881⟩,⟨(R u76 Z542 76),Z1780,(R Z2906 u128 128),Z4028⟩,⟨Z953,Z2068,(R Z3119 u128 128),Z4128⟩,⟨(R Z1179 u95 95),Z2307,Z3613,(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z227 65),(R u76 Z1440 76),Z2700,Z3916⟩,⟨(R (R u76 Z613 76) u80 80),(R u98 Z1839 98),Z2953,Z4047⟩,⟨(R u82 Z1008 82),(R u34 Z2128 34),(R u61 Z3182 61),Z4152⟩,⟨(R u96 Z1223 96),Z2339,Z3704,(R u96 Z1223 96)⟩⟩,⟨⟨Z353,Z1508,(R Z2751 u125 125),Z3981⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u34 Z1910 34),Z2997,Z4081⟩,⟨Z1065,Z2197,(R u127 Z3260 127),Z1065⟩,⟨Z1277,(R (R Z2460 u47 47) u64 64),Z3773,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1363 u31 31) u59 59),Z2623,Z3847⟩,⟨(R u65 Z446 65),(R u34 (R Z1729 u2 2) 34),(R u127 Z2837 127),Z4014⟩,⟨(R u82 Z909 82),Z2021,Z3071,Z4116⟩,⟨(R (R Z1154 u31 31) u55 55),(R u76 Z2258 76),Z3539,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z165 u2 2) u12 12),(R u96 Z1425 96),Z2679,Z3901⟩,⟨(R u76 Z546 76),(R (R Z1794 u97 97) u103 103),(R Z2911 u128 128),Z4032⟩,⟨Z963,Z2091,(R Z3123 u128 128),Z4132⟩,⟨Z1185,Z2315,Z3637,Z1185⟩⟩,⟨⟨(R u65 Z237 65),(R u61 Z1465 61),Z2727,(R Z3944 u78 78)⟩,⟨(R (R u76 Z617 76) u80 80),Z1852,(R Z2960 u125 125),(R Z4053 u103 103)⟩,⟨(R u82 Z1012 82),(R u98 Z2152 98),(R Z3203 u64 64),Z4156⟩,⟨Z1227,Z2363,Z3721,Z1227⟩⟩,⟨⟨Z378,Z1533,Z2768,Z3986⟩,⟨(R (R u79 Z776 79) u95 95),(R u98 Z1936 98),Z3004,Z4093⟩,⟨Z1072,Z2212,Z3327,Z1072⟩,⟨Z1286,Z2525,Z3789,Z1286⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1369,Z2633,Z3858⟩,⟨(R u65 Z452 65),(R u98 Z1739 98),(R u127 Z2850 127),Z4018⟩,⟨(R u82 (R Z916 u66 66) 82),Z2053,(R (R Z3094 u59 59) u64 64),Z4120⟩,⟨Z1159,(R Z2270 u112 112),Z3572,Z1159⟩⟩,⟨⟨(R u76 Z176 76),Z1429,Z2683,Z3907⟩,⟨(R u79 Z551 79),Z1824,(R u61 Z2931 61),(R Z4038 u103 103)⟩,⟨Z967,Z2103,(R u63 (R u61 Z3128 61) 63),(R Z4137 u112 112)⟩,⟨Z1211,(R Z2326 u125 125),Z3661,Z1211⟩⟩,⟨⟨Z300,Z1479,Z2733,(R Z3951 u78 78)⟩,⟨(R u79 Z658 79),Z1877,Z2965,Z4058⟩,⟨Z1048,(R u98 Z2160 98),Z3223,Z4160⟩,⟨Z1236,(R (R Z2381 u78 78) u112 112),Z3759,Z1236⟩⟩,⟨⟨Z402,(R Z1551 u78 78),Z2783,Z3996⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),Z3017,(R Z4103 u103 103)⟩,⟨(R u82 Z1103 82),Z2220,Z3339,(R u82 Z1103 82)⟩,⟨(R u18 Z1306 18),(R u34 (R u18 Z2551 18) 34),Z3813,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1390 u95 95),Z2644,Z3863⟩,⟨Z532,Z1746,(R (R Z2883 u55 55) u64 64),Z4024⟩,⟨Z949,(R (R Z2061 u103 103) u112 112),Z3111,(R Z4124 u112 112)⟩,⟨Z1167,(R u61 Z2293 61),Z3578,Z1167⟩⟩,⟨⟨Z194,(R u76 Z1436 76),Z2693,Z3912⟩,⟨(R u79 Z557 79),(R u98 Z1829 98),Z2946,Z4043⟩,⟨(R u82 Z997 82),(R Z2114 u97 97),(R u63 (R u61 Z3138 61) 63),Z4144⟩,⟨(R u96 Z1216 96),Z2330,Z3683,(R u96 Z1216 96)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1496 u95 95) u125 125),Z2745,(R Z3956 u78 78)⟩,⟨Z664,Z1898,Z2990,Z4062⟩,⟨Z1058,(R (R Z2191 u47 47) u59 59),(R (R Z3227 u125 125) u128 128),Z4164⟩,⟨Z1265,(R (R Z2456 u47 47) u64 64),Z3763,Z1265⟩⟩,⟨⟨Z406,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2793,Z4004⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1979 u47 47) u55 55),(R u127 Z3051 127),(R Z4108 u103 103)⟩,⟨(R u82 Z1113 82),Z2224,Z3428,(R u82 Z1113 82)⟩,⟨(R u82 Z1322 82),(R u98 (R u82 Z2583 82) 98),Z3826,(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1332 82),(R (R Z2616 u55 55) u59 59),Z3831⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1668 1) 34),Z2804,Z4010⟩,⟨(R u82 Z903 82),Z2014,(R u127 Z3062 127),(R Z4113 u103 103)⟩,⟨Z1129,Z2252,Z3517,Z1129⟩⟩,⟨⟨(R u65 Z129 65),Z1403,Z2653,(R Z3896 u78 78)⟩,⟨(R u79 (R u76 Z543 76) 79),Z1781,(R Z2907 u128 128),Z4029⟩,⟨Z960,Z2077,(R Z3120 u128 128),Z4129⟩,⟨(R Z1180 u95 95),Z2309,Z3620,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),Z1447,(R u61 Z2705 61),Z3917⟩,⟨(R (R u76 Z614 76) u80 80),(R u98 Z1840 98),Z2954,Z4048⟩,⟨(R u82 Z1009 82),(R u98 Z2145 98),(R u61 Z3183 61),Z4153⟩,⟨Z1224,Z2341,Z3706,Z1224⟩⟩,⟨⟨Z358,(R u96 Z1527 96),(R Z2752 u125 125),Z3982⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R u34 Z1916 34),Z2998,Z4083⟩,⟨Z1069,Z2198,(R (R u127 (R (R Z3263 u95 95) u125 125) 127) u128 128),Z1069⟩,⟨Z1280,(R Z2461 u64 64),Z3774,Z1280⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1364 u31 31) u59 59),Z2624,Z3848⟩,⟨(R u65 Z447 65),(R u98 Z1735 98),(R u127 Z2841 127),Z4015⟩,⟨(R u82 Z910 82),Z2025,Z3086,Z4117⟩,⟨(R (R Z1155 u31 31) u55 55),(R u76 Z2259 76),Z3540,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u76 Z172 76),(R u96 (R u76 Z1426 76) 96),Z2680,Z3902⟩,⟨(R u76 Z547 76),(R (R Z1795 u97 97) u103 103),Z2912,Z4033⟩,⟨Z964,Z2093,(R u63 (R u61 Z3125 61) 63),(R Z4134 u112 112)⟩,⟨Z1186,Z2320,Z3639,Z1186⟩⟩,⟨⟨(R u65 Z238 65),(R u61 Z1467 61),Z2729,(R Z3945 u78 78)⟩,⟨Z618,Z1854,(R Z2961 u125 125),Z4054⟩,⟨Z1023,(R u98 Z2154 98),Z3220,Z4157⟩,⟨(R u96 Z1228 96),(R (R Z2377 u78 78) u112 112),Z3722,(R u96 Z1228 96)⟩⟩,⟨⟨Z385,Z1535,Z2778,Z3991⟩,⟨Z792,(R u98 Z1937 98),Z3013,Z4095⟩,⟨Z1074,Z2217,Z3328,Z1074⟩,⟨Z1288,(R Z2537 u97 97),Z3791,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1371,Z2641,Z3860⟩,⟨(R (R Z510 u66 66) u78 78),(R u98 Z1740 98),(R Z2855 u103 103),Z4020⟩,⟨Z917,Z2056,(R (R Z3096 u59 59) u64 64),Z4121⟩,⟨Z1161,Z2276,Z3574,Z1161⟩⟩,⟨⟨(R u76 Z184 76),(R u76 Z1430 76),Z2690,Z3908⟩,⟨Z554,(R u98 Z1826 98),Z2940,Z4039⟩,⟨Z970,Z2106,(R u63 (R u61 Z3135 61) 63),(R Z4138 u112 112)⟩,⟨Z1212,(R Z2327 u125 125),Z3668,Z1212⟩⟩,⟨⟨Z310,Z1481,Z2738,(R (R Z3952 u78 78) u112 112)⟩,⟨(R u79 Z659 79),Z1886,Z2966,Z4059⟩,⟨Z1051,(R u98 Z2161 98),(R (R Z3224 u125 125) u128 128),Z4161⟩,⟨Z1247,(R u127 Z2420 127),Z3760,Z1247⟩⟩,⟨⟨(R Z403 u80 80),(R u96 Z1643 96),Z2787,Z3997⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1949 98),(R u127 Z3045 127),(R Z4104 u103 103)⟩,⟨(R u82 Z1107 82),Z2221,Z3359,(R u82 Z1107 82)⟩,⟨(R u18 Z1308 18),(R u34 (R u18 Z2560 18) 34),Z3816,(R u18 Z1308 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1392 u95 95),Z2645,Z3866⟩,⟨(R (R Z534 u12 12) u15 15),Z1752,(R (R Z2884 u55 55) u64 64),(R Z4025 u112 112)⟩,⟨Z950,(R (R Z2062 u103 103) u112 112),Z3112,Z4125⟩,⟨Z1168,Z2303,Z3579,Z1168⟩⟩,⟨⟨(R u1 Z207 1),(R u96 (R u76 Z1437 76) 96),Z2696,Z3913⟩,⟨Z558,(R u98 Z1836 98),Z2947,Z4044⟩,⟨(R u82 Z998 82),(R Z2115 u97 97),(R u63 (R u61 Z3139 61) 63),Z4146⟩,⟨(R u96 Z1217 96),Z2331,Z3684,(R u96 Z1217 96)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1497 u95 95) u125 125),(R Z2747 u125 125),(R Z3958 u78 78)⟩,⟨(R Z669 u78 78),(R (R Z1900 u97 97) u103 103),Z2992,Z4063⟩,⟨Z1059,(R (R Z2193 u47 47) u59 59),(R Z3228 u125 125),Z4165⟩,⟨Z1268,(R Z2457 u47 47),Z3764,Z1268⟩⟩,⟨⟨(R u1 Z417 1),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2794,Z4005⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1982 u47 47) u55 55),(R u127 Z3055 127),(R Z4109 u103 103)⟩,⟨(R u82 Z1115 82),Z2228,Z3488,(R u82 Z1115 82)⟩,⟨(R u82 Z1323 82),(R u98 (R u82 Z2586 82) 98),Z3827,(R u82 Z1323 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
