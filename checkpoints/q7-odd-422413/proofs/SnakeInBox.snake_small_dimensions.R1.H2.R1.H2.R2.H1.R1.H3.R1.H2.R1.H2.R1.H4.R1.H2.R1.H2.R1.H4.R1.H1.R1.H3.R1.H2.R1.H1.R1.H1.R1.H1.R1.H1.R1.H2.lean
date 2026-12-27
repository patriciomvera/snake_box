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
private def s1872411 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12214599734) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 131403384971431) (lf 63227757748243) (lf 136905641238713)) (node (lf 26939175854089) (lf 101717107957911) (lf 136903762026649) (lf 3260709)) (node (lf 120409073868947) (lf 106115557073053) (lf 1892455) (lf 3285391)) (node (lf 100617059377319) (lf 14027399367) (lf 1958063) (lf 102265050841116))) (node (node (node (lf 11208351879) (lf 126456320278586) (lf 11208351879) (lf 11208351879)) (lf 132503030849709) (lf 14832804051) (lf 1711436585663037500)) (node (lf 12013723795) (lf 106115288719541) (lf 122610245066955) (lf 3195205)) (node (lf 2214846491) (lf 4362543137) (lf 62129454243881) (lf 3424633)) (node (lf 7046897705) (lf 14698520779) (lf 9445818464107209818288) (lf 14362001438))) (node (node (node (lf 9597722763) (lf 138551351017536) (lf 9597722763) (lf 9597722763)) (lf 92484965266054652776169490) (lf 119311441748119) (lf 2105567)) (node (lf 100615582834835) (lf 9150418326558640242840) (lf 139103053766869) (lf 3342675)) (node (lf 53328528777241) (lf 1153027619828400288) (lf 16040960203) (lf 9663922192)) (node (lf 102815948431499) (lf 14832738445) (lf 2007157) (lf 12885426211))) (node (node (node (lf 95118293082253) (lf 138553095848026) (lf 95118293082253) (lf 95118293082253)) (lf 4094107701) (lf 53332287348809) (lf 3449251)) (node (lf 119309428072601) (lf 68723570860061) (lf 1585320401054597152) (lf 3440993)) (node (lf 1368227) (lf 47834058006599) (lf 68727060930637) (lf 10939990040)) (node (lf 15906218155) (lf 62128917192777) (lf 139104933028053) (lf 117659421818926)))) (node (node (node (node (lf 1204363) (lf 131953610063926) (lf 1204363) (lf 1204363)) (lf 1071953480082833550) (lf 133605361361107) (lf 141303956054201)) (node (lf 114909770817679) (lf 101167352135846) (lf 1117012018828214424) (lf 3162419)) (node (lf 33537319477275) (lf 9298023808193998979228) (lf 1612345298024710182) (lf 3457393)) (node (lf 127005875314855) (lf 14564335817) (lf 62129454063665) (lf 119857237147676))) (node (node (node (lf 13356032135) (lf 138550948364346) (lf 13356032135) (lf 13356032135)) (lf 106114751783057) (lf 16443449557) (lf 141304224719085)) (node (lf 14161436819) (lf 106115288719513) (lf 999920078253867210) (lf 3293511)) (node (lf 1318945) (lf 141300197728441) (lf 136905372803303) (lf 3187075)) (node (lf 15637749927) (lf 1679437) (lf 1666395641519816786) (lf 1875998))) (node (node (node (lf 10403045515) (lf 16107044942) (lf 10403045515) (lf 10403045515)) (lf 102816485367955) (lf 122609976631495) (lf 17249050865)) (node (lf 118209782145171) (lf 4094124059) (lf 139103053717661) (lf 3424599)) (node (lf 53328528744465) (lf 811075) (lf 15906463915) (lf 102264245534736)) (node (lf 12550791339) (lf 1504246261309030414) (lf 68727329415253) (lf 14631067738))) (node (node (node (lf 43432789811215) (lf 15436914790) (lf 43432789811215) (lf 43432789811215)) (lf 12685058227) (lf 66526426882073) (lf 3383707)) (node (lf 7969822190145161576584) (lf 95507501207548606221221916) (lf 13060808269526108487714) (lf 3539297)) (node (lf 10773348927599370633250) (lf 47834057990151) (lf 16980517101) (lf 105563317338136)) (node (lf 15906349229) (lf 131955422757064) (lf 9298262528114529304756) (lf 15369355310)))) (node (node (node (node (lf 1105927) (lf 105565599039546) (lf 1105927) (lf 1105927)) (lf 62126769446959) (lf 981902380739747986) (lf 1153058410180837560)) (node (lf 7674638256168252833928) (lf 1515577) (lf 1558296054712582170) (lf 3309885)) (node (lf 121508719730843) (lf 532511) (lf 1071984270166999238) (lf 3359091)) (node (lf 127005338427527) (lf 14564270217) (lf 1657386792259289136) (lf 286750))) (node (node (node (lf 110511187435657) (lf 119859653066816) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607917) (lf 9003002018649834406036) (lf 139104664395965)) (node (lf 954862087250813074) (lf 136901614297241) (lf 999919527894007962) (lf 3244363)) (node (lf 53328528793629) (lf 106115288670369) (lf 136904835915945) (lf 3416479)) (node (lf 12416524425) (lf 100344827939109294114947084) (lf 134706483716307) (lf 16643981342))) (node (node (node (lf 13624369291) (lf 14362083414) (lf 13624369291) (lf 13624369291)) (lf 133603213631667) (lf 999917878962176198) (lf 17248952513)) (node (lf 963870386017198226) (lf 102816351084699) (lf 1135028616763703452) (lf 3359067)) (node (lf 106113677893785) (lf 1679561) (lf 15235375275) (lf 9664462864)) (node (lf 1417261) (lf 62127843434573) (lf 112434528969722038816768052) (lf 16241680498))) (node (node (node (lf 43433863667727) (lf 16913309820) (lf 43433863667727) (lf 43433863667727)) (lf 16443187381) (lf 53332287234073) (lf 3211543)) (node (lf 50029725442067) (lf 139101174472891) (lf 827491) (lf 3359079)) (node (lf 1417385) (lf 127007083520135) (lf 16980484269) (lf 10201333784)) (node (lf 3288719403) (lf 1728595) (lf 1693419988130267224) (lf 136351119769646)))) (node (node (node (node (lf 9597689991) (lf 119859250413626) (lf 9597689991) (lf 9597689991)) (lf 62126769446929) (lf 6241820755) (lf 2072701)) (node (lf 10403094675) (lf 66524279119897) (lf 122610379350171) (lf 3473729)) (node (lf 8117288054694580748428) (lf 450607) (lf 1071983720075411622) (lf 3309941)) (node (lf 8486285992611741450374) (lf 50033081294923) (lf 132507057660081) (lf 12482723870))) (node (node (node (lf 1138699) (lf 126456722931776) (lf 1138699) (lf 1138699)) (lf 132503030800529) (lf 1540279456911376406) (lf 1153060609204125884)) (node (lf 47832447000599) (lf 106115288604825) (lf 68725718605853) (lf 3359055)) (node (lf 35736342749201) (lf 869298094524989600) (lf 8855486620552901755048) (lf 3539325)) (node (lf 1400875) (lf 13758980237) (lf 134156727894226) (lf 12214255651))) (node (node (node (lf 42333143965709) (lf 14630518874) (lf 42333143965709) (lf 42333143965709)) (lf 8929043885775664726162) (lf 999917328870719638) (lf 3195139)) (node (lf 88520954929301) (lf 103366643761306) (lf 14967062742) (lf 3490139)) (node (lf 105563922071704) (lf 1876173) (lf 130857723052202) (lf 136349106503696)) (node (lf 7315365933) (lf 53331750412305) (lf 136905641320629) (lf 102266258800686))) (node (node (node (lf 79174434898054) (lf 138555109113976) (lf 79174434898054) (lf 79174434898054)) (lf 9002857885867424759956) (lf 119311441764505) (lf 3522847)) (node (lf 120407060603027) (lf 139100906021037) (lf 1876195) (lf 3506535)) (node (lf 1876141) (lf 1646665) (lf 1974511) (lf 10469228572)) (node (lf 97318524510375) (lf 63228026200147) (lf 141303956283625) (lf 12214362166))))) (node (node (node (node (node (lf 1138823) (lf 12214640694) (lf 1138823) (lf 1138823)) (lf 792729753094504590) (lf 63228026183699) (lf 136905641107641)) (node (lf 26940249612303) (lf 101717107859607) (lf 136903761928345) (lf 3309861)) (node (lf 120409073868939) (lf 139101174472877) (lf 1612345848116297798) (lf 3375473)) (node (lf 96218610196615) (lf 14564270279) (lf 16040911023) (lf 105563585773596))) (node (node (node (lf 13355835527) (lf 131953878499386) (lf 13355835527) (lf 13355835527)) (lf 106114751783081) (lf 16443416787) (lf 1711436585662906428)) (node (lf 14161207443) (lf 101717107974297) (lf 122610245066907) (lf 3227973)) (node (lf 2080595991) (lf 11806208974138999439392) (lf 66527500755017) (lf 3449251)) (node (lf 11879653543) (lf 13758980235) (lf 9445818464106941382832) (lf 14630469662))) (node (node (node (lf 10403029131) (lf 1876035) (lf 10403029131) (lf 10403029131)) (lf 102816619602099) (lf 122610110881991) (lf 1958111)) (node (lf 118207768879251) (lf 9150449853405299277976) (lf 121510733455517) (lf 3391829)) (node (lf 35736342732817) (lf 581699) (lf 16040960171) (lf 10939924496)) (node (lf 12550774955) (lf 15906480269) (lf 68727597867123) (lf 12886237248))) (node (node (node (lf 918828891648401546) (lf 1876064) (lf 918828891648401546) (lf 918828891648401546)) (lf 7852204085) (lf 66526963769431) (lf 3482023)) (node (lf 6789122479188201341064) (lf 68723839311901) (lf 12986944727638820388896) (lf 3473761)) (node (lf 1400995) (lf 56630151028807) (lf 68727060930605) (lf 95667712540696)) (node (lf 12685025453) (lf 62128917192721) (lf 139104933028021) (lf 119858445107246)))) (node (node (node (node (lf 1335435) (lf 133053121708086) (lf 1335435) (lf 1335435)) (lf 1071952929991475342) (lf 133605361377491) (lf 136904835801273)) (node (lf 6493974569610265067656) (lf 101167352135830) (lf 1794139) (lf 3211577)) (node (lf 85837127663781805736230924) (lf 532539) (lf 128108608643239) (lf 3482023)) (node (lf 127004935774343) (lf 15638077641) (lf 1657386792527921232) (lf 10469769244))) (node (node (node (lf 7305658333200028598407) (lf 12885450816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132504104607919) (lf 14564368533) (lf 141304224653533)) (node (lf 29139004497941) (lf 136902151184567) (lf 999920078253867162) (lf 3342663)) (node (lf 18144022470681) (lf 106115557105825) (lf 132506789404873) (lf 3219847)) (node (lf 12416589993) (lf 7315497035) (lf 1666395641519816754) (lf 15435874334))) (node (node (node (lf 11476787339) (lf 16241279054) (lf 11476787339) (lf 11476787339)) (lf 133603213615283) (lf 122609976631447) (lf 17249050817)) (node (lf 118209782145159) (lf 11584825526706189451290) (lf 139103053652125) (lf 3473751)) (node (lf 53330676293657) (lf 630857) (lf 16040878283) (lf 105562780467216)) (node (lf 11745452171) (lf 1504245711217672206) (lf 68727329415221) (lf 1335392))) (node (node (node (lf 43433863553039) (lf 16108003440) (lf 43433863553039) (lf 43433863553039)) (lf 12148170901) (lf 66526963769429) (lf 3490059)) (node (lf 7969822190145161560200) (lf 106115557187765) (lf 16309346531) (lf 3162467)) (node (lf 1384611) (lf 98531217785703672605851654) (lf 16175177933) (lf 10201186328)) (node (lf 15906218125) (lf 114912656949392) (lf 9298276040562678857908) (lf 126455514972206)))) (node (node (node (node (lf 1543626759) (lf 12482797626) (lf 1543626759) (lf 1543626759)) (lf 62125695688721) (lf 1089988771796639890) (lf 1121530463204868280)) (node (lf 1812127763) (lf 35737953558553) (lf 1558295504352788506) (lf 3350935)) (node (lf 121506840682645) (lf 483383) (lf 1071984270166999206) (lf 3424627)) (node (lf 127005875298439) (lf 15638012041) (lf 141303419347177) (lf 1335326))) (node (node (node (lf 110512261243017) (lf 12885688384) (lf 110512261243017) (lf 110512261243017)) (lf 132503030833297) (lf 1761367) (lf 139104127525053)) (node (lf 954862087519248530) (lf 106115288703129) (lf 1810525) (lf 3293515)) (node (lf 18144022437905) (lf 141300197695665) (lf 136905372803241) (lf 3441021)) (node (lf 15637881001) (lf 14027432139) (lf 134706483716275) (lf 16912449566))) (node (node (node (lf 13624500363) (lf 15369683030) (lf 13624500363) (lf 13624500363)) (lf 133602945163411) (lf 999917878962176150) (lf 1157563659344281792)) (node (lf 963870385950048390) (lf 846779546229620890) (lf 1135028616763637916) (lf 3391835)) (node (lf 106113677893777) (lf 1745097) (lf 130857723248842) (lf 15369109520)) (node (lf 4094042157) (lf 53331750412361) (lf 112434676543674628493180980) (lf 16644333688))) (node (node (node (lf 96216999387275) (lf 133057014022256) (lf 96216999387275) (lf 96216999387275)) (lf 12685058197) (lf 66526963769369) (lf 3522845)) (node (lf 50031738724379) (lf 103916399665309) (lf 860261) (lf 3408231)) (node (lf 1482921) (lf 127008023044231) (lf 15906480301) (lf 15369175064)) (node (lf 3288719399) (lf 50033618231379) (lf 1693419988130267192) (lf 138550143057966)))) (node (node (node (node (lf 11208302727) (lf 12483035194) (lf 11208302727) (lf 11208302727)) (lf 91880723694654925561987088) (lf 7852433491) (lf 68727329366109)) (node (lf 12013707411) (lf 66524816023577) (lf 121510733439179) (lf 3522881)) (node (lf 8117414157133615939732) (lf 450591) (lf 1908841) (lf 3252619)) (node (lf 1384489) (lf 50033081278475) (lf 9445818464107210014928) (lf 12885426206))) (node (node (node (lf 5033287691) (lf 131954281152576) (lf 5033287691) (lf 5033287691)) (lf 132504104607889) (lf 1540278906820018198) (lf 1153060608667254972)) (node (lf 47830836371475) (lf 136902151184553) (lf 68725987057749) (lf 3408207)) (node (lf 53328528793617) (lf 1153027620096901296) (lf 9150634525732254580904) (lf 3383707)) (node (lf 102816082665643) (lf 14832771277) (lf 134156727894194) (lf 12215148598))) (node (node (node (lf 9887797121270329483274) (lf 15369715802) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 8929061900174174208146) (lf 1777753) (lf 3293443)) (node (lf 88520954929289) (lf 102816283967642) (lf 1585320401323098192) (lf 3318163)) (node (lf 105563922071696) (lf 1876181) (lf 129757540335786) (lf 138548129792016)) (node (lf 11879686315) (lf 62127843434513) (lf 139104664576213) (lf 105564793733166))) (node (node (lf 95667176464522) (lf 1499191) (lf 136903762043081) (lf 3178789)) (node (lf 102814874558603) (lf 139100906021021) (lf 1908965) (lf 3178861)) (node (lf 1876149) (lf 5436416071) (lf 16175194343) (lf 10940022812)) (node (lf 97318524510351) (lf 63227623530515) (lf 141303956283609) (lf 12214452278))))) (node (node (node (node (node (lf 1204359) (lf 15369420854) (lf 1204359) (lf 1204359)) (lf 1071953480082866342) (lf 102158438020455122562727954) (lf 141303956185305)) (node (lf 82209907429036952849072140) (lf 100617327796375) (lf 1117012018962530504) (lf 3326245)) (node (lf 981870491076804746) (lf 139101174472861) (lf 1612345848116297766) (lf 3408241)) (node (lf 127005338443943) (lf 15638012103) (lf 1974385) (lf 10469621788))) (node (node (node (lf 11208417415) (lf 133053390143546) (lf 11208417415) (lf 11208417415)) (lf 97318524493969) (lf 14295916693) (lf 1711436585126035516)) (node (lf 12013756563) (lf 136901614297269) (lf 122610245001371) (lf 3293509)) (node (lf 2080563215) (lf 106115557171377) (lf 66528037642313) (lf 3473785)) (node (lf 12416524455) (lf 14698504331) (lf 9445818463007429755056) (lf 786462))) (node (node (node (lf 11476770955) (lf 14630469710) (lf 11476770955) (lf 11476770955)) (lf 100617462112403) (lf 122610110881943) (lf 17181819102)) (node (lf 100615582834823) (lf 1531963) (lf 139103053766861) (lf 3359063)) (node (lf 53328528777233) (lf 614467) (lf 15906660555) (lf 95667175669776)) (node (lf 11611234443) (lf 1504246261309063238) (lf 66528306159701) (lf 1335374))) (node (node (node (lf 1171471) (lf 16643981408) (lf 1171471) (lf 1171471)) (lf 7852236853) (lf 53332287348761) (lf 3514795)) (node (lf 7969822190145161576596) (lf 68723570810909) (lf 1859683) (lf 3490145)) (node (lf 1466531) (lf 56630687899719) (lf 13429734148748914294828) (lf 100065759117336)) (node (lf 15906250925) (lf 132505178579089) (lf 9298276040563618513076) (lf 11677728814)))) (node (node (node (node (lf 1335443) (lf 136351656640566) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 133605092909203) (lf 1153058410180968664)) (node (lf 7674638247921714299016) (lf 101167352037526) (lf 1558296054712647754) (lf 3440955)) (node (lf 121506840682651) (lf 532535) (lf 128108608413863) (lf 3506545)) (node (lf 100617059360903) (lf 14027399305) (lf 1657386792527921200) (lf 15369207836))) (node (node (node (lf 92918464454791) (lf 12885540928) (lf 92918464454791) (lf 92918464454791)) (lf 132503030849681) (lf 16443482325) (lf 139104664527069)) (node (lf 46731190542357) (lf 101717107875993) (lf 999920078253801626) (lf 3457353)) (node (lf 18144022470673) (lf 141300197728433) (lf 132506789404841) (lf 3375485)) (node (lf 11879653513) (lf 5167996941) (lf 1666395641519685682) (lf 16107044894))) (node (node (node (lf 13624270987) (lf 16643981390) (lf 13624270987) (lf 13624270987)) (lf 133602810945683) (lf 118211661586583) (lf 17249018097)) (node (lf 819738705199775878) (lf 103916399648939) (lf 1135028616763703500) (lf 3490135)) (node (lf 53330676293649) (lf 696397) (lf 16040878251) (lf 9664315408)) (node (lf 12550758539) (lf 1712209) (lf 68727597867093) (lf 1876003))) (node (node (node (lf 43432789794827) (lf 16242221170) (lf 43432789794827) (lf 43432789794827)) (lf 16443154611) (lf 53332287332377) (lf 3326221)) (node (lf 1269787) (lf 106115557187757) (lf 1089997568963535010) (lf 3309923)) (node (lf 1417379) (lf 127008023060679) (lf 16175177901) (lf 117657945423896)) (node (lf 8707709976289488486540) (lf 131955422757008) (lf 2039929) (lf 131953073193006)))) (node (node (node (node (lf 2617434119) (lf 12482887738) (lf 2617434119) (lf 2617434119)) (lf 62125695672337) (lf 1089990970819895442) (lf 1153058409375531192)) (node (lf 5570224147) (lf 66524816023607) (lf 122610379350227) (lf 3375425)) (node (lf 121508719763613) (lf 483375) (lf 1044962122311188646) (lf 3473779)) (node (lf 6715398561535624495238) (lf 8560262142083443769480) (lf 132507057856689) (lf 11677319198))) (node (node (node (lf 900812294115631238) (lf 12885729344) (lf 900812294115631238) (lf 900812294115631238)) (lf 106114751733905) (lf 1540279456911474758) (lf 1153060609204256988)) (node (lf 1237015) (lf 136902151184565) (lf 68725987057755) (lf 3342667)) (node (lf 35736342749209) (lf 141300197695649) (lf 136904835670185) (lf 3473789)) (node (lf 15637749897) (lf 14832738507) (lf 134706483585203) (lf 11677319203))) (node (node (node (lf 7453250302387237781643) (lf 136353804124246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 133603213598867) (lf 972895731106496662) (lf 3162371)) (node (lf 1253401) (lf 103366643826858) (lf 1135028616360984732) (lf 3440987)) (node (lf 106113677861009) (lf 1876169) (lf 130857723248810) (lf 131951059927056)) (node (lf 7315267629) (lf 62127843434569) (lf 139104933028083) (lf 16912769148))) (node (node (node (lf 96216999387271) (lf 136355548954736) (lf 96216999387271) (lf 96216999387271)) (lf 16443220149) (lf 103971162662587912732344344) (lf 3359007)) (node (lf 50031738740763) (lf 139100906021045) (lf 893029) (lf 3424615)) (node (lf 1876137) (lf 117661167575174) (lf 139104396091565) (lf 136349643374616)) (node (lf 3288719375) (lf 63227757764691) (lf 1693419988130136120) (lf 102266795671606)))) (node (node (node (node (lf 13355786375) (lf 12483076154) (lf 13355786375) (lf 13355786375)) (lf 106114751783085) (lf 102762974726248130400632852) (lf 68727329366077)) (node (lf 14161191059) (lf 66524279021593) (lf 121510733439131) (lf 3547567)) (node (lf 8117414157133615939724) (lf 385055) (lf 66528037642343) (lf 3375481)) (node (lf 3825606697) (lf 12175202411205714526218) (lf 9445818464107210014896) (lf 548894))) (node (node (node (lf 5033385995) (lf 133053792796736) (lf 5033385995) (lf 5033385995)) (lf 8855234388183685070992) (lf 122610110882003) (lf 1139544861982818492)) (node (lf 47832447049751) (lf 136902151184537) (lf 68725987057741) (lf 3440975)) (node (lf 53330676293663) (lf 1153027620096901280) (lf 9150666052578913616040) (lf 83572547584016)) (node (lf 96218878664843) (lf 15906513101) (lf 134156727763122) (lf 12482723875))) (node (node (node (lf 9887797121271134814221) (lf 133055537627226) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1482805) (lf 53332287348821) (lf 3326211)) (node (lf 119307817394327) (lf 1548349) (lf 1585320401323098144) (lf 3375457)) (node (lf 417827) (lf 125358554317000) (lf 130857051963562) (lf 85772107743256)) (node (lf 12684992683) (lf 62128917192781) (lf 139104664576181) (lf 11677491246))) (node (node (lf 95667176464518) (lf 3825655859) (lf 119311441666201) (lf 3195173)) (node (lf 120407060603019) (lf 106115557138589) (lf 1941733) (lf 3244397)) (node (lf 1026919682631073954) (lf 4899528713) (lf 16175194287) (lf 95667980976156)) (node (lf 131403519221927) (lf 63228026216531) (lf 141303956283577) (lf 117659958689846))))) (node (node (node (node (node (lf 1335431) (lf 126456051843126) (lf 1335431) (lf 1335431)) (lf 1071953480082866318) (lf 133605092925651) (lf 141303956185273)) (node (lf 82209907429036952849072136) (lf 828762948696850582) (lf 977398781112287384) (lf 3211569)) (node (lf 1286173) (lf 9298010295745849426076) (lf 1612345848116068390) (lf 3441009)) (node (lf 100616656707719) (lf 13490512009) (lf 62129722695729) (lf 117658213859356))) (node (node (node (lf 13355901063) (lf 136351925076026) (lf 13355901063) (lf 13355901063)) (lf 132503030849705) (lf 14832836821) (lf 14020088509751603462204)) (node (lf 14161240211) (lf 106115288719529) (lf 120410684874907) (lf 3342661)) (node (lf 10551681742394114621454) (lf 106115557171361) (lf 66528037642281) (lf 3506553)) (node (lf 11342766217) (lf 119860459298954) (lf 1990771) (lf 827422))) (node (node (node (lf 13624254603) (lf 1876046) (lf 13624254603) (lf 13624254603)) (lf 133602945179827) (lf 119311441649815) (lf 17249050873)) (node (lf 118209782161559) (lf 4094124083) (lf 139103053766813) (lf 3408215)) (node (lf 53330676293661) (lf 680003) (lf 15906660523) (lf 100065222246416)) (node (lf 102816082649227) (lf 1504246261309063182) (lf 66528306159669) (lf 14362632278))) (node (node (node (lf 25840603766799) (lf 16912449632) (lf 25840603766799) (lf 25840603766799)) (lf 12416622771) (lf 66526426882121) (lf 3547567)) (node (lf 7969822186296669536392) (lf 68723570745373) (lf 13060754226330580041762) (lf 3514795)) (node (lf 1859747) (lf 56630687948871) (lf 13429788191944442740780) (lf 102264782405656)) (node (lf 12684992653) (lf 132505178546321) (lf 9150688575524852891828) (lf 11677769774)))) (node (node (node (node (lf 89070240874630) (lf 138550679928886) (lf 89070240874630) (lf 89070240874630)) (lf 62125695688745) (lf 133605361344659) (lf 1153058410180968632)) (node (lf 7674638256168252850316) (lf 100617260679318) (lf 1558296054712647706) (lf 3277117)) (node (lf 103914386186389) (lf 532527) (lf 127008828350631) (lf 3539313)) (node (lf 127005875364007) (lf 15638143177) (lf 1657386792527724592) (lf 138548935098396))) (node (node (node (lf 92919001325703) (lf 117660629778496) (lf 92919001325703) (lf 92919001325703)) (lf 106114751766673) (lf 16443416725) (lf 139104664527037)) (node (lf 99516339658901) (lf 136901614297257) (lf 990912328639266970) (lf 3162443)) (node (lf 35736342749213) (lf 141300197728417) (lf 136904835915977) (lf 3391869)) (node (lf 15637815465) (lf 6241787981) (lf 1666395090623021106) (lf 16241279006))) (node (node (node (lf 11476885643) (lf 16912449614) (lf 11476885643) (lf 11476885643)) (lf 102816619585683) (lf 122609976533143) (lf 17249018049)) (node (lf 963853893275631750) (lf 103916399648923) (lf 995415378645057692) (lf 3211609)) (node (lf 88521223381137) (lf 11953940565911115726914) (lf 16040681643) (lf 119856431841296)) (node (lf 6862972516324592599178) (lf 53331750412365) (lf 68727597867061) (lf 16107462768))) (node (node (node (lf 43432789794823) (lf 16644874360) (lf 43432789794823) (lf 43432789794823)) (lf 12685090997) (lf 66526963769417) (lf 3522833)) (node (lf 50029859676187) (lf 106115557187741) (lf 1876069) (lf 3342691)) (node (lf 1482915) (lf 118210990497927) (lf 16980484301) (lf 119856968712216)) (node (lf 1433647) (lf 131955422724240) (lf 66528306077785) (lf 133052584837166)))) (node (node (node (node (lf 4764917767) (lf 117660227125306) (lf 4764917767) (lf 4764917767)) (lf 62125695639569) (lf 1744981) (lf 9445854496202495295672)) (node (lf 10134659219) (lf 66524279136281) (lf 122610379350219) (lf 3440961)) (node (lf 6936696433977169445004) (lf 483359) (lf 1071984270166769830) (lf 3506547)) (node (lf 8486322024707362447522) (lf 1663051) (lf 141303419347121) (lf 12214255646))) (node (node (node (lf 900812294652502150) (lf 15369502784) (lf 900812294652502150) (lf 900812294652502150)) (lf 132504104607913) (lf 1540279456911474710) (lf 1153060609204256956)) (node (lf 47830836387863) (lf 136901614280857) (lf 53332555816989) (lf 3457357)) (node (lf 53328528793625) (lf 141300197630113) (lf 9150666052579048063176) (lf 3506557)) (node (lf 8560118009301034123400) (lf 15906480331) (lf 133605898215603) (lf 11678277678))) (node (node (node (lf 24740957921293) (lf 138552827412566) (lf 24740957921293) (lf 24740957921293)) (lf 6863008549520194945170) (lf 999917878962077846) (lf 3187075)) (node (lf 31338296188951) (lf 103366643826842) (lf 14967070935) (lf 3473755)) (node (lf 88521156264080) (lf 1745101) (lf 1071986468854513834) (lf 133050571571216)) (node (lf 4094009357) (lf 62128917192783) (lf 136905641320661) (lf 100067235512366))) (node (node (node (lf 783705509597364358) (lf 138554572243056) (lf 783705509597364358) (lf 783705509597364358)) (lf 16443154581) (lf 136903762043093) (lf 3473695)) (node (lf 102814874558611) (lf 103916399599773) (lf 958565) (lf 3457383)) (node (lf 1482925) (lf 126457260597382) (lf 9298240007367613317292) (lf 138548666662936)) (node (lf 3154436111) (lf 47834460741651) (lf 1693419987324829752) (lf 105565330604086)))) (node (node (node (node (lf 10134610055) (lf 15369453626) (lf 10134610055) (lf 10134610055)) (lf 97318524526737) (lf 14564368595) (lf 1711436585663037532)) (node (lf 10403111059) (lf 94298575369917379513745432) (lf 121510733373595) (lf 3178821)) (node (lf 8117414155484147122316) (lf 1581121) (lf 62129454243913) (lf 3408249)) (node (lf 7046832169) (lf 12175256454401242972170) (lf 8892402629997261095088) (lf 639006))) (node (node (node (lf 80396297311661228071944203) (lf 136352327729216) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1466419) (lf 119311441748167) (lf 2105583)) (node (lf 84022336846697872777953286) (lf 136901614182553) (lf 68725987057693) (lf 3457359)) (node (lf 35736342732825) (lf 1153027620096835744) (lf 16040960227) (lf 85771570872336)) (node (lf 11745468587) (lf 15906611405) (lf 133605831098546) (lf 12483584058))) (node (node (node (lf 86321394720907) (lf 136354072559706) (lf 86321394720907) (lf 86321394720907)) (lf 3825639475) (lf 66526426882133) (lf 3350935)) (node (lf 119307817394325) (lf 68723839311931) (lf 1585320401323032608) (lf 3408225)) (node (lf 811043) (lf 1630279) (lf 1941613) (lf 10200793112)) (node (lf 11611234445) (lf 62127843418129) (lf 134706483601589) (lf 11677581358))) (node (node (lf 1187857) (lf 101717107957927) (lf 136903762043033) (lf 3227941)) (node (lf 120409073885339) (lf 139101174472885) (lf 2007269) (lf 3309933)) (node (lf 1368103) (lf 99135754527527676485877768) (lf 1958119) (lf 100066027552796)) (node (lf 96218744414351) (lf 50033618214931) (lf 136905641238745) (lf 119858981978166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ee10982190fb5 0x21ec3a282110e95 0x21f61eb83c490f7 0x1bc243fc38906b9) (w 0x1cec33a48818e76 0x220e02580768ceb 0x1c8234dc6670d35 0x1c8c38348858e46)) (q (w 0x22262c888878e42 0x13ac288488b8be6 0x223e23e835c911b 0x2246187830d0fad) (w 0x1c84449c7230dc1 0x17d444bc4e1112b 0x226e09e84e09133 0x1b7244ec51d0be1))) (q (q (w 0x1cec38e46758cea 0x228639d86dc913f 0x140c451c8810e39 0x1bda452c51d113a) (w 0x69414548a78cc6 0x22ae0e482d49153 0x21fa456c1a90a79 0x1cec38148af8766)) (q (w 0x304129828a9163 0x199e33386789167 0x159c351871b0df9 0x7241054679869e) (w 0x22de128828a916b 0x22e6062818d0519 0x1e5445dc1c90f31 0xf8c0a484e0917b)))) (q (q (q (w 0x1fdc18d879a917f 0x1da422980c71183 0x116c2318473105e 0x4e43a848c38c82) (w 0xc2c3ec4139827a 0x64428b48c5861e 0x95400748c78c7e 0x1ca434448c982ca)) (q (w 0x232e13885ea8d13 0x83e10785270b19 0x1562466c8b10de1 0x95a467c207009a) (w 0x78431b48d184ce 0x15a42cd48d383ba 0x235e0c7851291ab 0x1b7a46cc2b302f9))) (q (q (w 0x137c46dc72f0e62 0x1e6c18287b291bb 0x238637386e491bf 0xd02471c70b0d7d) (w 0x19d426f48e5846e 0xc4c3cc4675824e 0x3e407e800e91cf 0x3dc07d800e81f3)) (q (w 0x23ae39d86d091d3 0x3e440c48ed8dba 0x1f2400740f98f7e 0x3e407f80f701f6) (w 0x1f26475872c81f3 0x3a477c7d5001d 0x1f2c00747c38f86 0x1efe3df800e8f97))))) (q (q (q (q (w 0x1a141a7865f0d4d 0x236615c88d891e3 0x812447c479111d 0x102c22848f3831e) (w 0x13f427f863491eb 0x23e639186c891ef 0x1c7447dc73b0d89 0xc2c18b879a91fb)) (q (w 0x24063dd800e91ff 0xf2421c88f90d79 0x24160de82069207 0xd72483c21d067d) (w 0x118c3d84909898a 0x23ec36e490b8f4a 0x243e398872e921b 0x137a488c1a902f9))) (q (q (w 0x5f2332c6650dca 0x1eec3eb82eb0446 0x1eee0f187f5100a 0x1fcc489c21d02f9) (w 0x1fca48ac8710faa 0x5f248ac9150446 0xd3a3e3c8530f8e 0x13fc31b49178d3e)) (q (w 0x1f540be491989fa 0xc6c3ca47d590e2 0x1e5a48ec7d71237 0x247448fc31d0632) (w 0x5a432f86849243 0x1a16024820a8cbf 0xb54052827f001e 0x1e5a491c1bb05b2)))) (q (q (q (w 0x17543084925861a 0x24a608182d8924f 0xb52489c2231225 0x24ae176833b03b6) (w 0x185427f85d91221 0xb52488c1610c22 0x24be16b892d809e 0x812498c64b0679)) (q (w 0xc643ed49338392 0x24de0e48558926b 0xcea49cc0a5001d 0x17542dd493b8456) (w 0x24fe027800e927b 0x19124a0c4eb0aa9 0x1cec35c49438c96 0xf244a3c6dd128b))) (q (q (w 0x252e39886d29293 0x238c33b494d8d8e 0x141c45386ca8cef 0x594144494f8872) (w 0x9a4144495182c2 0x1e5418b87d892a7 0xc7418a879892ab 0x1c8c35e495792aa)) (q (w 0x63c4a9891292b3 0x160c28b491392a2 0x63c1054951831e 0x1df417187f292a7) (w 0x1e6c187879492b7 0xc4418e87da92bb 0x1474283495d92ba 0x25863d587ad12bf)))))) (q (q (q (q (q (w 0x14744b088cd0b21 0xb624b0c7ab0f5a 0x1a1632181c70d0a 0x3a4b1c7b7001d) (w 0x9ac05947c58f8a 0x25864b087b092cb 0x259e27c84ff0b71 0x14ea0ccc1610331)) (q (w 0x25a62d0859d0716 0x25ae0c082230411 0xbac4b6c24305a9 0x13ec27f860e92df) (w 0x304127828a92e3 0xe241c785a292e7 0x198e331870892eb 0x1442ac49778b22))) (q (q (w 0x1f8423187f092f3 0x219c25c885892f7 0x7a42ac48598f16 0x1c8c389486783ba) (w 0x114025808a8e27 0x1c4639d871092fb 0x17da0cbc1a5032d 0x1984399497f8e3a)) (q (w 0xb5a330c7210c46 0x1c7a399c26704de 0x1ca432a4981921e 0x26162e187b09307) (w 0x1eca4c3c42b0165 0x19540004985930a 0x243c38246558cae 0xa4c14a87748caf)))) (q (q (q (w 0x1f5c14a87da8527 0x59c27c84ec852b 0x13c028855c89db 0x12c026855c9313) (w 0x138c44a85f69317 0x263628e85f689c7 0x1ae24c7c5690aa9 0x72410348b19162)) (q (w 0x264e2b486349323 0x1eb2484c4c11211 0x127416c49958456 0x7740f18206932f) (w 0x266e21184129333 0x18ea4cec2a70675 0x1474271499f885a 0x1ca435744e387c6))) (q (q (w 0x268628d85f68d5f 0x20ea4d1c2f10c71 0x23ec38149a58b46 0x26a614b883e934f) (w 0x12c24d5c63b1081 0xa422c49ad8816 0x109c1ae49af804a 0x227e44f86b89363)) (q (w 0x166c2d081af0a75 0x10a41c8835c8a77 0x26d60b882c29367 0x14124dbc55f0ab1) (w 0x10841ae49b99146 0x26f639886c69377 0x14e24dfc4690be9 0x270630686110366))))) (q (q (q (q (w 0x6624e1c1af0c29 0xa3c4e2c28b034a 0x1d863b0800e938f 0x27261a0826f067d) (w 0x18924e5c7070b21 0x1a7a334c6690e5a 0x260e1a780011306 0x273631882750bd5)) (q (w 0xb020b5c16b001d 0x273e19f833d0356 0xa3a4e8c4e50b75 0x94416d49d384a2) (w 0x275e17682d893ab 0x18d2478c8f102d1 0xe0c1ba49d98852 0x13441ab84d293b7))) (q (q (w 0x134e1f184e089a3 0x5f24eec6e70e19 0xa3c13781c3034a 0x94416b82db0516) (w 0x2786205845293bf 0x12ac4f1c42d0b71 0x6cc30849e58812 0x18e43f949e78c1a)) (q (w 0x25062bf894093d3 0x27ae06480cb001d 0x27b625883b50955 0x13b24f7c2510b7d) (w 0x91414549f18a1e 0xe641cd898293e7 0x27de27585b893eb 0x18d413781e902f9)))) (q (q (q (w 0x179a4fcc61113ce 0x1b424fdc26d0b6a 0x27f624686698cd2 0x27fe00e8387006d) (w 0x280621c890d09c1 0x260a501c1510679 0x1b5a502c3ff07e6 0x9d416a4a078e16)) (q (w 0x225c2fb4a0984da 0x282e28e889788e6 0x2440478019006d 0x283e25a8490941b) (w 0x284624788ed09b9 0xe7432e86930d69 0x2774372439d8002 0x284e12885ba93bb))) (q (q (w 0x163c50ac3d70fbd 0x286650a84de942f 0xb642d1862f0aed 0x65412b81710346) (w 0x286e13686430c82 0x185450ec5710bd5 0x286c0c4827f02fa 0x144c2dc85bf04da)) (q (w 0xd4c1c283810822 0x1554320837513b6 0x14f250dc4eb0c86 0x175c0be8a1f8ada) (w 0x184450f4a218bbe 0x107c123827f02fa 0xd7451085b90b76 0x124a50fc1a90c82))))))) (q (q (q (q (q (q (w 0x162c07a8709140e 0x1f944ef83d70fb2 0xfc4208844b0f2a 0x281e3f187e90f6e) (w 0x16fc1368a1d02f9 0x14bc3f68a070b72 0x65450f83530a56 0x144428c851b0352)) (q (w 0x13ac32187e90f6e 0xbbc4ae4a078abe 0x1f643be82d9143b 0x1b4450780f501de) (w 0x12d430f872d0e76 0xd742e085db0fe6 0xdb43ca85b90fca 0x1f8c5038a1b0892))) (q (q (w 0xe8c028855f0fbe 0x15742aa8397074a 0x13ac32187e90f6e 0x251c1e240f58012) (w 0x12dc3be4a0789c2 0x287e18d87d69437 0x5f2511c5690fe5 0x27041338a258ada)) (q (w 0x1904513c61113ce 0x1f6c15d817c9453 0x288e51187ec9457 0x224e364889309b9) (w 0x175c23b8a290b79 0x28b61eb858a9453 0x28a2517c1370f29 0x27524fbc5d713ee)))) (q (q (q (w 0x28c64ab8a29839a 0x1d8c063847908a9 0x28c6518891c9467 0x62451ac52d0a25) (w 0x176c0be8577146f 0x3d42dc81c50bbe 0xd5c3f487b709d6 0x9444ab40f58c86)) (q (w 0x137251dc5bd1473 0x1b9c3b186e508e6 0x1fcc31180c70e6e 0x10a42ed82dd08aa) (w 0x16f416a84b70b82 0x255c47482510efa 0x1f9426b87e30f6e 0x23a45178a3291d3))) (q (q (w 0x1fc41bb8a31009e 0x1fa43db87e513ee 0x66207ac91d01ea 0x13a428148e98346) (w 0x40c4ab49f78dda 0x3d451884d9145f 0x28c608f877c81eb 0x73a519c10112ad)) (q (w 0x16fc2ae88c903c2 0xddc22a4a3d8c86 0x168a520c9eb147f 0x146c1e6828911d2) (w 0x17c426d82910fda 0x1c7c36f85f5113a 0x12d430f872f0e62 0x23a63f586430c82))))) (q (q (q (q (w 0x23a43f18a33095d 0x29043f287f112f6 0x175c2ed842d0fe6 0x94c2de85c10852) (w 0x28f4275891b0fae 0x1edc07a800f0abe 0x94c18987d691d3 0x23243ec87b7001e)) (q (w 0x3d447485450b7e 0x1fcc17d877c81eb 0x12d44f484b5096e 0x27a651d891c91d3) (w 0x28740824a338bae 0x9442a382d505b6 0x28f6002800313de 0x29060c382ad0519))) (q (q (w 0x280a474c4b311d1 0x28f44ab4a4385de 0x1e5450f84d701ea 0x177c433817c947b) (w 0x151c2de818705aa 0x29164f7825113a6 0x1d8a353c6a7069d 0x35c0948a4781ca)) (q (w 0x17d426e84390522 0x1cc438f86df0d8e 0x1fcc25a861f0e5e 0x170421485db085e) (w 0x12d41eb8a229493 0xc22511c4dd09c2 0x219c07f817d054e 0xb6c2ef85db0512)))) (q (q (q (w 0x151c2de802505aa 0x255c4f78251148a 0x1fa43db87d709b2 0x26f421c4a458c86) (w 0x292430f80b50e5e 0x17042ed87f3096a 0x28f448d8a44937b 0xd5c1d34a3d81ea)) (q (w 0x29264f78956948b 0xa5425f82ef0ef9 0x1c7439685f50c4e 0x10e416e86c50e76) (w 0x1f5c12b80bd05b2 0x1e541b3897b1492 0x12943f087e50fbe 0x1fc43f98a4509ae))) (q (q (w 0x17042ef85d70bb6 0x15142a485b90b7e 0x157c3db87eb147a 0xa5607a80050006) (w 0x5f42bb818b1469 0x144401485128c4f 0x176c31381711442 0xd5c27585b90bbe)) (q (w 0x190c07a8295146b 0x14e207ac7e90f6e 0x270214ac57702e2 0x17da512c9e7144a) (w 0x1fb428e85031146 0x28e406648a38fd6 0x11e42de80a1147b 0x11e622c84510852)))))) (q (q (q (q (q (w 0x2802524c64f0c89 0x1912525c0b90296 0x28e448e4a4d8c9a 0x162c4668502949f) (w 0x294628e83d7119b 0x1f6a366c6e70d99 0x26f44f44a53918a 0x232252ac55f06ce)) (q (w 0x25ec52a4a57839a 0x73a52cc7f10fc2 0xd0252dc2570012 0x29643f24a5d91b2) (w 0x1f7c1bb84791466 0x11e63f580f50fc6 0x3a519c37708a1 0x16f43db80a5145e))) (q (q (w 0x11e425884a9085a 0x29543ef447981ea 0x16e4517c5d70fe2 0x1f8c3f587e50a8a) (w 0x29664bd87e494ab 0x15142dc85d714aa 0x24e42554a558fc2 0x10b45198a55074a)) (q (w 0x1edc2dc85bf0852 0x11e623c854501ea 0x147444e88870b15 0x1e5252ac7eb0fda) (w 0x19443ed4a5f8262 0x1fb44628a618c8a 0x139429f825114a2 0x1f942dc85bd0fe2)))) (q (q (q (w 0xd7c21484770fbe 0x157c065845908a6 0x1144013845294c7 0x1fac531891c94cb) (w 0x1fac51787e494c7 0x299e1588612945f 0x28bc51d4a698ec6 0x3d423c8a630fc2)) (q (w 0xa52517c91d0fc6 0xac430986110b26 0x11942eb8763123a 0x18641ab87e912f6) (w 0x3d423c8a630fc2 0xa5651787e508b6 0x27a22c9c2df0fb5 0xa5614a87f30bb6))) (q (q (w 0x13743f6832114c1 0x1c7c36f889d0bea 0x12d430f872f0e62 0x1fcc2eb87f10b82) (w 0x1cdc3124a2f8bb6 0x137451dc6e50dce 0x1f6c4ad814714c3 0x1fa44e0864f12b7)) (q (w 0x298e3f9877d0abe 0x298c513c64d144d 0x2942531c7e90f6e 0x1f943f687df06ce) (w 0x1914328895a94d7 0x1fcc3be855f14d6 0x1fac53187f10fca 0xac4448495b8fca))))) (q (q (q (q (w 0x1f6c0b885390c26 0x1914326864f0aee 0x25ec23287630fd2 0x1f84272853f12b6) (w 0x1f9453285b90b7a 0x130c2608427085a 0x3d41ab84a90966 0x295214ac29508f2)) (q (w 0x1f6a261c7ed07ae 0x944462495b9122 0x298e3ed895b14ab 0x25ec2618a6b8ca2) (w 0x157c2e085d70fe2 0x10a453286450fca 0x15142dc85bf0fbe 0x11e407a82950a82))) (q (q (w 0x10e438586ca852b 0x162c4ee84da88f3 0x29be16881ce94db 0x95a538c2d50fb1) (w 0x295c2bb817d146e 0x28de2bf84eb03c2 0x14b428981891239 0x21f43f6856d02fa)) (q (w 0x187c39787310d76 0x157c3f487b7096a 0x15741cb87e50afe 0xd7c05087df146e) (w 0x3d41ab845108a6 0x1edc3f4857f146a 0x16fc21485df0b82 0x13ac2dc85db0fe6)))) (q (q (q (w 0xdd42884a37852a 0x13ac0b88a2114e7 0x14b45394a218afe 0x28dc510857702fa) (w 0x15fc51a83570fc6 0x176c2ef87b70fd2 0x288614a84eb0b72 0x279425480511271)) (q (w 0x16e42df842d1442 0xa54275857f146a 0x3d607a87e90f6e 0x136c28d845b0c29) (w 0xaec3ef83d70b16 0xa5644887db0c9e 0x116c49cca651465 0x28863ef83d709b6))) (q (q (w 0x4a4106808f0e89 0x163c041c0650106 0xd9c1eb83c909be 0x1c1451087e10fbe) (w 0x1cbc39886df0d76 0x1fcc2dc85c10c3e 0x29243ed4a218fd6 0x116c2284a339122)) (q (w 0x14745288a6d06be 0x1f7c1eb8a330fe2 0x1fc251ac7eb0fda 0x1f7c1b38a511466) (w 0x1fac3f68a350fc2 0x28de013828c946b 0x28d2539c64f14a5 0x28d627284b51472)))))))) (q (q (q (q (q (q (q (w 0x28cc3ec8a090bd5 0x28e63f487d70626 0xa2443d81a70121 0x5f415786150c9e) (w 0x147410687f10bb2 0x163c094845b0a36 0xf5c26f84db0b16 0x1b7c3828a390fbe)) (q (w 0x170430f872f0e62 0x151c29f8a350b7a 0xef42af87b71442 0x1fac3f683c30ae6) (w 0x15bc3f984b50ad6 0x28863f480f506ba 0x183c13388911455 0x270422d8a6d0a36))) (q (q (w 0x28ae3f687e90f6e 0x183c22d851b14d9 0x21ea51ac9c1055e 0x5f40d882bb0122) (w 0x8343f885d90c2a 0x4a422d851b0a3a 0x137c26d858b0b1e 0x1b7c38287df07ae)) (q (w 0x170430f872f0e62 0x28843208a4f0b7a 0xef42af87b7096a 0x1fac3f683c30ae6) (w 0xd742b787f30ad6 0x66243dc7e901ea 0xa241458a21804a 0x116c23c86f69473)))) (q (q (q (w 0x5fc48880b50a12 0x5f415782890516 0x5cc51044798bb2 0x1f9237bc2890516) (w 0x13c537487b90f6 0x29be2df855d1443 0x287a53ac51b1199 0x1fc452785bd08f2)) (q (w 0xd9c53784e514a2 0x1f843f287df0f2a 0x12bc320864309ae 0x1edc43d87e30952) (w 0x15cc1df83b70abe 0xd742b587eb0fda 0x29b243dc7e901ea 0x295c52d4a6f87ae))) (q (q (w 0x144428980290312 0x9b40be85eb0a62 0x15fc2dc85bf0aba 0x15bc2b9887b09d6) (w 0x1edc07a835d076e 0x16d451540f58fd2 0x1b7c382829490f7 0x187c0be872f0e62)) (q (w 0x1fa43db85c10bb2 0x14fc43d85ba852b 0xf5c14a8a330c7e 0x1fb407a855f0fbe) (w 0x91c51a817c852b 0x116c26d487b8b6a 0x1cc414489110dbe 0x187c0be872f055e))))) (q (q (q (q (w 0x21ec2dd85c10bb2 0x18fc29f87df07ae 0x3d42af87e90f6e 0x29cc43d453f8fda) (w 0x157c3f487b704a2 0x137a43dc7ed01ea 0x4f43ca4a2b91da 0x1cbc39886df09be)) (q (w 0x1f6c25a85c10c3e 0xb7c5384a358c9e 0x146c53442df85ba 0x137c2c5845b0296) (w 0x1cc436f870509b6 0x151c16f86250e5e 0x193c3ed8a350b76 0x1f7c1eb887b0c8a))) (q (q (w 0x1fcc25a82950a7e 0x1fb42af856f0ae6 0x14fe16a88c485bf 0x7840f4855d0b6e) (w 0x191c32785770fb6 0x107c21189c10c7e 0x3d43f482df06ba 0x137c090879485bf)) (q (w 0x1c2c36b86e3091e 0x1f7c1eb858b0e12 0x157c2b787f3096a 0x1fc428e80f507e2) (w 0x1fac3f687e505be 0x162c4d3843490f7 0x291a4d3c3d706ce 0x269c3ef40d781ae)))) (q (q (q (w 0x101c3f0897b134f 0x1fc428e887b06ba 0x157c3f487ed05be 0x1f943f580f507e2) (w 0xad4152895a85bf 0x1edc3268611144a 0x46c3be487b8fd2 0x4a416e80ed0212)) (q (w 0x1b545118625091e 0x1cec39186dd0e5a 0xd9c21a86c50d92 0x1f8443d897b0fbe) (w 0x109420f84230842 0x1fcc1ae84b5080e 0x1fa416f85690ad6 0x1fac07a83f10abe))) (q (q (w 0x193c53141098fca 0x107c3f489c105bf 0x269a43dc0f50846 0x269e3f8897b0a3a) (w 0xfc42af87ed10f6 0x1f842a284230b76 0x1fa41db835d080e 0x1f7a43dc7eb01ea)) (q (w 0x289c4bd843506ce 0x123436987310d8e 0x21ec2b487f3096a 0x107c21187e10b76) (w 0x15141db835d080e 0x1fa43db8109072e 0x1f943f580f507e2 0x163c04183c88213)))))) (q (q (q (q (q (w 0x1b7438186bd09c2 0x1b14364873b0e46 0x29d2041c3d7086a 0xafc376861509d2) (w 0x1764352817d0db6 0x11744e08763069e 0x116c2a2c46108ca 0x1f7c1eb83670106)) (q (w 0x1edc3da87dd0c7e 0x157c2d387e90fce 0x1fb43f580f507e2 0x39c06282948d93) (w 0x3fc3be80b3097e 0xafc00781cf005e 0x17642ae817d009e 0x12b420787b70b62))) (q (q (w 0x11943b1845b077e 0x1b243ef83670106 0x1fcc1db83a90ae6 0xf0c2b587ed0ade) (w 0x1fa4204835d077a 0x1f842af83f10fd6 0x3d408487e30816 0x1b2451942958fca)) (q (w 0xef41e183a90ae6 0x15ac3f2840b0fc2 0x4243f1840906ba 0xa5453387e901ea) (w 0x146c232876308b6 0x1b6c37684e9119a 0x118422e834f0d4a 0x169c3ee83f10106)))) (q (q (q (w 0xf5c1b387e70f6a 0xef41d483c30fbe 0xd742b587ed0fca 0x102c3f087e90812) (w 0x1fac07a81090fc6 0x15ac3f689a70abe 0x102c20487e106ba 0x1fa43f281090fc6)) (q (w 0x1fac07a83f10abe 0x1bac394869e8213 0x4842474295869e 0x1b7c368812189be) (w 0x1cbc39687310e76 0x1b5c371812088c3 0x14742c587090e16 0x187c2e089c10fe2))) (q (q (w 0x15bc3f984b508c2 0x1f7c3f1835d07ae 0x135c203843d0f2a 0x3d41f8855f0fd2) (w 0x1fb408486410fd6 0xc6c4ef87d68243 0x1e543f487b712ae 0x4c408c877c88c3)) (q (w 0x15144bd41198252 0xf5c1b3808308b6 0xef42b983c30fbe 0x1edc3da87dd0752) (w 0x157c2d387e90fce 0x19043f580f507e2 0x4843f087ed0212 0x4f419f87da8a8b))))) (q (q (q (q (w 0x1c6234fc6410252 0xbc44ab46c98db6 0x27044d346d792ba 0x15141ae841f0846) (w 0x157c3f481210fc2 0x19043f580f507e2 0x140a090c7ed0212 0x4843f245458a3a)) (q (w 0x1f6c2a3853e8243 0x289c13782b50b76 0x19043db8611144a 0xd74211841f0212) (w 0x3d43f481210ad6 0x1d8c11d8a5c8a7f 0x4ec09b87db0e8a 0x1fa43db8129027a))) (q (q (w 0x1b8447c843690f7 0x284426e8123119b 0x14fc4bd879510f6 0x42432083f1096a) (w 0x1fcc20487e30ada 0xd7420387e10ad2 0x3d43f481210ad6 0x9fc46841098fca)) (q (w 0x69430a41218c26 0x5f2091c5310a26 0x108c2ec835d0ae6 0x13ac09186110a7f) (w 0x73c2ae49a78afe 0x1f7c28d8a6e93bf 0x144a511c4490a22 0x18e2512c5310312)))) (q (q (q (w 0xd7420f842113f2 0x1d124fcc56f0baa 0x13741f181290122 0x1cbc39886df09b6) (w 0x12b2513c4b50c3e 0x289c3f1840f127e 0x15740c581a70346 0xefc1de83c30a26)) (q (w 0xd743f98531076e 0x170421185d50a7e 0x3d42af87e90f6e 0x62e084857f09d6) (w 0xdcc21f8a570241 0x29b428d85110a26 0xedc2ae87df07ae 0x1fa43db835d0822))) (q (q (w 0x16ec054857f0abe 0x3d408484eb0316 0x174436486a88243 0xf84132801706d6) (w 0x187c21a843707ae 0x1b7439686c709b6 0x1b44369873b0e62 0x15741cb848d13fa)) (q (w 0x101c2bb87e103c2 0x12d40908357082e 0x1fa43f387dd0916 0x3d41f8855f0b4e) (w 0x4242bf84eb0a02 0x48630c85ed0fda 0x15cc2ae8a210959 0x10241ae83b7077e))))))) (q (q (q (q (q (q (w 0x27e2132c57f09d6 0x9943f145d18c8e 0x13ac0c581210b76 0x17443f987ed0212) (w 0x1f943db87e901ea 0x62e351834e8243 0x2894091864f12b5 0x4242bf84eb0a7e)) (q (w 0x1edc3f480f508b6 0x15fc16f864484cb 0x13ac13285bb0212 0x289a090c1210212) (w 0xf0c28981a70346 0x14fc1ae8531077a 0x13ac2af85c10846 0x17443f981090afe))) (q (q (w 0xb7e3db87e901ea 0x1b74351ca1509b5 0xe5c24686d10e76 0xd5c2bb81e10aba) (w 0x16ec0548a230822 0x13ac1f8855f05be 0x4843f681090afe 0x17443f984b50916)) (q (w 0xb7e3db87e901ea 0x1d8c15882bd12b5 0xd7420387e108ca 0x16ec133817d0ae6) (w 0x116c1328123134e 0x4242bf84eb05be 0x1fa407a81210c82 0x28c2132c7e50f6e)))) (q (q (q (w 0x12fc2dd826b04d2 0x14c4536853f02fa 0x20c1af85110a36 0x15fc27583f10abe) (w 0x3d42e887f30212 0xb7e1eb87b70fd2 0x269c3b182b702f9 0xb7c22d84650246)) (q (w 0x1f7c1de85730786 0x12543f0835d0fca 0x1f8c251840b0812 0x1edc090864104ca) (w 0x15fc27580f50fd2 0x1a8a090c7ed0212 0x187c39787310dbe 0x9963f984b50b82))) (q (q (w 0x189424782c90fb1 0xdcc39b86d114ae 0x1b7428886e70e76 0x29b426d851b0dca) (w 0x2a420887df07ae 0x122c1f882650b76 0x12d4275857f0aba 0x4a407242658fe6)) (q (w 0x144436f844d09be 0x5cc397853d0e62 0x232c2f582770c3e 0x195c30f42b78b82) (w 0xdcc0ca42c98b16 0x5f42888513048e 0x295c12b42df8a7a 0x144c1b981890a7f))))) (q (q (q (q (w 0x5cc2bf84eb0a22 0xdcc146853e8ba3 0x17440d48519089a 0x5cc322865311b2) (w 0xf5c15b85bb05be 0x11cc20687630fbe 0x12d4132845b12f6 0x15bc2b9855d0fe6)) (q (w 0x1fa43db835d076e 0x15fc27580f50abe 0x4843f887ed0212 0x144c014837484cb) (w 0x1b2c21a42b78a22 0x1464384835f0e16 0x146c29e81a90b16 0x25ec3ef83d7056e))) (q (q (w 0x1fa413284070fc2 0x13ac07a83f10abe 0x4843f681090afe 0x1444456851884cb) (w 0xf5c28d858a85bf 0x1cec38187df056e 0x1f844bd84350d8a 0xfc42af82650892)) (q (w 0xb7c1af87ed01ea 0x424275857f0242 0x20c3ef42658fd2 0x25ec1ae83bd0786) (w 0x1f8c20584090fc2 0x3d41f8855f04ca 0x48416f835f0fda 0x1fa408484eb0afe)))) (q (q (q (w 0xe9c4ef40838fca 0xdd40ca85188243 0x91c12581210006 0x13ac15b852d02fa) (w 0x101c21185bb0afe 0x15b42b5835d0812 0x3d43f487b70106 0xa32041c10909d6)) (q (w 0x293c2df40f58556 0x48651e84588213 0x188c16e82d512ad 0x1cdc09085bd0b82) (w 0x12d426d86e50dce 0x175451e85bc8243 0xddc22c81210fe6 0x11fc22d81090a9a))) (q (q (w 0x1fb43ef83d71272 0xaac4e98a528213 0x2474090c0cb051a 0x2472084c109135e) (w 0x141bb84590192 0x175431a41098212 0xe5c2ac42658c8e 0x1914327895c8a7f)) (q (w 0x40c4f541098212 0x17461bb845912ae 0x1f5c2e889af0241 0x1f8c4f687b71236) (w 0x1f943f4835d0212 0x486301828a8213 0xa2449584451221 0x257412882ab0516)))))) (q (q (q (q (q (w 0xc6c3eb864112ae 0x42608485d18f2a 0x13942de892b08f1 0x27bc128864f0556) (w 0x27da23cc95712ba 0x281432d851f0db6 0xe6c1ff80130002 0x21f41e484350872)) (q (w 0x1cec37c86b90d8a 0x136c37286dd0dce 0x14e21cdc3d706ce 0x1edc23c465b8352) (w 0xd9c3f487e10fd6 0x1fac08487e10fbe 0x91c2de4109923a 0x243426d46a98bb2))) (q (q (w 0x11e43eb46c78872 0x1f7c3ca83670636 0x27ac465828a88f3 0x255c12881cd0b7a) (w 0x116406384888d93 0xf8c3a246d188a2 0x1c26352834e8da7 0x1a0c28186db06c6)) (q (w 0x6742dc816909ca 0x16442e085cd0b9e 0x1be4386889d0bee 0x158c37286e70e4e) (w 0xf5c28e8a6d09b6 0x1f8c1d084a8915b 0x116c45684b3096a 0x1f743f287df1272)))) (q (q (q (w 0xea43f587e70f6a 0x1fc43f687e906ba 0x9b42f548d98212 0x1f7a49fc5b90b7e) (w 0x25ec4adc4b5115a 0xea43f387b50fba 0xd743f287eb0fe2 0x23643f481090fda)) (q (w 0x1f7c4bd88ac934f 0xe8425484b30fca 0x1f7446c89a70fc6 0xea43f587e70f6a) (w 0x1fc43f687e906ba 0x7544e548d98212 0x1bec39085670e46 0x170439485f10986))) (q (q (w 0x139427485b90dd6 0x169c3f387b50fba 0x1fb41eb87eb0a3a 0x159e32586348987) (w 0x136c19084b30fb6 0x170439d86dd09c2 0x140c45188a50de2 0x1fb41eb87eb0a3a)) (q (w 0x1f6c2e085668643 0x136c44d889d0966 0x24722b3c6dd0e3a 0x130c190835f0da2) (w 0x1f943ef893908b6 0x1fa41ae83a90106 0x23643f981090fe2 0xd9c26183208da3))))) (q (q (q (q (w 0x20c4bd84c38fbe 0x1f843f883a90fd6 0x236436887e50fe6 0x1b4608487e906ba) (w 0x1bee06382a90515 0x257418d87d704a2 0x22b4239876312ae 0x1f9c3da87dd096a)) (q (w 0x19e244dc7950fe2 0x1644237846b03aa 0x1f7438185670b16 0x159e3f9851d0fce) (w 0x136c33cc8950be1 0x18ec31b84b30b82 0x1bee37d87629147 0x228c3eb847304a2))) (q (q (w 0x1b5c4ab895d0636 0x1f8c1eb889b0fe6 0x135c3f287950fbe 0x1fb43f8851d0752) (w 0x256a44dc6410fd6 0x1fac3f387b50fba 0x1372451c7f10752 0x130c3f948d98262)) (q (w 0xea43f5897b1146 0x226c3f087f10fda 0xd7408486d10fca 0x136a261c0830fd2) (w 0x1cec36e85670c36 0x140c52888a50de2 0x25ec272836707ae 0x1f942a987df0f2a)))) (q (q (q (w 0x1f8426187e30742 0x147436886431136 0x20c3f681090fe2 0x1fa41ae83a90fd6) (w 0x130e2bc8a4c8213 0x11cc22980c30ec5 0x19444ae40c388b6 0x4242bc86450acf)) (q (w 0x226e32486448da3 0x228e1e3894709bd 0x1744368495b80d2 0x269e368848b09b2) (w 0x1edc30c86c9143d 0x18ea364c7950fd2 0x190436487f30dae 0xffc1f989f48d93))) (q (q (w 0xf1421a8523002a 0x1ae436285030a12 0x1b74373873b0df2 0xd9c26d86c70dca) (w 0xbec1828a52802b 0x12dc3f9877d0c76 0x1f844bd8015096a 0x15643f284e50d92)) (q (w 0xecc1dd87df0aa6 0x269c3f8853b079a 0x1ed43ee86d10c82 0xd743f580830fce) (w 0xfce08485790fd2 0xffe26b84790fc1 0x1fa43db864d0c8a 0x252427044798af2))))))))) (q (q (q (q (q (q (q (q (w 0x1d1409d80690a13 0xf341f2846306ce 0x1f843f287df0f2a 0x1b4432084d70a76) (w 0xfcc3f184790fe2 0x1fa41ae81090af2 0x24e2084c7eb0106 0x1ae443e43e588ee)) (q (w 0xe6c36e83990e76 0x9943f984b509b6 0xd9c1eb845b084e 0x15e43ef87ed1382) (w 0x1f9c3da87dd0c7e 0x1fac04185a70fd2 0x8ec3a243998bae 0xfce09e813b0fb6))) (q (q (w 0x191223cc6e70db1 0x28ca291c7e10732 0x193c3ed86c594aa 0x1f843f283990a46) (w 0x4242eb85bd07ca 0x270421384a88733 0xf9631f85790a96 0x16f2291c1030961)) (q (w 0x193c3ed85d70d8a 0xe643f183e50c8a 0x4242eb85b90fd2 0xe621f2c5d10733) (w 0xf961f2848b09b2 0x174605b81371401 0xe641f283ff0fc5 0xe663f587e90f6e)))) (q (q (q (w 0xf9625a85610735 0x1fb41ffc5790c89 0x1f7c1b389bd07ca 0x1f7449c87e112f6) (w 0x1fc42d387e70f6a 0x1fcc21487eb0732 0x2272362c1090bb6 0x35a364c87d113e)) (q (w 0x17d421c8291016a 0x1cec385871d0d96 0x281c35c86bf0252 0x15e429d83cd078a) (w 0x25ec1b386c90fda 0xe5c3ef89390fc2 0x1fa436287e30952 0x1fac1cc87f10106))) (q (q (w 0x10b421784290b82 0x29b206bc7e50212 0x12d445686bf8ac2 0x12a41eb851d0fc6) (w 0x1f742bc854b0fda 0x1f7c32287e70f6a 0x1fac1cc87f10fca 0x18d43f9845b0b72)) (q (w 0x20c06b8109084e 0x25ec1f28a508d8b 0x1fc43f387b50fba 0x1f94368c7e106ce) (w 0x1b663f587ed0b4e 0x1fcc3f2897b0641 0x16e427287f10db2 0x1f7c3f083670af2))))) (q (q (q (q (w 0xf5c26d46d98fd6 0x12a425987e512f6 0x1cec36e86d90fc6 0x14741b385030de2) (w 0x1f7c49c87ed0fc2 0x1fac04185790a96 0x16e427283990fe2 0x35e32286c501ae)) (q (w 0x1f943688a6b0fd9 0xe643ef87eb0b4e 0x16e427285bd01ae 0x1fac1b383208a97) (w 0x19243f2897b0fbe 0x16e4272854b0fe6 0x35c1cc87f10106 0x14c1d3454b8fc2))) (q (q (w 0x17c2362c5550aa6 0x167c398851b0e3e 0x5f431182390e5e 0x1bfc2b281d103b2) (w 0xd3c3a286a50db6 0xf341e983cf07b2 0xf9427287ed002a 0x1ed43ee87df0d8a)) (q (w 0x122c3f487e70f6e 0x25ec5178015896a 0x177c2ed87f30fca 0x20c2d3854b0b82) (w 0x1fc4084841706ae 0x35c31f87eb0732 0x15143f641d98fc2 0xf5c35f43cf8fd6)))) (q (q (q (w 0x1f7c1e9c51d115a 0x1f9c3da87dd0fda 0x1f9425a87eb0fe2 0x16f449c845b14d6) (w 0xf960ec80d70732 0xf942a5c4291271 0x16f20ecc1d90212 0x1fcc2ed864b14c6)) (q (w 0x76606b810903b2 0xf4c528861b1149 0x1f743ef83e586ce 0x13943f587e70f6a) (w 0x1f843f2897b0b72 0x167e3f683990fe2 0xf5c3be8147140d 0xe5c3ef810f06ce))) (q (q (w 0x12a4255863d0fb6 0x1fcc260864b0862 0x1fac04187ed0b3e 0x1f8c3f087e512f6) (w 0xe6408480d703b2 0x43e06b85bd14d6 0x25ec36485670fd9 0xe5c3ef83670fca)) (q (w 0x43c2e0842d0952 0x1fac1cc87f10212 0x1f840ec87e301ae 0x21f44ac86f4821f) (w 0xd9c2b387ed079e 0x13943f283970fbe 0x10a421385b90952 0x4243f587e1021e)))))) (q (q (q (q (q (w 0x1f8c06b83990fe2 0x152c4f440d783b2 0x1fca06bc10901ae 0x1f743f683e50642) (w 0x16e427287e70f6a 0x1bc2087c7eb06ce 0x21ec28184e11142 0x25a42ce81710a36)) (q (w 0x1f5a0ecc7eb0fd2 0x5f45008247017a 0x76411c823307e6 0x14ec1e683eb0f2a) (w 0xd9c3f2897b021e 0xd5c3f487b70fbe 0x190c32087f10fd6 0x16e427285bd0fc2))) (q (q (w 0x20c084839901ae 0x13941cb8552817b 0x43e1b383e50d92 0xd5c2d380151379) (w 0x1fcc2ef85c1082e 0x563ef83670bb6 0x281c08c81df10f5 0x15542a98397094a)) (q (w 0x4663ca86430c82 0x76411c823302f9 0x1f8c3ca811909ca 0x14ec1e683eb002a) (w 0x1f7c1b3810f0fda 0x1f9c3db87b50fba 0x190c32087eb0fd2 0x176c3f987e512f6)))) (q (q (q (w 0x17042ef842f085a 0x1fc406b87e1017a 0xe64041810906ae 0xfcc0b88968802b) (w 0x1f5a05ec7e910f6 0x257418d84730df6 0x1ed43ee87ed07a6 0x12d43f587950fce)) (q (w 0xa9c16e833a821f 0x1f5c39b89690c46 0x257418d86e70476 0xf341f584df0dca) (w 0x12d4087853b017a 0x17042ed85b30fe6 0x1f7c3f186c513d2 0x5426b87e50f2a))) (q (q (w 0x1fc406b86410c86 0x1fa408483570732 0x7740e740158106 0x146c2f840bd859a) (w 0x35e3f882b712f6 0x2994084c0a1001d 0x1c7406b84d708a6 0xe9c43e86b90e76)) (q (w 0x1fb41cb87b70fbe 0x14c3f482df06be 0xb2c3288592821f 0x1c84391868d0c8a) (w 0x3c3ec8a6501ae 0x279407680a505a2 0x8fc2e081b90f6e 0x1fcc2eb84290b7e))))) (q (q (q (q (w 0x138208cc5b90bb6 0x1b8434f85a1079a 0x1c840be872303b6 0x25ec06b87950a5a) (w 0x46432084d7056e 0x2f413687e9074e 0x175c08787b700a6 0x17043f283570852)) (q (w 0x154c4a085bf0b72 0x542bf808309d6 0x136c08f8a1a821f 0x3c06180a50136) (w 0x1b7438e80d706e6 0xd7c43e86b90e76 0x1fa43db87f105be 0x30e3ef87ed07ae))) (q (q (w 0xadc4d7810908a5 0x19142fd85f90a26 0x2f42dc85c10186 0x298a061c7b70b7e) (w 0x18040be81db0676 0x9b43f487b70a62 0x48c129819481af 0xadc0148443001e)) (q (w 0x24fc06b85110a26 0x2f42dc86410c76 0x1edc4a085bf00a6 0x1fa4087835d076a) (w 0x15fc04184eb0aa6 0x192431d40d7802a 0x424526893e8213 0xee43f180d70186)))) (q (q (q (w 0x43c1ae83a1076a 0x2f41cb87e90fca 0x16fc2bf855300a6 0x20c00a894109d6) (w 0xaac4ae40158f6e 0xa2205ec91b0fae 0xe9a061c28b004a 0x156416d80d780a2)) (q (w 0x4661558610821f 0x96a04dc09b12c9 0x5840ca41b982ca 0x76627f85e6832b) (w 0x962119c4ff0bd1 0x58c0e7423982ca 0x8ee27f85e4839f 0x232a12bc16504ad))) (q (q (w 0x13fc2f5425989fe 0xb2e27d853684b7 0x14f2190c4fb0a71 0x13f42bb439989f6) (w 0xf4e0b288d0879f 0x65a1f2c4d71359 0x13fc4d9419782c2 0x10c627f89fa87e7)) (q (w 0x246a221c42d1399 0x13dc2e945378632 0xe7e1a2839e89ef 0x15920aec15d0481) (w 0xd1c202424189ea 0xd0e1a1836a868f 0x13a21b5c15f09cd 0x314520415f82be))))))) (q (q (q (q (q (q (w 0x139e1928912880b 0x248a1a2c3450739 0x1194525439d82da 0x14e6003862689d3) (w 0x229dc65d0001 0x19ac01f40018cb2 0x14f633d8168807f 0x5a22a5c67d02d1)) (q (w 0x1a040b445658cfe 0x5a634181688acf 0xdfa1a7c6a1069d 0x1adc1d8437f8d5a) (w 0x1cc4361841c8763 0xdfe385837e883b 0xfa1d8c70b0761 0x1a74337403f8dce))) (q (q (w 0x164e34e86728aef 0x22cfc7290dd5 0x1cac2a540018e56 0xd3e395834e8a97) (w 0x62a2b2c71b0ac9 0x1c042b3418b8e36 0x174e36d86b28acf 0x19b22f2c6db0e11)) (q (w 0x1a4c29d45e78d26 0x5860b0800e8a77 0x3a0b7c16f001d 0x58c007416782ce) (w 0x5960b2800e82c7 0x3a0b6c16d001d 0x1f4400745e98f26 0x17e63e7800e8bd7)))) (q (q (q (w 0x3a2fdc77b001d 0x1d0c00746278fa6 0x1e003817c801f 0x5f2005c00b02f9) (w 0xd241b5400d801a 0x57e1a4815e82fb 0x57a0bec4f102f9 0x108c218415f89e2)) (q (w 0xdae27f84428693 0x14e2218c04f12f1 0x64c12b444389fa 0x5941b9841089e3) (w 0x252c35d45398152 0x197615587d68cb3 0x592335c3130fb6 0x1682336c00b000e))) (q (q (w 0x28c4e3466f877e 0x13c0824673800a 0x23f421b467b85ae 0x10844f1467d8bea) (w 0x16ec21185be8cff 0x1a0e3e484908d03 0xb8425c80f30c4a 0x1a36180833e81e7)) (q (w 0x1042349c069078d 0x2a4208469d8146 0x195e32b86208d3f 0x1c4b146a18b1e) (w 0x16f2352c00b001a 0xbc431d46ad87e2 0x32406589628d67 0x1ae61b989628d6f))))) (q (q (q (q (w 0x1af235dc90f0c45 0xaa43b146bf8e26 0x16ac35f83c68d87 0x1b262af861e8d7f) (w 0x10da368c7c9091d 0x19f236cc48f129a 0xc6c32e40b98172 0xad415d86a48cbb)) (q (w 0x2314335467d8fd2 0x7841e7466b8fb2 0xcea372c55d0db7 0x582373c20d0522) (w 0xa5c05c46eb8042 0x198633085f48173 0x1bc62e184b905c6 0x1fca37ac09f12c5))) (q (q (w 0x158447846fb8b86 0x78c11e46ff8ac6 0xcfa380c341067a 0x1842384c23105da) (w 0x12e4247470b8b82 0x2a4339471381de 0x1c6e1548a028ce7 0x25744ab87d705de)) (q (w 0x1fa435247218636 0xb7a391c1e30d4b 0x13ac2bf81cd0d72 0x103404187e91282) (w 0x132c1ae46b9802a 0xe5c24644c98992 0x13ac2bf83f10aa6 0x109c4ec4729802a)))) (q (q (q (w 0x16440ce85f28e57 0x1bf4120472f8a4e 0x1bf60be85aa8483 0x166a398c3510d89) (w 0x16722cdc3850702 0x22321c5c5a10716 0x1cc4394473b8afe 0x1ca6245857f09d6)) (q (w 0x15fc398c4eb0aa5 0x17dc13184f68e87 0x176c20385b889ef 0x13de27b85f08ef7) (w 0x1e4e12385dd0b75 0x14ea3dbc1890519 0xf241e2803b0026 0x10e404a83470d82))) (q (q (w 0x102400a4095886a 0x154a1a3c7e906ba 0x2a360c56b0742 0xec1cf47c985fa) (w 0x23521e2c3c9078a 0x13723e7c6490af2 0x12b23e8c62311b6 0x12ba3e9c103074a)) (q (w 0x39a3edc103074a 0xd441e7487b8136 0x1cc42ae808303c2 0x1912446c57f09d6) (w 0xe14289489f8afe 0xbc416c48a18a32 0xa444d08516914b 0x64c4e98289004e)))))) (q (q (q (q (q (w 0x233426e48ad84a2 0x96c12c86f6918b 0x232e07f82d68def 0x1df43ca84bf11b1) (w 0xed436248cd81fe 0x115a468c4eb0e62 0x9a411c48d586e6 0x114246cc2db05b2)) (q (w 0xe3c3e7459b8b36 0x15a42cd83898712 0x16ea2cdc6490af2 0xb62489c5dd0496) (w 0x248e0e6891b81f6 0x253625680a70825 0x25661d380090821 0x188a4b2c3670869))) (q (q (w 0x70c1e7497985ba 0xb624bdc55d0aa6 0x162a4d0c2ed0386 0x16b24d3c3d10ac2) (w 0xa224d6c23f07e2 0x12fc26f49b384a2 0x15741df86da937b 0x170430746db8aa6)) (q (w 0xf1435789169397 0x2736458858e8d5f 0x2766155864f0675 0xb844efca3b09bd) (w 0xa40ca49e3897e 0x13824f4c5130a22 0xe841ae49eb88b6 0x100405d843a93eb)))) (q (q (q (w 0x11ec23b835c8177 0x235606588d493ef 0x117625d845d09b5 0x27e62888383056d) (w 0x27ee241848106b9 0x21fe21383bb10fd 0xd724a6c94d0951 0xaf430a49fd8ade)) (q (w 0x12fc4ef4a058c9e 0x178c152860e93bf 0xbe431d4a1b8c8e 0xbd431c4a1f8ae2) (w 0x1912510c6470bc6 0x29411c4a2389ae 0x1f5a513c2d505b2 0x15fc2764a2f8516))) (q (q (w 0x1ad629d86b49463 0xf241e2806d00de 0x156a036c3670176 0x93c147406f89da) (w 0x28ce15286108177 0x28d6179824305ad 0x185251ec2750465 0x291e2988a41855e)) (q (w 0x14cc2ce81ab0c29 0x292e32385690af2 0x1992526c1730465 0x1a92528c737079a) (w 0xa3414581890486 0x294e0e681c30d6e 0x23b626e88ed0921 0x524b2c3fd12c9))))) (q (q (q (q (w 0x15fc1c189f9087e 0x16ea21fc73b09d6 0x176451941218242 0x296e0e182d494ab) (w 0x48c4f44a5d84a2 0x299e20785be94c7 0x1382534c9dd09bd 0x94416b4a6b91c2)) (q (w 0x1fb41eb83c494df 0x154c37685790ba6 0x229c28184e502be 0xd9c21a86cb11c6) (w 0xea41d087430fd6 0x54041834707e2 0x1faa1a3c7e30b4e 0xa540af4503887e))) (q (q (w 0xfdc35a839e8ba7 0x10d401d8013069a 0x23ec43e83c9012a 0x136c36386dd128a) (w 0xbec267401387ae 0x175432382650c6e 0x2562ba86368077 0xd362dc869f0b75)) (q (w 0x28e21cfc2ed0675 0x167c29e43f784a2 0x1ad60d783208d3f 0xd14355834b0685) (w 0x5c01e80930a76 0x10dc21a848d091e 0xd0e0f081ce8127 0xd1629985290331)))) (q (q (q (w 0x137a1a5c5710c6d 0x163a29dc3e3028a 0x229e26f86ab93ba 0x188a049c3fd0125) (w 0x225426e4a718b86 0x29ce155833c912b 0x29d620680c908a5 0x524bcc5c112f1)) (q (w 0x8dc3524a77883e 0xe24395835c94f3 0x29dc24243898ad2 0x1cae1348256890b) (w 0xb6a53bc5c10b79 0x9641454a7b84aa 0x26ea53ec2510b7a 0x25e42de49bb876a))) (q (q (w 0x179438c497985ae 0x162c4ee84e08e33 0x2a0620f841494ff 0x149433cc67909c1) (w 0x1b3438b4a8387c2 0x27764ee8590950b 0x10da543c3e309a6 0x178c3084a8987fa)) (q (w 0x2a362ee86389517 0x255a53cc23114f1 0x2a463528a8f85d6 0xd0419e81af03c6) (w 0x1df254ac60b1527 0x20410d4a9782a6 0xd8c34383c906fe 0x17242e586ff0a96)))))))) (q (q (q (q (q (q (w 0x7543da87dd0fce 0x206331858b0b22 0x110450880ed08c1 0xe6c00a87e107e2) (w 0x12d431180810fde 0xc7c3da87dd0fce 0x243c36e8945071e 0x1b8c33189a70dbe)) (q (w 0x146c22d812909c2 0xbbc4ab41d587ae 0xd1c20587e086ff 0x188c04087ef002a) (w 0x1f8c1bf877d097e 0xc8416e819b03aa 0x8342bf833b0fd6 0x2514331890f0b22))) (q (q (w 0x138436e86e30dbe 0x116c18f87ed07ae 0x4a4305838f0a36 0x12fc53041d58c8a) (w 0x2a540ea87de88c3 0x1a920eac7e50fe6 0x1faa2e4c39f05d6 0x17240cd85310102)) (q (w 0x1b744a2831f12ae 0xdfc3be84bf0c46 0xcec16e86df121e 0x1b8c3318591041a) (w 0xf5c549812909c2 0xe6c3f04a618a36 0x54394843d0fd6 0x1f743f38a610fde)))) (q (q (q (w 0x1b74475838f0f6a 0x12fc2c5855f134e 0x83419d837f0efa 0x138437186630b22) (w 0x146c3ef83d70252 0xe6e22d860b1526 0x1fbc298806d0fd5 0x1e544ab83470b92)) (q (w 0xe6c3f184d70fc2 0x269c2c8820d0676 0x1b8c4a288fb0cc6 0x1f7c1eb84e10dba) (w 0xe3c28d87b50fba 0x116c3058a930252 0xd1e52787ee80db 0x1fcc3f6806d03a9))) (q (q (w 0x1ae4242406d8fca 0x243c31185c30fde 0xc1c25f84dd0dbe 0x4a416e837f0efa) (w 0x6bc0d983410676 0xb2c1cc817302e2 0x116c3f287f30fe2 0x1ba036c06d071e)) (q (w 0x76c1e3889f072e 0x1d1411e879500d2 0x2b420e406f82a6 0x170412e86ff07f2) (w 0x11dc3b1860f0466 0x1f9c4b287e108fe 0x116c3f987b50fba 0x110451740ad8fde))))) (q (q (q (q (w 0x8cc254826d0a6e 0x27dc23b83a10c1e 0xfd435741d58fd2 0x7543f08367086a) (w 0x148428f80ad0fc6 0x1f743f3889f0fd6 0x1fbc3f9856108b6 0x2b61eb87f3097e)) (q (w 0x183c0eac4290465 0x1df403781730597 0x23ec4a286df015a 0x163c2af85910dba) (w 0x4a427086e30cc6 0xcec106845b067a 0x24aa037c7ed07ae 0x1f5a1cdc957149e))) (q (q (w 0x1e54527831b0512 0x11de35281a3083b 0x147e2ec84858736 0xcec3ef806f0c1e) (w 0x8f40bb82ca80df 0x148619e833b02a6 0x14de1f186ab09a5 0x7343eb86b70515)) (q (w 0x121c3ca89570636 0x1a9411e826d02aa 0x13b42ad81db0c1e 0x135444f8351076a) (w 0x109c19e833b0a42 0x183c28f8427149a 0x1b8c331858f0abe 0x1f7c03783d709c2)))) (q (q (q (w 0xcec19e820d0252 0x1b422d87e50fda 0x243c4e5862280df 0x13843be86df097e) (w 0xb741a0812906fe 0x1ae613a860e8d57 0x1aae35c87230d55 0x18943f580ad0101)) (q (w 0x23ec4878623113e 0x1b8c36f84bf128a 0xdfc270877d0dba 0x1fbc16e831f0252) (w 0x116c1eb86ab0336 0x2b42c840818fe6 0x1b7c4a288fb0cc6 0x137429b86dd0dc6))) (q (q (w 0xbbc3be84bf028a 0x83411a874512ae 0xf5c35580810682 0x183a040c7f308b6) (w 0x1ae404084270466 0x1f42040c7df0fda 0xdfc3be80ad897e 0x1f42355c2dd0252)) (q (w 0x11da391c4bf028a 0x1aac394c34103c6 0x1ae4040860f0b82 0x116c3f287f300de) (w 0xaac48e406f80da 0x1482037c06f0103 0x147c214823302e6 0x33a28fc33b0c1e)))))) (q (q (q (q (q (w 0x1114290c025013e 0xc6c3eb82890516 0x8f416b81550f2a 0x269e0b9817704da) (w 0x269c11984850675 0x243c31182e10fb2 0x1df425f84dd0dbe 0xcec19e81290a3e)) (q (w 0x10a42e0845b0fe6 0x1ca411944858c1e 0x1fcc24286b90d56 0x183c21485c108b6) (w 0x1b43f2806f0102 0x173417388f080df 0x18941ee83e10a4e 0x243c2c7858d0c3e))) (q (q (w 0x137437186df0cc6 0x1df435284bf04ba 0x1d1411a8153045e 0x1ed43ee87e70a6e) (w 0x2a421eec129041a 0x1df43918745046a 0xb743f785c306fe 0xdfc3be448583c6)) (q (w 0xba4311451f897e 0x159c37f868f0976 0x22142fa872f0532 0x1b7c3708663121e) (w 0xf8c26983170dc6 0x5443a287630f2a 0x1f743f3810702a6 0x2a0c2b1831f0f6a)))) (q (q (q (w 0x57235cc1290b86 0x16a42d583fb04fa 0x14f4377868902fa 0x149c0aec6ff0cbe) (w 0x22742fa82e505c2 0x243c44286230be2 0x1b7436f86e10e22 0x1ae43be84bf09ba)) (q (w 0x1f743f385c31506 0x9f62b181290f6a 0x10741fdc1a30479 0x1d8a1cdc1530736) (w 0x1bfc3a2829d02aa 0x173c2e683e107c6 0x147444e85f70b22 0x198c442843f0fd6))) (q (q (w 0x12fc26e86e30dc2 0x9f43f7839b0efa 0xcf4106812907ba 0x1ed43ee87e70676) (w 0x11da1cdc45b0fda 0x1fc424281e3151e 0x141223bc7e508b6 0x16ec0bf848589ca)) (q (w 0x1a26527841d0b53 0x220421f87eb0a3a 0x12fc3f784dd0dba 0x1aac3be85c10b86) (w 0x11dc1a0812906fe 0x116c3f287ed0736 0x8bc3a2439b8fe2 0x1d8c15088bf0d4a))))) (q (q (q (q (w 0x6ac18d87210fae 0xcfc22d843f8f2a 0x1ae652f84dc88ef 0x198c377ca150b21) (w 0xc4c15387d68e43 0xbbc18087d90d4a 0x170c330431384de 0x173437f8a168e53)) (q (w 0x17d429385250b9e 0x1b8433188850bee 0x1ed43ee87e70dc6 0xa4422d84770fb3) (w 0x11de19f820d0fda 0x1df425f87d90d45 0x116c19f820d08ee 0x17da23bc7ed0522))) (q (q (w 0x22143ec86250b0e 0x269e36f86e1121e 0xc4c3be84bf0d46 0x1892189c29105ba) (w 0x1a3c35382e9097a 0x7442b3865f0dfe 0x149c29285cf0b9a 0xa9c2fb85f50d4a)) (q (w 0x1f5c48788850542 0xc5c18d86df0dc2 0x54c3a2879509a6 0x1ed43ee87e7020e) (w 0x285e0948291063e 0x1a1c10d807f02ad 0x1f6431281d30a96 0x14942e785cd0dfe)))) (q (w 0x22142fb85f50a4e 0x1a8c36f86e1121e 0x38450b877d097e 0xe6c148831308ee) (w 0x1f9c036806f0fe2 0x1fcc3f687b50fba 0x1be22d87e5063e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,155187536629009941001522088499809878556706),(10,1094490171595145262),(29,626472924476854018960980017339),(31,129660024460957366941220875),(54,633901471296237035790085242926),(55,77380550695332637329178670),(64,1121502422503899182),(65,1094505015002120238),(73,471007622648128310583484965689894864699426),(74,9445872510601608528045),(77,116560246309013),(86,37783211944479808718897181),(92,36574286084332234618626073),(93,842273746773524627),(94,136901614223406),(97,101167352135815),(107,119860459298971),(121,4612172457219889520669),(122,1121502422369616022),(124,707150362641645626),(132,1139543212715376828),(135,71939794112170108306997418),(140,9445854496201421365431),(144,75264598406563314047271062),(145,77380440005868694613459113),(156,79169199546399),(174,18580987471327019052898901627529208483871144369638262478012450),(175,23757471843),(176,91819019944070),(177,94018043199622),(178,98416089710726),(179,124804368777350),(180,14905419600110310195234),(181,92918531571846),(182,95117554827398),(183,99515601338502),(190,23757373539),(197,14647165200672710262850),(202,819750800968704134),(203,1035929631336022183),(204,1035923583082487942),(220,1089973376486105234),(231,837765199746654346),(234,1135041812513890484),(236,1117027414004367540),(263,13577348635934796931113),(281,1135041812513849524),(284,1089971177462849682),(285,1135043461982863540),(288,1783487032405360684),(299,837769598330101906),(300,1135043461982617785),(301,1135043461982617780),(306,1139547611231781084),(318,262726901237650283485950441511291913437230),(329,1116976274834137143),(330,13097638698481107927106),(347,8781695141208057888968),(356,37783212016548400826384464),(357,633901471628318969761451409588),(367,614090803816416130059610947782),(400,1080992019110232232),(417,1067455377946534026),(418,9187564044322335940742),(419,98417968562222),(420,136355885244595),(421,1153060609203863725),(422,9003105606939157643476),(423,14499591248083033849922),(437,136355885326525),(447,106115557081245),(452,9445872508951468908748),(453,9445818464107209760944),(460,1117024664621220008),(462,589316285113278448538689577094),(463,9445602263284059603117),(472,128452353245149422426865676),(482,100957481194278136622710854),(487,1135039063399170220),(489,837771247731761298),(494,262727399961909160568850223873010455740462),(498,1094495120404332698),(505,134704738697353),(507,73450729886136926427529384),(509,8855234388183685062800),(511,17181843678),(514,100616656593031),(526,1094475876199088174),(536,130857722667147),(543,479160111835509618685060043625653106049070),(545,5111756551216299013700069774164103),(558,12987070831177098764368),(560,37782916796574629366071325),(572,3514715),(578,1612413468148555814),(609,16712081630),(612,1139536064882999453),(616,138553297944732),(617,12987016787981636993041),(625,2454451367624149555046293497446417),(627,69823878667341090608521391),(628,29319661219450040407744537),(630,16242229475),(632,69822329082286605218234503),(635,931043344219167655751412547668),(641,8966162574245081432110),(644,29319698112943135964528654),(655,58337644449360781039607854),(656,963862139881324695),(657,8191340772507713495179),(667,34156139337730741036646417),(668,69823509818040105039192202),(669,12987016787981905403921),(670,14315123789751604543522),(671,130857722789963),(674,13208413754460270772294),(677,14499591230488700059682),(690,14647165183078376472610),(691,14794739135668052885538),(699,3547409),(713,3547421),(717,9335137990867450216649),(719,3187043),(724,108207863961089858591326311),(740,5192774760518636673150503406075950),(744,29319698144468883111927833),(745,34458075653734221088358466),(754,14942313105852063088706),(755,3350797),(756,80273610948638),(757,1089951383434608754),(764,1080944184179867760),(765,702641815480746012),(787,1116972981198831736),(810,14351864145614343323654),(811,1661896989761962044),(812,2842959),(813,8855486620552901755047),(814,9187347845151942098975),(815,15089887040847405711394),(816,37783396497491139636985912),(817,3481969),(818,1932097572630560800),(819,3547423),(820,1562817797422809148),(821,1121498574213201966),(822,8412526043962317013138),(823,77380144857958016494444720),(825,1035943925054292115),(826,240188175866838093827227697166),(827,2744607),(828,36574286156395326617550880),(829,65893393987040003142942866),(830,9187347845151943131182),(831,133605831188693),(832,133605831123122),(833,1715922041670549530),(834,8228094636420488282251),(836,886438821569275147026200059950),(838,9445602257236007321757),(841,12322785372643845726225),(845,3547457),(846,981902380739747991),(847,13097638680886774136866),(848,37783212016548399215509552),(849,106391892101985108679655470),(850,810743601982406702),(851,15052993570294320398402),(852,1121529911972389045),(853,3914973047433835833407566548500526),(854,134156727500883),(855,55497297287835200326191574136708972610),(857,9445872506202152771771),(858,1080992019110232241),(859,7932924206094562181166),(860,106391892029924765593878557),(861,1878069771875614780),(863,287236849347444314218307141646),(864,1085498367248392397),(865,7121276478999941726232),(866,1071986468854644940),(867,29319845722928921377816598),(868,1711498158918238300),(870,3514711),(872,1715922041670615066),(873,6420115518126182506542),(875,16980091054),(876,27808651554922487624187926),(877,9298240007917235052746),(882,76171182144864037201608906),(883,1153027620095860785),(885,91819019985034),(887,111227595380447474004394030),(888,309521584070549424159477661725),(890,6420165078615556407342),(891,623996742240588306150480822446),(893,9297942706013082640430),(894,13652184952592550117426),(895,20771479616325677961960456857401491490),(896,633897842784563548950944284816),(900,9445818439364909572256),(901,1153058408301527157),(904,3383667),(905,12765709898993713274909),(908,13761721485134651785282),(909,9445602263833748152473),(912,128454788309955939743957038),(913,37783211944479808718872593),(916,37783396492987540009615416),(917,851282596369686674),(919,113652604392412726822567977),(920,1094505567174320330),(921,102816753819802),(925,133606233923782),(929,133606502359242),(944,684627416971264024),(957,1139544311555875029),(969,1139544311555612853),(987,1040432681274646678),(989,58337644485418162743328814),(991,837749804301860922),(993,864771402066083904),(994,80273610948686),(995,963869287847886934),(996,68915893012521213693763723),(997,80273610948704),(999,139104396050640),(1000,37783211944482009621430304),(1001,999920078253678731),(1002,1135006073687965820),(1004,58655714762802032279323722818393604142),(1005,990912328639144075),(1068,1135026963334561885),(1075,130855441244333),(1085,534854176828931903333271257224),(1086,12322934001327489499206),(1087,125359158403281),(1088,3383655),(1089,783720353071489158),(1090,3449209),(1091,3088753),(1092,1697919188905623600),(1093,36574286196931571017515056),(1094,76171292834332378567917614),(1095,1026940026482163865),(1096,12215238721),(1097,1544788004676763680),(1098,1697910392007360544),(1099,36573843403003012200005657),(1100,36574286124865180886564896),(1101,139104396099806),(1102,13872496542763753201752),(1103,17181761758),(1104,1071983720075436198),(1105,29319845686895725909377038),(1106,1139516821147566234),(1107,34156139337732942207516704),(1108,824256599686439062),(1109,103366643826863),(1110,7626787721771730279324001858691160),(1111,1026940026280878283),(1112,3023183),(1113,1094475876802961555),(1114,1071959527396786318),(1115,1094477526137757846),(1116,828762948495417479),(1117,96218743521310),(1118,94012136865822),(1119,12987016787981636935697),(1120,12886392896),(1121,77681232407508537905455168),(1122,29319845722928921511723030),(1123,9482671416007141482631),(1124,1094477525801844870),(1125,986391685037965469),(1126,7139950454746297217838071340007470),(1127,8781713125366574694539),(1128,8966189606292032299226),(1129,1153060609203740843),(1130,8523395679932774801543),(1131,8781695141208057634991),(1132,8929066404872709161106),(1133,3121505),(1134,1715924790516776992),(1135,851266649557827614),(1136,3514721),(1137,3481935),(1138,9445818439364708212896),(1139,12482699294),(1140,633899051488977156363099267118),(1141,3383643),(1142,29319845736440269612777498),(1143,1134987379708313724),(1144,2028448957264014187371642338213922),(1145,8781690611216795689130),(1146,8966117539351138853062),(1147,140754468774108),(1148,3449175),(1149,3383639),(1150,3088727),(1151,1572923),(1152,819735405792378934),(1153,26599578125322072902254606),(1154,8781442908839042203787),(1155,9445602263833211412640),(1156,1139536064883155144),(1157,136345415245854),(1158,2892119),(1159,3416445),(1160,77380440028378443594170535),(1161,1139544311555645621),(1162,9298028306845622304814),(1163,14315123807345938333762),(1164,140754468774076),(1165,846779545692643467),(1166,12215238702),(1167,1490991),(1168,1491118),(1169,103366643654795),(1170,12214345758),(1171,9445872513350522044600),(1172,986391685037899915),(1173,9445602263284059619501),(1174,846779546229497995),(1175,103366643826827),(1176,1139516821214789792),(1177,1071959527463968934),(1178,105564793733175),(1179,1071986467243778223),(1180,8486502191785355919560),(1181,9445818439364976771247),(1182,1139547611231699122),(1183,76171477315282266889027794),(1184,133606502359210),(1185,139104194642113),(1186,3383631),(1187,2892111),(1188,1589814654229069838),(1189,3416411),(1190,73148203431966121018425546),(1191,31435871735624143372337174),(1192,1044962120432017583),(1193,8781690611216728539278),(1194,12483674158),(1195,1523886),(1196,8043744303020015976651),(1197,240188175867049786649616834577),(1198,1573038),(1199,13208413754460270542886),(1200,614090803520588094463159877662),(1201,783706608773414958),(1202,103367400792108542938767439),(1203,16309330130),(1204,5192910949640875522083311016345768),(1205,8781519474430888452238),(1206,846779546565255338),(1207,869297544702107818),(1208,140754200338616),(1209,842274297670213779),(1210,9445818464105934692528),(1211,1914091971019407408),(1212,940907879848905379600898433116),(1213,76171182144857988411244731),(1214,6494024117452704669832),(1215,1855549573910167608),(1216,3121529),(1217,2028448957264014187361744988487686),(1218,1135043453391888414),(1219,977380085656101010),(1220,130857051578507),(1221,130857051480203),(1222,13872496541113814548536),(1223,1139543212849643690),(1224,1071959527463968910),(1225,1153060609204297948),(1226,869292046606532638),(1227,8154447284909110681770),(1228,1071960626908471438),(1229,1103514963975757970),(1230,9445602263833748308137),(1231,9445872511151029002428),(1232,106115422855322),(1233,9445872510600199282875),(1234,633897239760607875672899977280),(1235,480507615336874248432219955360271906045998),(1236,9150449786876590481433),(1237,77379960309436541844815936),(1238,1666447872617250931),(1239,999917328870465671),(1240,1026942225639637192),(1241,1094477526137757862),(1242,9150449853405299318936),(1243,130855441088621),(1244,1697914241036337190),(1245,1026942225236975816),(1246,12987070831176628568093),(1247,13872496542762007986201),(1248,633900564749477809754446954696),(1249,9445854480806110961833),(1250,69519986937908557633470598),(1251,8486326530506415587462),(1252,1153027619627073696),(1253,1153058409375268981),(1254,1508768004824498224),(1255,633900260636220797006654996632),(1256,134156727500899),(1257,1094477526070509718),(1258,1094477526070542490),(1259,869297544030929050),(1260,1121502422705299632),(1261,119311374540934),(1262,1589832797848731696),(1263,37782916796570231319560221),(1264,8966117539351138853014),(1265,37782916796570231252451357),(1266,8966135555399117086874),(1267,1153058410180837545),(1268,71939646596776408078729384),(1269,1585386372356243488),(1270,999919527894032538),(1271,1094498968359362743),(1272,133056142303399),(1273,828762948898046099),(1274,1026941125792456904),(1275,1121521666105204940),(1276,8781695141208057913558),(1277,1121521666105114777),(1278,1139541013155184840),(1279,109412682498185),(1280,29319698144468883111936022),(1281,9445602263833815261337),(1282,1121523865061171353),(1283,29319698112943136233275424),(1284,134702725243050),(1285,299615645461932312132019552281),(1286,515043509127709532471063355532),(1287,12765709902292852490266),(1288,29319845736440270149648410),(1289,1099011914909311159),(1290,783688464079659054),(1291,262728729189904955156277294581239608180782),(1292,106391892101985108679311392),(1293,1139547610493149365),(1294,103916399607965),(1295,1153060607593242797),(1296,1139547609687875765),(1297,140753462059223),(1298,9187550532427431993513),(1299,8929070911221921120426),(1300,1094477526070411403),(1301,1562802403186180128),(1302,13577312604388730871887),(1304,16242303203),(1305,9445854496201421283509),(1306,842273747780214938),(1307,896317493198766215),(1308,8486331036855090659496),(1309,1589839395187032124),(1310,1135041812513849533),(1311,69521204589670402100478086),(1312,9445854489604351516841),(1313,9445602263284059447449),(1314,119861063278730),(1315,9445854489054595702953),(1316,136905171386561),(1317,1139547611097399465),(1319,133602676686894),(1320,1715986363503575072),(1321,571993284812561019837336608814),(1322,9445854495651665469621),(1323,1094477525802115206),(1324,1117010367009726510),(1325,103366643826861),(1326,1094478076094898349),(1329,5192913424614038344683806453579950),(1330,999917878962176135),(1331,1094498968963268755),(1332,1661881594988331040),(1333,1932097572362125344),(1334,34156139369260889183813712),(1335,1094478076094898330),(1336,14020088512500852293692),(1337,9445854468161995727008),(1338,8966117537701804040339),(1339,133604757094517),(1340,8892199937224012578862),(1341,1094477525197996179),(1342,623996742166720263963106795670),(1343,34156139369260888915312672),(1344,1089990971155439762),(1346,3039575),(1347,34155991763778151360233489),(1348,12618090910408166268950),(1349,9445872513348709843125),(1350,9445872510050443428021),(1355,7121226927307466588188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3861c781af0731 0x5f417482c70b55 0x14f42b3859f0d1e 0x187c311856304c2) (w 0x1b7c48786dd0e22 0x26b416b417d8b86 0x98632080ff0956 0x12cc25a87e312ae)) (q (w 0x17c444e81a102fa 0x1ed43f385c30bea 0x221436e8711020e 0x22b44b1417d8dc2) (w 0x1f5c07b83f7058f 0xc6c49782d70346 0x1e544ab8a4f083a 0x227428143138c7e))) (q (q (w 0xe6e3f8845b0fda 0x11de2e785cd0dfd 0x22140be83130fdd 0x116c3f287f30dc2) (w 0x944b143138fe2 0xa2c4b9892f0512 0x1a943eb87630486 0x8d4117831b026e)) (q (w 0xf8c3a2879512ae 0x140e19c84dd09b6 0xd74058847d0825 0x107c1dc8243049e) (w 0x12ac08e82d70236 0xc6c46687d7095a 0x116c3f4879512ae 0x233452782d6823b)))) (q (q (q (w 0x1f8c08ec957023a 0xc4c28184b3096a 0x116c3f2831f0fe6 0xc4e19c864f0c82) (w 0xb84293852502b9 0x17c444e82e705ca 0x170c311861f0bea 0x1b7c48786dd0e22)) (q (w 0xfda0aec6e1110a 0x16ec0d187d709d6 0x255c527841d0636 0x1fbc1cd85c10f2a) (w 0x1f9c370888502ba 0x116c3f687b50fba 0x1fcc25f80e10fe2 0xc4c3be84bf0d72))) (q (q (w 0x1f943f987ed0672 0x386037864f08b6 0x1bfc2cf825f0df9 0x12ec25e8525122e) (w 0x17d42f8889d0c42 0x1b7438885c30c46 0x1b8444286df121e 0xa7c06a848884bf)) (q (w 0x5434585f7083e 0x11dc2a583790a4a 0x188c31285cf0ac6 0x1b8444286df121e) (w 0x116c3f8825f0fde 0x1f9c3ee87b50fca 0x540cd86a4802b 0x255c18d82eb05da))))) (q (q (q (q (w 0x12fc16e831f0f2a 0x1f943f6837f0efa 0x116c35140158c9e 0x1fb407080150a3e) (w 0x5603787e50fe6 0x3862e1827d0c3d 0x9407b86b7019d 0x107449782d70516)) (q (w 0x255c18d87d7149e 0xa7e19781510f2a 0xa2c06e86b70a41 0xc6c49782d70fae) (w 0x1e544ab8a4f083a 0x149c14e85f68627 0xec41cb888c853b 0xc4c3f7405980b2))) (q (q (w 0x1f943f987ed01c2 0xcbc32787f108b6 0x1b7c487806f002a 0x1fbc2e182608627) (w 0x1f8c3be829f12ae 0xc4c25984b5097e 0x1f943f986dd0e22 0x54197864f0fe2)) (q (w 0x2a5c3a2429f80de 0xa7c26e84d3097e 0x1fcc3f680150252 0xb1a00ac45b0fca) (w 0xb5c2de87d7014e 0x255c527831b125e 0x86a14fc63f0f2a 0xa7c3f7405980b2)))) (q (q (q (w 0x14742e085c30fd6 0x1b8444285f70bea 0x1fc422d87f30fda 0x4dc36187d68437) (w 0x86c35142c78636 0xa44327845b0fda 0xa7c3f5421b8652 0x17dc2fa851d0b82)) (q (w 0x1b840be88850fde 0x4720bec4bf0efa 0x1f8c3be817d08b6 0x86c25984b5097e) (w 0x5414883350652 0x1bc320864f0fe2 0xc7c3f987ed08b6 0x10743f740158fca))) (q (q (w 0x68c30b87f10b86 0x255c17586a5035e 0x170419e834103c6 0xf84292859080df) (w 0x243c0378622823b 0x1a8c19e82dd0dbe 0x170430887f080df 0x243c2c886230bde)) (q (w 0x137c37186df0cc6 0x8d4098874507c6 0xbac17786a50efa 0x78c106879512ae) (w 0x147c03782dd0682 0x1bba037c7ed067a 0x1b8c33186150a36 0x5f6106812909ba)))))) (q (q (q (q (q (w 0xa2c01281cd0de9 0x293c20e82d505ae 0x5f43f880e10fde 0x1e544ab831b0fae) (w 0x4a426e86df121e 0x5403787ed0676 0x1faa0bec7f30fca 0x107429281890d12)) (q (w 0x17243eb819b08ee 0x1f9c3ca89570636 0x1fbc2e087b50fba 0x170430887f101c2) (w 0xb7419586ab0c4a 0x1b7c440890f02fa 0x4a43f684dd0dba 0x1fcc3f2801500de))) (q (q (w 0x286439086e281c3 0x83409486150a36 0x1bfc172862282fb 0x16442c785270bde) (w 0x1b8c36f8663121e 0x1df43a283e309be 0x11cc3b18a0302aa 0x5f43f8846b08de)) (q (w 0x1f743f3833b041a 0x188a0bec1290f6a 0x238450c421b8e16 0xb74094821b0e6e) (w 0x11dc312429f82fa 0x66c36f890f0c46 0x255c1f185c909be 0x11cc3b181550e8a)))) (q (q (q (w 0xcac14f87f108de 0x1f9c070817d05ba 0x4a43f687b50fba 0x1fcc3f2801500de) (w 0x11cc13e83dc81c3 0x8f40d786150fe2 0xb6452781db0fde 0x255c19d80ff05ae)) (q (w 0x54c0a8837f0ec6 0x12d425f87e30efa 0x1fcc3f6806f01c2 0x14da00ac0150fca) (w 0x4742fa874508ee 0x198c442822f053a 0x1b8c37086a50ec6 0x1f5c26e82a10552))) (q (q (w 0x1f743f3831b058e 0x6ac10682910f6a 0xcfc04087f10f2a 0x19ac176867c80df) (w 0x1374163879481c3 0xb7407087f1134e 0x10fa037c29100de 0x83405e87f10fb2)) (q (w 0x12fc28f877d067e 0x1be14887ed00de 0x1d8c05ec2a91239 0x1bc04087f108e6) (w 0x1a9c343805880df 0x173432f854b0fd6 0x161c28e85250b12 0x17dc2fa87ef033e))))) (q (q (q (q (w 0x22140e9815d05ca 0x1b8c37087d90efa 0x1f9c26e89a7142e 0x1fcc3f687b50fba) (w 0x1fc40948291063e 0x1f9400a806f0102 0x19743f840598fe6 0x1df450b80818f2a)) (q (w 0x1bc3f68059097e 0x1663f987e5002a 0x1d8c02c84730101 0x563f28015017a) (w 0x58202cc4eb05bd 0x81a037c0250146 0xb62040c5590b2e 0x18fc4db40e1838e))) (q (q (w 0x67e14d880c82fb 0xf2213ec1c905b5 0x149c37f429f928a 0x72c10342c78a4a) (w 0x1682189c07305bf 0x2c480439b8c92 0xb621d8c805001a 0x12dc50843dd81fe)) (q (w 0x10fe00383b087c3 0x11f6214841f0b71 0xb6225dc0750411 0x13b42ae45038392) (w 0x1486275847c8a3f 0x1042293c5c30be1 0x9a431c453d883e 0x159e32489928a97)))) (q (q (q (w 0x25fa2c3c41f0d39 0x92c16a458991f6 0x15541db83a68b3f 0xe5c49b45c98aba) (w 0x19764a383c68c2f 0x10fa27bc71909ed 0xae41a0443f900a 0x8bc346466b846a)) (q (w 0x1a1e17e833c8cfb 0x2440da83931419 0x1cc427586e4836b 0x1a2e1c7835c8d13) (w 0x13ac2bf852113f2 0x24044648a668d1b 0x92c2ec85ba8d1f 0x1a8e0c282048d3b))) (q (q (w 0x1aae17682eb087d 0x1ae616c80a505a9 0xb5416e872f04bd 0x202c2e185ab047e) (w 0x1ee43fc84e509d6 0x221436e87111006 0x97e470870d0dc2 0xe5c3fd86930f2d)) (q (w 0x3fc3bf4693928a 0x137c25a84bf0ffe 0x812349c6930dba 0x84c3eb82070042) (w 0xf6c3a346c3841a 0xae421f46e59012 0xefc2ac46ef8566 0x1bf60a287788deb))))))) (q (q (q (q (q (q (w 0x592385c55f0b1d 0x25a238cc0a1003e 0xfaa390c1710442 0x109c25543eb8766) (w 0x9a4184472f86ba 0xa1416d47d983c6 0x22b65408456911b 0xdda466c0a102c9)) (q (w 0x247622c84530706 0x16fa4a3c40b0b7d 0x25fe20585b904da 0x102c4bf82570b7d) (w 0x264e0e388d892ff 0xa32397c9ed0e5d 0x58410549a7831e 0x6a40ca49ad82c6))) (q (q (w 0x168a0cac5110a32 0x25dc38a4a0d8ca2 0x285e1df83ce92ef 0xd0e2ae83430aa5) (w 0x163250cc36d06b9 0x184428d85c10cae 0x25c443746578c2a 0x29361368636945f)) (q (w 0x28f252fc5790685 0xc843094a618c62 0x12b41df855a94cf 0x7a41e74a818742) (w 0x8401185189507 0x114c1b6872e951f 0x2604310472f88b2 0x2a4605185bc9303)))) (q (q (q (w 0x284a549c1ed0015 0x1a2c3074a958baa 0x1a2e12b83d302f6 0x9a42ad82cd04ad) (w 0x15bc31a8637076a 0x126c166855a9533 0x265a24dc6350c6e 0x190c25646338c66)) (q (w 0x128432249978aba 0xb3c4cb4a9b8a82 0x18e2319c6330c72 0x150c1668645092a) (w 0xf4c24d8a9b0c66 0x27dc1c7834d0c1e 0x16e40548a9906ba 0x11f432385d50b76))) (q (q (w 0x95c24d803a8a87 0x11f42a1817b09fa 0x16ec2dc80a91532 0x18da01dc6470baa) (w 0x13ec336857105f2 0x279c30683d304ce 0x2a401d86470c22 0xee2ea85bb0b72)) (q (w 0xede2aa83b70ab9 0x1c603580710e81 0x1c43cf80670e99 0x1c61b383c880cf) (w 0x164224dc3d70e99 0x24d43fb454387b6 0xcec4ae46339122 0x6bc30581c9059a))))) (q (q (q (q (w 0xe3c190817304ae 0x22462dd85b90152 0x138249ac3d714fd 0x1b24cbc3d70cba) (w 0xb6450e8309123e 0x5cc12b81710076 0x16042dd80a90642 0x11f41c7835d076e)) (q (w 0x1d2a036c4fb0b72 0x2876419879b0276 0x1b4167833b0c65 0x16ec054817304ae) (w 0x16043058321035e 0xe3c1ae8891076e 0x1b627d85b908fa 0x19b42b981c30ab5))) (q (q (w 0xd641d08487057e 0x20da15fc26706a2 0xd7415e8805061a 0x2a41e982bf090e) (w 0x194068802a861b 0x10d436588e30796 0x1f82068c45b06ce 0x34606887fd0632)) (q (w 0xf2e3f58319100d 0x3443ef83190ff5 0x5942c081970796 0xe5c25083a50c8a) (w 0x1f7a068c0a907e2 0x1fec32285810632 0x18cc18c8014832f 0x117425e86ae8633)))) (q (q (q (w 0x200440783d70026 0x1ee43fc88031012 0x23ec47186dd0632 0x116c1b384350d96) (w 0x4c18c87fc8027 0x190c2c083cb032e 0x120c1c880d112f6 0xafc18683790706)) (q (w 0xec2d3848b0816 0x183c1e9847d07e2 0x16ec2dc80a900da 0x1dbc09b87a28027) (w 0x1ddc09b87b281a3 0x136c27080d1096a 0xaec33640d187ae 0x3b431982671342))) (q (q (w 0x34436e88eb091e 0x2024400880f096a 0xf4c40287fb0ffe 0x10f432285810632) (w 0x183c009834d08fe 0x2a41f8803b00da 0x11f422d85bb0b72 0xc4ed81948027)) (q (w 0x198c2c6406d839e 0xc6c3d241978dc6 0xc3625f84dc857f 0x24d44278785032e) (w 0xc6618d87ac832f 0x65e28d82bf032e 0x1fec40489351001 0x740718129032e)))))) (q (q (q (q (q (w 0x82428c820d004e 0x72c0b28a8f0322 0x92c135811f00da 0x14c4243866d04d2) (w 0x15cc1a8851b0c16 0x27e427e855f0786 0x12543a186890aba 0x10f41a684a10946)) (q (w 0x2a401d889f0afe 0x11f422d85bb0b72 0x6ac30740138026 0x19b41ae853512ea) (w 0x157434e81c309fa 0x1b04250868b0aa6 0x130c2bc843d069a 0x16e4054847d0026))) (q (q (w 0x15b42aa40138b76 0x35c16c406d8af2 0x15540f4855d032f 0x70c1db835d0812) (w 0xf4c4f382670cda 0x13ec2dd80a90c22 0xafe2dc80130c1a 0xe9c00183750329)) (q (w 0x16e454d834c86f3 0xe4420581968723 0x15540f482bf06a6 0xf4c0e183b70aba) (w 0x279c30882670cda 0x2a4009860d09f6 0x293a009c5bb0b72 0x4c2dd8581123e)))) (q (q (q (w 0xafe1eb83c6832f 0xedc2ae84a701ad 0x2a0c16c40d785a2 0x35c1c8c3b70aaa) (w 0x16e40cb863f01af 0x21f20cbc03b0b76 0x15541cb855f139a 0x141a1e5c3d70aba)) (q (w 0x251444083c903ee 0x72c10541f786ce 0x28ac24843d38b02 0xc741a3445d896e) (w 0x11f632586b2868f 0x21b400580070bd5 0x129e259847c892b 0x130e111821d000d))) (q (q (w 0x17ae111821d0cd9 0x1efa319c31b1001 0x1a2e40f800b000e 0xf1a357c8e70f2d) (w 0x81232cc4910cb2 0x2c003816302c2 0x1e163d4800a8d67 0x17a243ec7a9000d)) (q (w 0xc6c3c2c87d0f0a 0x1ea4006487d887e 0x21f621f831b10fa 0x1e2448c4631421) (w 0x81c10280210092 0x239e0dd82d90b02 0x81c10280490dd5 0xcfc0aa88e692f7))))) (q (q (q (q (w 0xacc154887d05da 0x247c05e48e78572 0x1fd205ec8e70552 0x1a2a473c31b062e) (w 0x239c357468b801a 0x2f615480bd123f 0x130c005800d0bd1 0x87421f831b0f52)) (q (w 0x2f415c82b30552 0x25ea05ec2a91242 0x3435949db8d72 0x276e4ed82d88d67) (w 0x1ea435989f98376 0xc6c4fc86ee9457 0xca4490891f1456 0xae405e863f0666))) (q (q (w 0x249205ec2a90566 0x230646086ef8622 0x116c23184530f41 0x29dc3d749258c82) (w 0x1bc625c86f10cc2 0x1e8c37889250f49 0xb6c4bd8101014e 0x1de4102828304fe)) (q (w 0xbe417b81dd0f66 0xa4451586b305ba 0x1e6415682a312ba 0x230415887b111fe) (w 0x18fc05e879b0f52 0x340f1839c8de3 0x185c1e349f9800a 0xc8c34a89450c2f)))) (q (q (q (w 0x293e1ed82e30286 0x16b438a88e30c2d 0x1de407f87a307fa 0x185e1ed85c3149e) (w 0x24940a6853f132d 0x1e7c032863f0f4a 0x127421084148a7f 0x127431e8652893b)) (q (w 0x944105853f0692 0x63406287410f5a 0xe7410f822105aa 0xac43d881db03ca) (w 0x18fc37889f90f36 0xab447f87990f52 0x2f44ae88c10546 0x1e140ed81e305b2))) (q (q (w 0x257431f86f113f2 0x1e6446082ad0546 0x14fe3d480bd11fe 0x27e416c81bb0f09) (w 0xf6c44546f18f52 0x2a3c3d5879f0a3a 0x1bc637887989117 0x1e163d4800d0f09)) (q (w 0x1c5c0a684b50cc9 0x135c2d587a50f46 0x185c44587a109ca 0x1e7c1ed80650b86) (w 0x18dc21681d88c2f 0x1ecc445c63b0ccb 0x82c3d786450c2e 0xb540c6823f04a2)))))))) (q (q (q (q (q (q (q (w 0x1eb43d88291073a 0x87c11086f10e82 0x8340ed81e303ca 0x174a30bc7850f32) (w 0xdec4c285cd07be 0x141c28285f30b22 0x1a6444088850cc6 0x50c19186950d2e)) (q (w 0x28ac16e82f70ef2 0x5fc3d3879d0c32 0x8140c787ab0a3a 0x8643d887850376) (w 0xf7e17c839c8287 0x43c276835714f9 0xb6c08080a70aaa 0x1cc2f48a2b03d2))) (q (q (w 0x63410381430e82 0x1e140dd8205031e 0x7a4515410f8f66 0xf7c08787ad12d2) (w 0x63c141827f031a 0x1ea41488617040a 0x43e3cc87850376 0x43a0a1c9810be5)) (q (w 0x23fc3cd853f0b02 0xab415882a312ba 0x1f0a087c0bd1182 0x71c003853f801a) (w 0x15522e9c8370376 0x25ec276861783ca 0x19b416c85010b02 0xb5412888370d72)))) (q (q (q (w 0x146c4bb46958ba6 0x139428b83db0b56 0x2a3c011874b105a 0xf7c34bc20d043e) (w 0x20e42c1897b0416 0x9fc11f82d90d2a 0x20f441b86b90cda 0xab42e982d504a2)) (q (w 0x23fc408895d0546 0x2f408783111182 0xe5c461899687bf 0x127449b8833143a) (w 0x19431b863d105a 0x25ec10581e5043e 0xb6435c895d0b06 0x204416a827f04a2))) (q (q (w 0x138a34cc8c111fe 0x12744198a1d1186 0x18dc31e874b0966 0x12764ae81e5043e) (w 0x1274271c5810409 0xf7c2e086991072 0xb64128827f0cda 0x20dc14882d50d72)) (q (w 0xab42e982b1107e 0x20444ae88c10546 0x2f447f810f0622 0x1c005853e87bf) (w 0x8844bd449d906e 0xb6441d853f8afa 0x174c17c83df0d72 0x12744ae88ff1022))))) (q (q (q (q (w 0xa8c156810f0622 0xe721efc0bd1182 0x160c4bd820b0d2e 0x14fc41d86951072) (w 0x94413f883d0b86 0x20fc16a82d9047e 0x23fc40885d30562 0xa8c156849d12ba)) (q (w 0x2f41ef88411182 0x174c35c810f0622 0xab44ae88ff1022 0xc4405e88c10546) (w 0x1a0412c453f821e 0x1a0c311463d8b76 0x16f4341c4b90b82 0x13b408080a71062))) (q (q (w 0x24dc2aa897b072e 0x9fc16d80ed0b02 0x138c1888841031e 0x78c17b81e90f06) (w 0x12741ef853f05ba 0x43c18888110ba6 0x257446082a3055a 0x81205ec0bd11fe)) (q (w 0x22542fa410f8afa 0x13941cb86be87bf 0x20ba29fc5550ab2 0xb5234ac83906ce) (w 0x694102469784de 0x199450f46998356 0x2242332c2f90ae2 0xbe451346bf87fa)))) (q (q (q (w 0x7664cf81d88de3 0x1c82448c1bf0415 0x19242ba87218afa 0x6ec4cc82d8912b) (w 0x1a5e13386969187 0x238e0d581a50405 0x21220ecc1d90475 0x1e3a424c3d907c6)) (q (w 0x16423c7c4b5096e 0x126c270492594d2 0x84c29b449b89a6 0x1df40a0876292ef) (w 0x217c239876e9303 0x217e1ec85088edf 0x265e0a483e31415 0x16724cfc5831239))) (q (q (w 0xf5c22e49f98ad2 0x29a62c085c8949f 0x218253ec57f0a2d 0x1e263c78789097e) (w 0x1d5e3ad85c30ead 0x240a3c7c5d50c6d 0x1ae1b383db00d6 0x38a449c8931511)) (q (w 0xcf2481c0e9130e 0x72434b498785d6 0xcf43dd834094ff 0x38c13582d48f77) (w 0x240a541c01b03f2 0xbc0c18209003e 0xce417586ab005f 0x7bc3dd863f000a)))))) (q (q (q (q (q (w 0x97a481c2c51242 0x7242aa880708d6 0x163c28e82c70abe 0x137c37186630b22) (w 0x1d1c12fc25d07c6 0x240c10682290986 0x203c4008131097e 0x193c3258809101a)) (q (w 0x2f43dd863f0ca2 0x200c3bf87650f2e 0xb1440287f90f72 0x240e460892103de) (w 0x64446380230415 0x146c28e88bd0f56 0x137c37186630b22 0x1e9425f814507c6))) (q (q (w 0x193c32587b10f66 0x1d04175833d0c7e 0x8ac11484c30f5a 0x1ea40f782c5041a) (w 0xbac01787848987 0xd0419c863f05da 0x1de43af80bd0986 0x1446089030636)) (q (w 0x22f4102402f9242 0x130e31f81ef058a 0x231e04f80a104f9 0x1b7444084851315) (w 0xf5c3a0814509be 0x71c103879f00e6 0x12fc31f88c702d6 0x147432587b30f4a)))) (q (q (q (w 0x1ec432887ad0f56 0x9f2242c8c10c9e 0x10ac059809b0132 0x69c24280e901c6) (w 0x1e14261817f030a 0xd0419c82ed05d6 0x2f43bc88c11242 0x13ac0ae87ae8167)) (q (w 0x1eac23588bd0aaa 0x163c28e82c70abe 0x137c37186630b22 0x1e9425f814507c6) (w 0x193c32587b10f66 0x974175833d0c7e 0x8743d687410f0a 0x83411582230452))) (q (q (w 0x1de43af80bd0166 0xb143c8879d0f4e 0x2304017892103de 0x1d1c12f83b08167) (w 0x8341118229043a 0x97e40187b90ff2 0x29ec04f809901c5 0x155402684ed02d6)) (q (w 0x26631f855f02fa 0x1cd43318a2d0ff5 0x201c28e80990c4a 0x81c10286a3034e) (w 0x1944404863f0392 0x192c407864f101a 0x24840f787bb1002 0xce435582dd058a))))) (q (q (q (q (w 0x200409884bf04be 0x192c404880d101e 0x1eec31f86510c9e 0xc6c3bf8765017a) (w 0x7bc16288c10166 0x1d7a017c02f1242 0x17a204cc7650636 0x21f2059c9010636)) (q (w 0x7c00c80e304d6 0x1ae416a80fb0166 0x7ec10e822305b2 0x248446082ef0672) (w 0x6604c80bd005e 0x82a071c0251505 0xb143c280e3117a 0x38c45a417d83de))) (q (q (w 0x2cc0be831b087e 0x280c31f801901f6 0xbbc19c8223043a 0x248404c80bd005e) (w 0xf0403140199182 0x644c981170236 0x2bc11482490496 0xce410e822310fa)) (q (w 0x230449080bd05de 0x6204cc02f0132 0xbbc04c82d701ee 0x29a200cc02f1182) (w 0x160445a402f8392 0x38e0e4855c8133 0x24da0bec5c10d59 0x1e2442c42498abe)))) (q (q (q (w 0xec631987a484bf 0x1ae218cc3191011 0x10ae49083c18392 0x11cc0a0898507bd) (w 0x10fe3d887790f5e 0xfc420787130ffd 0x72434c44858636 0x232424285bc8987)) (q (w 0x29c4311880b0b82 0x1b7436f88eb121e 0x24002847309ba 0x12fc00c812b05ba) (w 0xc6c3bf82f1101e 0x1216460842b05de 0x18ce32782bb0681 0xc6c40684851001))) (q (q (w 0xbb4175887d0c66 0x130a242c8c10856 0xbac43e86ad8b02 0x248421588c105da) (w 0x189416385f68e6b 0x17342e7890f110a 0x13741ef86df0dc2 0xec425f84730282)) (q (w 0x1cd41a086510632 0x1ec43d98779052e 0x1e5c3c8879d0f4e 0xbac43e8633090a) (w 0xb7417682ef05e2 0x10ae46080190856 0x88c43e82eb0781 0x2484460842b043a))))))) (q (q (q (q (q (q (w 0x24dc34982d88783 0xf8c29b855f0392 0xec43a3813708e6 0x8a418c880d101e) (w 0x1944327864b041a 0xb143dd83390c7e 0x230400c892103de 0x29fc490442b8636)) (q (w 0x10ae46082eb0856 0x18fc32784c30581 0x1672242c8c101aa 0x157c16388090afa) (w 0x243c44286250bee 0x17342e786df0dc2 0x11cc25f83df09ba 0x1cd640187b90ff2))) (q (q (w 0x20023dcc1c9021d 0x6cc095880d0e6a 0xbbc355877f0c66 0xa44242833f05ba) (w 0xc6c46080191242 0x13437544858856 0x72449b8207040a 0x1b7c48786250abe)) (q (w 0x4dc23984bf09ba 0xbbc40683b10efe 0xce431f864f05ba 0x7bc16284850f76) (w 0xf0446080191242 0xbc419f44858636 0x2304242880f0c96 0x88c43e44858636)))) (q (q (q (w 0x24842158485043a 0x29fc19e442b9182 0x14da242c2eb0c96 0xb52375c4730292) (w 0xb1419e8267117a 0x21f4175842b03de 0x2304490821d0446 0x17d414e84768e6b)) (q (w 0x1b843318885023a 0x11cc37588bf0dc6 0x193c3d883b1052e 0x21f424287b30e6a) (w 0x8ac11187410632 0x24841068229043a 0x1e443cb88c10032 0x1cd621587a70f3a))) (q (q (w 0x1eee1758a7f0671 0x58c3c281830975 0x58225dc1bb038e 0x81c102807500e6) (w 0x130c51544bb8976 0x12f431282dd0672 0x1bac10a81690bca 0x17342e78525058e)) (q (w 0x22142fa829d0bee 0x22fc36f86e1121e 0x11cc3dd84bb0e82 0x1ec43d983b1052e) (w 0x1944327864b0632 0x230400c89210c7e 0x1e743c887970782 0x6639a842b0f4e))))) (q (q (q (q (w 0xbb417586ad0f09 0x1cd400c833f0682 0x6649088c10856 0x17c021830905b1) (w 0x1cc10181a70116 0x10e112817102e6 0x8940c180750405 0x18fc1a0804280bf)) (q (w 0x8940b984bb0bd2 0x9242c7404380be 0x5a60a687a480bf 0x85600f80250411) (w 0xef41f942498c86 0x18542ce860f036e 0x190415785330302 0x7843c242978c86))) (q (q (w 0x166414b810f053b 0xa2412488cc852f 0x8843c24249851a 0x5dc51543c1844e) (w 0x7a40f2858102e2 0x16f434187a287e7 0x29c3bc87b30202 0xbdc17c80ed12f6)) (q (w 0xb5416d82dd03c6 0x12d43d244c384a2 0x173e3d986250b33 0x183c308838f0cb5) (w 0xd4c32d86148d07 0x196e34182330852 0x1d0c356c5050f55 0x23ac440848d072e)))) (q (q (q (w 0x1e8c25a86230e5a 0xfc42d3840b02be 0x1e8c26b87d28e6b 0x1cb431184b3096a) (w 0x1ebc0dc85ad0e22 0x1cd605483f10e6a 0x3a421281510135 0x1cd42f4801b01ce)) (q (w 0xa2c14680a902fe 0x116c3d08475018e 0x1b3c2f286ed0ebe 0xd3e3d3879d069e) (w 0xfb61f6835107dd 0xfbe3d084631131 0x9d4504804f05ad 0x794102447584da))) (q (q (w 0x137a367c64303c2 0x14742c646ed87ae 0x1eee2d984ec8e6b 0xcea1eec2fb07b9) (w 0xeec267485985e2 0xe2e2bc838a916b 0x18da45ec39710cd 0x15a4481c5e305ea)) (q (w 0x21fc3e749938c92 0x1f3e29987a91496 0x1d7a43fc2bb10b1 0xa5c2d144e989d2) (w 0x89c0c086450b3a 0x1924377895d0afa 0x216214bc31f0a66 0x180c14b879b046e)))))) (q (q (q (q (q (w 0x292c3e786490ace 0x23fa14bc9930f0a 0x1e142f18611056a 0xa5c3cc86491496) (w 0x23fc17f893a8acf 0x18da301c64912ae 0x180c3c246ef8c92 0xa5c3cc85330c16)) (q (w 0xa8430142978ace 0x24822b3c7990d5e 0x180e12182671276 0x14f2305c0ff0955) (w 0x5a43a0453d93ee 0xe3c1c1873a82d3 0x95c0048a5e8f9f 0x14b42898189030a))) (q (q (w 0x1a240f08a570f0a 0x13ac2bf87430aba 0x7a408f87789327 0x157c1e780f303d6) (w 0x135c39741eb8f66 0x292e12986ae8e5f 0xe6c52fc1e30f09 0xa32084c52d0212)) (q (w 0x4241cc839b8366 0x24fc1a685dd04ae 0xe9c1ab83b30a72 0xa42a487a911a2) (w 0xdc41b982b7004e 0x13ac0298a4b0bd2 0x6fc4ab41098afe 0x95c1cd878514d3)))) (q (q (q (w 0xd7420485b90bbe 0x9c15b81090742 0x17a41b983710052 0x13ac2bf87a91496) (w 0xf5c274410980a6 0xcec3d280e70f36 0x27942dc8641085e 0xe841ae868d0812)) (q (w 0x1e7c1af84eb0f52 0x118c50344e98f42 0x1e6c3d2814d07c6 0x24fc046847d0e82) (w 0xd5c1d983b90a72 0x1eb427488d1074e 0xadc29681b3035e 0x7401387850f42))) (q (q (w 0x1e5c1b98371151e 0xb3446482d10386 0x1ea4084824b04a2 0x1e7c1af84eb0afe) (w 0x14c2a483970f62 0xdd400284108213 0xdcc20685e8829b 0xd741d0814c8767)) (q (w 0x1b1420785e88773 0xecc1dc835106e2 0x14c08485bf0d02 0x13ac2bf87a90a92) (w 0x103c1d285e88213 0xf2a274c9590823 0x8463d2879b0422 0x68c0c287950676))))) (q (q (q (q (w 0x18bc3d68785034a 0x9b42b485710c52 0x13a42dc85bf127e 0xd4c1b683711142) (w 0x15543cf835f0f52 0x13ac2bf8109076e 0x28439783748a73 0xe62346c005014a)) (q (w 0x110c15b817100da 0x176c34685e906e6 0xe9420485b90bbe 0x14e41ae86810aaa) (w 0x1ea42bf8109076e 0x9444f4468d89d6 0xe640f5879907e6 0x19fc2aa878500da))) (q (q (w 0x15fc1db835d0d02 0x2482397c4eb0f52 0x14b42898189030a 0x10bc3978171079e) (w 0x101c3bd85b90bbe 0xe9c001805106ea 0x14e41ae868d0f46 0xe5c0848555076e)) (q (w 0x426275857f0f52 0x1dec2dc85df1325 0x13ac1ab8681080e 0x91c31e828a8a5b) (w 0x14e60b9839913d2 0x95c0c4839b0a25 0x14e412d87850b76 0x15ac2b7893f089a)))) (q (q (q (w 0x7341ba852d06ba 0x1ea400180090396 0x4242ae874303c2 0x24fa1cdc4eb0afe) (w 0xdcc1d9852d13fa 0x4243a184eb0f52 0x5342b7893e86e7 0x73a0a6c4eb06ba)) (q (w 0x110c2ca824b0412 0x15743a181e10d12 0x1a041ab857f151e 0xf4427b444d89d6) (w 0x198c38e858b07aa 0x11a421a86cb11f6 0xfc421280e70ebe 0x1eb41cc85b90366))) (q (q (w 0x113430c85690bb6 0x9c0a684170a42 0xdd428d850d003a 0xe6c1b987a1056e) (w 0x169c3d3879d0f52 0x1e7c1af84eb0afe 0x4243a1855f0f62 0x177c2ed8442829b)) (q (w 0xe6e1ab84090b72 0x1ac422f84670315 0x251447d83c5086a 0x1d041ed858b0e06) (w 0x24fc0d783f1011a 0xef42b787ad0732 0xd741d486c10786 0x146c547801d0736))))))))) (q (q (q (q (q (q (q (q (w 0x1ea43d082b706ea 0x1e7c1af87a70f3a 0x1d0c0f0855f0f62 0x13ac2bf81090aba) (w 0xdca00ec14d0916 0x53400e83e5009e 0x13ac2bf81090aba 0x72c0e68956803b)) (q (w 0x15fc084855d029b 0x18b4257418b89d6 0x16e42df893f014a 0x11a405c4373881e) (w 0x1bc04e80e70ebe 0xd0c12a85bf07e2 0x6940c481850f2e 0x1d0c0f085dd0f0a))) (q (q (w 0x1704275857f0aba 0x2e414587968737 0x274073875f08d2 0x9641f880a900de) (w 0xd342e0839b127e 0x1e840c585e906e6 0xdb41b883871142 0x1d0c00e83530706)) (q (w 0x15fc3d487b10212 0x48c3c2401d89d6 0x157434481e10c9a 0xe0c1b884e90e86) (w 0x175c275857f06a2 0xa7204ec01d0bb2 0xadc1db87430a62 0xecc04e835d0772)))) (q (q (q (w 0x175c275857f0f52 0x73a04ec01d0bb2 0x144c014818514ae 0x13ac2bf87850a62) (w 0x70c53440b9803a 0xd741db80b90213 0x17642eb857f0f52 0x2e627585bf003a)) (q (w 0xdc42f488c91495 0x13ac04e85bf0172 0x1a7412386ae813b 0xa3205cc4eb0b76) (w 0x1284522418b8c0e 0x224444f83430772 0x2a412b818b0afe 0x13ac15b85b90b76))) (q (q (w 0x70c0cb42598afe 0x2e43c2825904a2 0x9c15b85310a52 0x17a41b88a8f0052) (w 0x16e42dd83b30152 0x13ac2bf87a9013a 0x234c4a0409d803a 0x91c51287850ae2)) (q (w 0x175401d86470b76 0xdd201dc4eb0afe 0x227c30684490a5e 0x2e432782108173) (w 0x16e429e82070f2a 0xc3cf835f0f52 0xe941db898b0012 0x15fc2aa81e50aba))))) (q (q (q (q (w 0x2740e2806d0f5a 0x2e6275801d0076 0x1e5410983cb0f49 0x2284046818f0e82) (w 0x175c1ae8381070e 0x11c0f287ad0172 0x15742aa83b700da 0x91c5128785038a)) (q (w 0x262c3cf835f0f52 0x15fc00e803b013a 0x19341c8408d89d6 0x298c1f987848173) (w 0xe0c29780b90246 0x15541db805106ba 0x176412b8a570aba 0x13ac2bf87a90bae))) (q (q (w 0xec04e80090006 0x230205cc08d003a 0x23405c80130c9e 0x4e00e84eb0afe) (w 0xedc1ae836d09d1 0xc2bf87a90aba 0x16fc00e803b013a 0x53427580130d02)) (q (w 0x4e00e803b013a 0x762b5852b06b9 0x741cc83510d11 0x1a042ec803b8bba) (w 0x6543c282470b76 0x14c0e581c50e86 0x14640d487a90006 0x4c39d84eb0afe)))) (q (q (q (w 0x2a40c885e880a7 0x1a742dc85bb039e 0x6440e7408d8bb2 0x16ec054824b0bd2) (w 0x177c01d409d8b72 0x15243c2808d013a 0x14640d487a903c2 0x4c39d84eb0afe)) (q (w 0xa2c490403b80a6 0x1ea42ef893f00de 0x27413682710bba 0x14640298177011a) (w 0x2e6275857f0026 0x1e92091c5990919 0x22142f8814d88c6 0x1e8c3d081230daa))) (q (q (w 0x6442f48411081a 0x24fc3d983f10172 0x1ec42e085df0bba 0x1ea40bb808d013a) (w 0x1cec28d84eb0a32 0x1cc41cb80530026 0x17a201dc57f0076 0x94c0ca405389e2)) (q (w 0x14e28c8053000a 0x6a401d81090f09 0x1cec275857f0a32 0x92c357403b8026) (w 0x1e142ee85bb048e 0x1cec28c81a90ae2 0x13ac01d85550026 0xfcc12b408d8afe)))))) (q (q (q (q (q (w 0x248204ec177031e 0x27405cc95704a2 0xe641a9825b0b76 0x4c39d85190352) (w 0x2341db83cf02ee 0x15fc275803b0aaa 0x14c02881ea8213 0x1e8c49082510f32)) (q (w 0x16e404e8409084a 0xd742eb867f0d02 0xf3c0bb81090a5e 0x4c28c873b0f52) (w 0x15741cb83b70aaa 0x234275857f0076 0x11c028811e80a7 0x1de41bc81910bd2))) (q (q (w 0x101c20487a301e6 0x9a413585b90f32 0x1a042ef82470496 0x1b400e87850cfe) (w 0x2343d980530a56 0x1cec28c81a90f52 0x15741cb83b70026 0x13ac01d85550abe)) (q (w 0x93434040538afe 0x1ea4036801d0f0a 0x4c39d85190352 0x15fc275803b0aaa) (w 0x175c02c401d80a6 0xd7202cc57f06a6 0x15c402c893f0a5e 0x2a412685b90f0a)))) (q (q (q (w 0x1cec28c81a90f52 0xec1db85550026 0x7402984eb0afe 0x1e142b8825a80a7) (w 0x5dc2ee83ce80b3 0x1a041ae852f00b2 0xedc00e80530b76 0x14640d4803b0aaa)) (q (w 0x15fc27580130e76 0x262c10340138f52 0x233200ec18d0bd2 0x824146828900ea) (w 0x118c30a87b08077 0x2374311405388b6 0xaac1cf4059897e 0x27605e80e4811b))) (q (q (w 0x1852079c2c5123d 0x9d452f41098556 0xaac308833d0682 0x218c2318a2e8247) (w 0x118c2348770832b 0x1dd42328864832f 0x11cc3b64197832e 0x11cc3af41c590a2)) (q (w 0x48c3d881eb8f4a 0x48e079831708b6 0x84611182a70681 0x48e47f80f30246) (w 0x2152126c0a90371 0x1d020cbc197038a 0x9b414441c58452 0x1ec423987a484b3))))) (q (q (q (q (w 0xd0e2c08644853b 0x1e9423287a109ae 0xcea1a6c3170ebe 0x24921b6c21d0606) (w 0x834114874107c6 0xdc649d833b0f5a 0x1aca1b9c6ed0f3d 0x1eb429985a103d2)) (q (w 0x238426f83cd06e6 0xcac13a86230e6e 0x4a425a837105ba 0xde628d85c10f52) (w 0xec1cdc04b0409 0x55c3c2818112d6 0x1ecc19588df0606 0x88c10e87848753))) (q (q (w 0x1ecc2f183a90676 0x160415587a506f2 0x11cc3d881190212 0x1e8c3af845b0f4a) (w 0xa5c181893a86f3 0xa2405081b8852f 0x6043c243a9851a 0xd341bc43b38752)) (q (w 0xc5c185812311fe 0x193c14e412381e6 0x48c14ec79b0ebe 0xb144ab83170616) (w 0x118c08487b08247 0x31c01a87a10726 0x9cc04e80eb018a 0x88c10e82290f0a)))) (q (q (q (w 0x1e9405e833d0682 0x6fc00e40eb88b6 0x91c2db87850bd6 0x190c26b80a9082a) (w 0x115c22a828b051a 0x4243d884630f42 0xd4c1c98033070e 0x116c3d287a9017a)) (q (w 0x1e6c4ab80eb01b6 0xc5c16286af0616 0x63401a401d8246 0x36c00e828d0302) (w 0x255c0758155017a 0x1abc091830b0f36 0x1e8200ec317058a 0x4643d88463147e))) (q (q (w 0x26c1a98425085e 0xa2c073818f031a 0x1682019c45b051a 0x12fc0f4862314a2) (w 0xb7413a87b3060e 0x8ac2be893b052e 0x1eca06dc5c10ef2 0x9d43c2836d00b2)) (q (w 0x1eca02cc5c105ba 0x87425f87850bc6 0x39e02c833b06e2 0xecc19d85d5060d) (w 0x39c0b981710446 0x46406d87ad07c6 0x118c02987b10a36 0x7401980c70f42))))))) (q (q (q (q (q (q (w 0x5540a887410ef2 0x116c3d280eb0252 0x1e6c3578123017a 0xb144ab830b062e) (w 0x1de41f189bc803b 0x4a40aa81510e82 0x39e18083388067 0x9ac04d87850bd6)) (q (w 0x2384019809d084a 0x1eac28e85070df2 0xd7c0bf8181031e 0xa2c22b828d0152) (w 0x118c3d080c708a6 0x1e943d987b10f5a 0x1904325864f0ca2 0x1e6c4ab87a9003a))) (q (q (w 0xc5c09180bd0d5e 0x76162845b0616 0xa34075c0c70f41 0x1e140d781a300a6) (w 0xcf41a0830105fa 0x8bc07341238552 0xe1c13580350f0a 0x3a407281a70052)) (q (w 0x31c1458457051a 0x193c3d884630f42 0x116c15481230c82 0xc0417e878481cf) (w 0x9ce0e588ce8247 0x18a183c39b0411 0x8c43c240638786 0xad43c2430b846e)))) (q (q (q (w 0x2a142d7434d8576 0x8221bcc3fd1512 0x28021c9c1af0352 0x18540cb439b86ce) (w 0x71c46643b988b6 0x19121dec2d705b2 0x12ac12f43c58b06 0x193c19e43cb8966)) (q (w 0xd215ec2bd05de 0x3a401483d1870e 0x4e40b443d588ae 0x5a60e48a088273) (w 0x161a207c3d90ff5 0x10b453044118882 0x10ae21588e6882f 0x24da217c4d711e9))) (q (q (w 0x4e450e44438b02 0x4263278108889b 0x240a22fc64b10b1 0x191c3c744678c8e) (w 0xaf60a882bc8943 0x19b2274c6510e11 0x160c35144f1801a 0x14360bc889489ef)) (q (w 0xdb2295c6511275 0x15e44fc436d8c96 0x14e6321899e8a5b 0x9ca29ec1770cc9) (w 0x259c49f42738b02 0x165623285d08ad7 0x180a2ccc9710d05 0x13d437f45af8ca2))))) (q (q (q (q (w 0xb1e27982c68b6f 0xa5a23bc4f508ed 0x180406d42978c92 0x1ec001807c81b7) (w 0x1f6327811880f7 0xe2208cc6490a59 0x5e439043898c92 0x14b613485ae89e7)) (q (w 0x294a2d7c57f11a1 0x194406d45d18392 0xbc4175825a81b7 0x177e40f868a8baf) (w 0x96e340825b0b75 0xf82301c58312a5 0x8ac372460787fa 0x1acc35246658452))) (q (q (w 0x168c2d084fb03d2 0x1d141ec87e48cdb 0x79c0f485a5036a 0x19b42be86a50fbe) (w 0xcfc4e480bd054e 0xf3407983150682 0xf643ef41b58ca2 0xc562be87450fca)) (q (w 0x169642783d90eb5 0xb8600e82e108c1 0x1acc341c2a10675 0x1a2e3d481230d13) (w 0x54c3a083d90f3d 0x6d409482e10ef2 0x255c2be85a10abe 0x1ecc32883cd058a)))) (q (q (q (w 0xa8435941b5862e 0x6d43d2468d854e 0x15f42d08569062e 0xf34162865112ae) (w 0x9a414541b591fe 0x1a7634686b30676 0xd64351c4fd0d89 0xcea358c4f90d5f)) (q (w 0x7844cc89690556 0x25ac103865102f2 0x1b062be8209031e 0x1a92200c4011305) (w 0x662365c2a70542 0x16720dcc1b9000a 0x25a236ac4fb09fa 0xa9c32885010ada))) (q (q (w 0xc5c3d4857d0d1a 0x3cc47f82c512ae 0xcfc04485a08dcb 0xc1c0ee81e100f2) (w 0x1b943d5818f040a 0x15f434686c10ca2 0xb144ab83170f52 0x1e92372c0f311fe)) (q (w 0x17dc39388e109c2 0xcfc2ce81290a36 0x63410281dd03c2 0x1ec40da801d0dca) (w 0x1ea42be868d0522 0x23fc3288957062e 0x13ca372c2c501e6 0x15f40f481dd11e6)))))) (q (q (q (q (q (w 0x63c0c089688df3 0x1e410446ff8afa 0x7c1464709860e 0x82404487090e43) (w 0x15f43d485a10dfe 0xc1c12486448e13 0x19444ab86e50afa 0x1cbe16280f311fe)) (q (w 0x159c3d989e30f49 0x60434586b30ef2 0x1be4384855f0e5e 0x1b941a0833b0252) (w 0x23fc32881b501e6 0x255c2be83170f52 0x22bc2ab4567858a 0x13b402c807d0902))) (q (q (w 0x63c044877902ae 0x1b0418081e903ba 0x1ea41d983a902e2 0xcec16289570afa) (w 0x4a40da83170f4a 0x3cc2b382ab0682 0x1e8202cc8ff0ca2 0x72c1b385e90192)) (q (w 0x22428382070f3e 0x14a40bf81570f56 0xa2401280dd0a36 0xbf434e807d0c1e) (w 0x5cc0bb827504d2 0x138436e888100b2 0x1ea40da801d0f4a 0xb144ab857d062e)))) (q (q (q (w 0xaac1a081290676 0x23fc32880f30ace 0x1de417087a480b3 0x157c0f4868b0f66) (w 0x168c2d08533052e 0xb144ab857d062e 0xaac1a081290676 0x23fc32880f30ace)) (q (w 0xb861b3879e852f 0x5fc23f85070f42 0x1f4044820502ae 0x1eac06d86c103ba) (w 0x14cc29481230f0a 0x1b74440857d0a36 0xcec14b87a509c2 0x7418b82c512ae))) (q (q (w 0xaac1a08129036a 0x23fc32880f30ace 0x175431087b281b7 0x1674307855f0b82) (w 0x12064e885048767 0x9d413485a90511 0x146c29480db0f56 0x1b7c440890f0766)) (q (w 0x1643d284e10dba 0xcec09482dd052e 0x15f42b382ab0682 0x6d447f865112ae) (w 0x3cc00e8317058a 0x1c8405085e880b3 0x824183828d0512 0x6d605687a481b7))))) (q (q (q (q (w 0x17040c081230ef2 0x255c06d818f0b32 0xcec16e8059058a 0x3cc15583410252) (w 0xc5c00e88ff0c9e 0x63c2cc85d50f66 0x23fc32782ab01b6 0x16418b82c512ae)) (q (w 0x63c2cc429781e6 0x159e16289568767 0x9d432d83030f09 0x36c1d9818f0302) (w 0xaac4ec8a2f0ace 0xc5c14b88ff0c9e 0x36e07985ed00b2 0x138424d88490ea9))) (q (q (w 0xb142c08956852f 0xecc14640db81b6 0x16a6027897a8937 0x144e28988a10731) (w 0x146c310c35f12a1 0xa840df87848d17 0x1c6414446e5854e 0x1c261838209051a)) (q (w 0x23fc07983170dc9 0x1b9607982050e12 0x10e2384c1bf0409 0x16261b3851d0b12) (w 0x1e9238cc3d70735 0x1604372472f87ae 0x1840df81ec8dcb 0x1d040a087790246)))) (q (q (q (w 0x157c3d288bf09c2 0x198c00e872f0b16 0x147439388e10e4a 0x1643d680db0f62) (w 0x2f43af818f0f56 0x60447f82a10f0a 0x1e7c18b80f30dca 0x1ec428e801d0bee)) (q (w 0x1eac02c87ad01b6 0xc5c07986e5031e 0x57c1bd82948e63 0x198439484db0b9a) (w 0x1de425f86250ac2 0xb7409187a50f66 0x1cc41a083390c96 0x243c47085050a0e))) (q (q (w 0x1c7438f87271102 0x5fc47f801d0bee 0x14743d3879d0302 0x1643d680db0f62) (w 0x3cc372818f0f56 0xf5c3cf4295862e 0x98c34f45cd8f4a 0x1644311815f033a)) (q (w 0x2204331890f0a0a 0x1b8c36f815d0ac6 0x173426d8a6d0dba 0x1e943d98779097e) (w 0xce432582dd0246 0x147414a82910682 0x1e9c3d687b10f56 0x7418b879d0f22)))))))) (q (q (q (q (q (w 0x5fc47f80db00b2 0x3cc372818f0302 0xcec17f878482bf 0x11dc3d9864b06da) (w 0x17dc1b1819d0522 0x198c442895f0b22 0x1b7437186e11102 0x742708679126a)) (q (w 0x1e74094818102fe 0x36c3d8851d0f22 0x3cc372818f0f56 0x1643d6815f0e5e) (w 0x1e7c3d2831711fe 0xd9423b4059862e 0x1644ab40db8b16 0xc9431b4059858a))) (q (q (w 0x676365833c82bf 0x23fa131c4b711d9 0x16418b83e3038a 0x71618b87a50ace) (w 0xa340bf818f12c1 0x7142c2820d0c9e 0x88c10e87850542 0x3cc18b80590ace)) (q (w 0x16644b0429591fe 0xa34145817f04da 0x269c0e28585041a 0x88c10e87850542) (w 0x159c47f831700b2 0x24c214ac29501e6 0x4a43bc87b30246 0x136c27084b7096a)))) (q (q (q (w 0x8743c282a1003a 0xc5c02c85670446 0x1eaa1b1c8ff01e6 0x17de1af836712a2) (w 0x17dc21c80b50529 0x23ec33185910a36 0xc5c1b186dd0dc6 0x16410680f3003a)) (q (w 0xa52330c1c50ace 0xa844d387ab06ce 0x159c111821d0f0a 0x23fc079831700b2) (w 0x31407e85e8852b 0x48c057811b0182 0x52425987790ebe 0x28043638129028a))) (q (q (w 0x8a43a080f3003a 0x23fc111821d0f0a 0x2d418b80590ace 0x193c3258984815f) (w 0x16ac2708129067a 0x91c38888e10f5e 0x1394381870d047e 0x139c28c85910512)) (q (w 0x1eac28d8583031e 0x2bc1af83670bee 0x7433087a3052a 0xa843d481c5041a) (w 0x159c111821d0f0a 0x23fc079831700b2 0x7f41d18556815f 0x27dc276828903f2))))) (q (q (q (w 0x183c08485d904da 0x1eac28e87b10c9e 0x157c2c8851b12a2 0x52437185370cc6) (w 0x31c2f4875f117e 0x83400e80cb0192 0x8a43a087a9038a 0x88c10e87850542)) (q (w 0x23fc18b80590ace 0x193c307411b81e6 0xa5628d851d0f62 0x223c26b80fd1501) (w 0x1d7c3d18779013a 0x22fc1b18129028a 0x164438688e109c2 0x7e427685e9052a))) (q (w 0x9b4122826b031a 0xa2c14687ab048e 0x714106801d134e 0xa8411487410f52) (w 0x159c111821d0f0a 0x3cc47f831700b2 0x13b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,16309346334),(10,9445868004799736561710),(12,12550848672),(14,729147),(23,1017933375103950986),(25,871568124268244830591187165214),(29,589315076039844344524541403274),(31,129660024460957366941220875),(33,41874475133435564093121463093094916126),(41,77379812573302132136665118),(44,1441851),(47,911195807453633827885478969392),(49,1067447679351627914),(51,9664061455),(53,279805581965369832402776670225),(54,132506319167658),(55,116009685147786),(56,12322888959833724805134),(61,11678122127),(62,1121530462130938039),(64,77682376312851226212778126),(65,1094505015002120238),(70,77380439803182519239966893),(73,471007622648128310583484965689894864699426),(74,9445872510601608528045),(76,102816082608270),(77,116560246309013),(78,968356390840836155),(86,37783211944479808718897181),(87,508960090045931579),(89,100065357152390),(92,16308920494),(93,842273746773524627),(94,1515673),(97,101167352135815),(104,871585958027008460576632012879),(107,623994324130676644912200835242),(109,33615931619901783123973475719641144025665392410658),(112,846779546028163211),(113,1071980969685639343),(115,477900169424069408243508256798),(117,824242854582468638),(121,1491003),(122,1121502422369616022),(124,707150362641645626),(132,1121523865061171383),(135,1085464278964977830),(140,139104396050608),(141,7932991747442038546491),(142,13577348635934058946608),(144,75264598406563314047271062),(145,869298643206905886),(156,9664208929),(161,37783396497499936803749944),(166,66526426882078),(174,480499473734255572127530993747382554083357),(175,77380587606845628618318001),(176,91819019944070),(177,94018043199622),(178,98416089710726),(179,124804368777350),(180,134702725243055),(181,92918531571846),(182,95117554827398),(183,99515601338502),(190,133602609111123),(197,9482747978299311702166),(202,1153047411036987479),(203,136353804386393),(204,1035923583082487942),(206,633883637721711132721687035950),(207,9150404751430072582169),(218,37783211903932017030709277),(220,599232499111751435999570624679),(226,7583965243),(231,837765199746654346),(234,1135041812513890484),(236,77380403143911792570761396),(245,83571004612638),(251,124825428261896389619474479),(263,13577348635934796931113),(264,9445602261084432310432),(266,1071953480082710663),(269,940911810296795772580843454524),(281,1135041812513849524),(284,1089971177462849682),(285,1135043461982863540),(288,1783487032405360684),(292,67404403669590202182320266),(294,1089987120784113843),(299,837769598330101906),(300,1103483076057931942),(301,9298276039463032750258),(303,138553096110173),(304,7505127921030311341810215338016883),(305,29319808829433623911571482),(306,1139547611231781084),(313,129754184671371),(318,102816284008602),(329,1116976274834137143),(330,73751596268429292434415646),(331,12987588770973440737312),(334,1157508673091141662),(335,1860030631871299598),(347,8781695141208057888968),(350,1121502422637977753),(351,12322934001327489499150),(355,2535600816102142132265419658395682),(356,37783212016548400826384464),(357,633901471628318969761451409588),(367,1071953480082636939),(368,56630687883294),(387,1071953480082833547),(389,1085473625149415454),(390,12987070831177165439005),(393,1071953480082661515),(394,1085498911500148782),(396,16107618416),(400,1080992019110232232),(417,17181687983),(418,9187564044322335940742),(419,98417968562207),(420,136355885244595),(421,1153060609203863725),(422,1121502422503882782),(423,795405236739315700669813711984405307982853117093699053730013976444952),(437,136355885326525),(438,1139516820946280621),(440,42539210835691884521147757544654241822),(441,12987016787981905428510),(444,34760233285634986286137366),(447,106115557081245),(452,1139543212178481356),(453,1153054011597332656),(456,76171182144857987270131866),(457,1071984816164249742),(460,1117024664621220008),(461,255044967790932805512935505942),(462,589316285113278448538689577094),(463,9445602263284059603117),(468,8929061902373466046630),(472,1491040),(473,633900564749477784462659281063),(475,130857051988138),(476,9445777918512933830745),(478,6936818041062713122950),(480,1085466478122491934),(482,140752992321711),(485,9298158927726081425501),(487,1135039063399170220),(488,896308694488260742),(489,96218408665227),(490,36890458415875637913166207553096564880),(494,1139531114798727325),(495,36574286124867380446691360),(496,29319808829438021958082586),(498,1094495120404332698),(501,114912589840528),(502,16107839632),(503,529874911100267618438054412318),(505,1067455927769473054),(507,73450729886136926427529384),(509,8855234388183685062800),(511,17181843678),(512,156546505898356639173873874174679359504390),(514,100616656593031),(519,819708463931637777),(520,119861331779735),(523,134706416558269),(526,1094475876199088174),(533,12215123999),(535,1094495120471548102),(536,130857722667147),(543,5111781311525474403186864887676953),(545,129755929600175),(550,12886081569),(558,29319808793404826892607514),(559,1139516821147680944),(560,37782916796574629366071325),(563,1139547610761617589),(570,134702725243019),(571,2535600817311215543840439949131810),(572,3514715),(574,1139540462862344379),(576,108207863961089854363459622),(578,9334921798841600958624),(586,8929034874177625145458),(589,633900564749477784462659281046),(590,864790096045736000),(592,1139547611231781052),(595,1139540461050355805),(605,589315982623528591052822945822),(609,4929214849670090117569979613790238),(612,1139536064882999453),(616,138553297944732),(617,12987016787981636993041),(625,96768768688294),(627,69823878667341090608521391),(628,1085473625619144864),(630,16242229475),(632,1026919683100868776),(633,77380403125894095123636397),(635,1040428282691272873),(641,103366643802266),(644,29319698112943135964528654),(646,9335169526511208620205),(649,74962256325246109491724454),(655,1090001967144059050),(656,133606166700245),(657,8191340772507713495179),(659,13872514559911175979096),(661,1085473625686343855),(662,1085473625619210419),(667,34156139337730741036646417),(668,8818512056613516525702),(669,12987016787981905403921),(670,9445872512800698884269),(671,4827797844751267756593981648420878),(673,13577312602188029493265),(674,13208413754460270772294),(677,9445872510600199184563),(690,14647165183078376472610),(691,1425467),(693,9298276039463033012434),(699,3547409),(707,981904030141407383),(708,299615645461891783585207615510),(713,3547421),(714,3579060207452397232153),(716,77380440032895240448180391),(717,9335137990867450216649),(719,1094478076094881962),(722,1134986279256858705),(724,8781442908837834277003),(727,1094504467327066330),(731,2535581007851665260734022372622370),(740,1071980970759241866),(742,7583965214),(743,14020660462505091891230),(744,69823399024970827616837678),(745,58035339234529919429312576),(747,9150688559029829476539),(751,837768498281513018),(754,14942313105852063088706),(755,3350797),(756,80273610948638),(757,68915892971992665942253714),(763,70124449834157238676676638),(764,1080944184179867760),(765,702641815480746012),(769,1040432130981970062),(771,284755528844466903997535723546),(773,8191345281055680061597),(779,1071980968007803050),(784,1044962119425318983),(787,1116972981198831736),(793,1121502421899878560),(798,9298276039463032791218),(810,14351864145614343323654),(811,5192913417963174971928579718742064),(812,27808651518889292021841934),(813,42540407648904716585547831252683751591),(814,1589814654229102606),(815,15089887040847405711394),(817,3481969),(818,58337386208482034704834614),(819,3547423),(820,1562817797422809148),(821,9445602253386844151953),(822,5192893617572524145707394207645742),(823,77380144857958016494444720),(825,1035943925054292115),(826,240188175866838093827227697166),(827,2744607),(828,36574286156395326617550880),(829,65893393987040003142942866),(830,9445602255585867440273),(831,133605831188693),(832,133605831123122),(833,9445602263833748349104),(834,8228094636420488282251),(835,9445602261634590703773),(836,42540123643161972552212563801826230440),(837,1040432130981437511),(838,589328374592835523715018383532),(839,601707171482019217629267410998),(841,33732953654295147924814780809737404433),(842,8486466149785069477952),(843,102816753819818),(844,1071958427885191337),(845,3547457),(846,42540123643161972367713597317381947542),(848,37783212016548399215509552),(849,1071982620563947724),(850,810743601982406702),(851,15052993570294320398402),(852,1121529911972389045),(853,7121294495598012334134),(854,13208904641871515795486),(855,130857253486810),(856,15973785818),(857,71939498793112749145948328),(858,1080992019110232241),(859,7932924206094562181166),(860,103366643761299),(861,1878069771875614780),(863,299616249703458678613349761050),(864,72844901899249360240484494),(865,589314471097134509616406077457),(866,1071986468854644940),(868,1711498158918238300),(869,7121276478999942758446),(870,3514711),(871,1067475718978773158),(872,1715922041670615066),(873,6420115518126182506542),(874,1153054011731779760),(875,16980091054),(876,27808651554922487624187926),(877,9298240007917235052746),(883,1153027620095860785),(885,36574175493945280184918033),(886,12987016787981905813536),(887,1139544862318493884),(888,76473487157030168680571050),(890,1071978221108019370),(891,623996742240588306150480822446),(892,633900262407112732231886823597),(893,9297942706013082640430),(894,702614870398582801),(895,5192910949640801699052377146253479),(896,633897842784563548950944284816),(900,1071953480082890918),(901,1657454962584191024),(904,3383667),(905,12765709898993713274909),(908,279805582297415733729370046486),(909,9445602263833748152473),(912,828762947891355783),(913,37783211944479808718872593),(917,851282596369686674),(919,62127843434526),(921,102816753819802),(922,13577348635934797389872),(925,133606233923782),(939,9298248963432396005392),(944,684627416971264024),(951,9150566928848098377817),(957,1139544311555875029),(962,98967590600734),(964,1135026963334570077),(969,1139544311555612853),(987,1040432681274646678),(988,1085470326346080422),(989,134705611301043),(991,837749804301860922),(993,864771402066083904),(994,80273610948686),(995,963869287847886934),(996,68915893012521213693763723),(997,80273610948704),(999,133606166700233),(1000,37783211944482009621430304),(1001,999920078253678731),(1002,1135006073687965820),(1004,9298023808193931911324),(1005,990912328639144075),(1060,131947905556497),(1071,29319698108434585984573454),(1075,130855441244333),(1085,534854176828931903333271257224),(1086,100067639132328),(1087,77380587629339986852446377),(1088,3383655),(1089,783720353071489158),(1090,3449209),(1091,3088753),(1092,1697919188905623600),(1093,77380587624863328548389044),(1094,6899906535768877908119),(1095,1026940026482163865),(1097,284755528881373903497283764246),(1099,36573843403003012200005657),(1100,36574286124865180886564896),(1101,139104396099806),(1102,13872496542763753201752),(1103,17181761758),(1105,29319845686895725909377038),(1106,1139516821147566234),(1107,34156139337732942207516704),(1108,824256599686439062),(1109,103366643826863),(1110,599230082440861471039386992786),(1112,3023183),(1113,1094475876802961555),(1114,995415378645098652),(1115,1094477526137757846),(1116,828762948495417479),(1117,96218743521310),(1118,130854568697931),(1119,12987016787981636935697),(1120,1573046),(1121,8781492448434943377550),(1122,29319845722928921511723030),(1123,102816082485395),(1124,1094477525801844870),(1125,986391685037965469),(1126,98416425255046),(1130,8523395679932774801543),(1131,8781695141208057634991),(1132,8929066404872709161106),(1133,3121505),(1134,1715924790516776992),(1136,3514721),(1137,833262149740863630),(1138,9445818439364708212896),(1140,633899051488977156363099267118),(1141,3383643),(1143,1134987379708313724),(1144,2028448957264014187371642338213922),(1147,140754468774108),(1148,3449175),(1149,3383639),(1150,3088727),(1151,1572923),(1152,819735405792378934),(1154,8781442908839042203787),(1155,9445602263833211412640),(1156,1139536064883155144),(1157,136345415245854),(1158,2892119),(1159,3416445),(1160,77380440028378443594170535),(1161,1139544311555645621),(1162,9298028306845622304814),(1163,14315123807345938333762),(1164,140754468774076),(1165,846779545692643467),(1166,8486502191235264069766),(1167,1523894),(1168,1491118),(1169,103366643654795),(1171,9445872513350522044600),(1172,986391685037899915),(1173,9445602263284059619501),(1174,846779546229497995),(1175,103366643826827),(1177,1071959527463968934),(1178,34156139369260888915304480),(1180,8486502191785355919560),(1182,1139547611231699122),(1185,139104194642113),(1186,3383631),(1187,1094498968963571890),(1188,1589814654229069838),(1189,3416411),(1190,73148203431966121018425546),(1191,31435871735624143372337174),(1192,1044962120432017583),(1194,12483674158),(1195,1523886),(1197,240188175867049786649616834577),(1198,1573038),(1199,13208413754460270542886),(1201,783706608773414958),(1202,103367400792108542938767439),(1204,5192910949640875522083311016345768),(1205,8781519474430888452238),(1206,846779546565255338),(1207,869297544702107818),(1208,140754200338616),(1209,842274297670213779),(1210,9445818464105934692528),(1211,34156139337730740969537553),(1212,940907879848905379600898433116),(1213,8781442908838840983698),(1214,6494024117452704669832),(1215,73450582456316567458594962),(1216,6420169582762187407393),(1218,1135043453391888414),(1219,9445602263284059644064),(1220,130857051578507),(1221,130857051480203),(1222,13872496541113814548536),(1223,1139543212849643690),(1224,1071959527463968910),(1226,869292046606532638),(1227,36574175471427282584936465),(1228,1071960626908471438),(1229,1103514963975757970),(1230,9445602263833748308137),(1232,106115422855322),(1233,9445872510600199282875),(1234,633897239760607875672899977280),(1235,1040432681274695830),(1236,9150449786876590481433),(1237,77379960309436541844815936),(1238,8781438389294415822982),(1239,999917328870465671),(1240,1026942225639637192),(1241,1094477526137757862),(1242,9150449853405299318936),(1243,130855441088621),(1244,1697914241036337190),(1245,1026942225236975816),(1247,13872496542762007986201),(1248,633900564749477809754446954696),(1249,9445854480806110961833),(1250,69519986937908557633470598),(1251,8486326530506415587462),(1252,1153027619627073696),(1253,1153058409375268981),(1254,1508768004824498224),(1255,633900260636220797006654996632),(1257,1094477526070509718),(1258,1094477526070542490),(1259,869297544030929050),(1260,1121502422705299632),(1261,8781496958631842013354),(1262,1589832797848731696),(1263,37782916796570231319560221),(1264,8966117539351138853014),(1267,1153058410180837545),(1269,1585386372356243488),(1270,999919527894032538),(1271,1094498968359362743),(1272,133056142303399),(1273,828762948898046099),(1274,1026941125792456904),(1275,1121521666105204940),(1277,1121521666105114777),(1278,1139541013155184840),(1279,109412682498185),(1280,29319698144468883111936022),(1281,9445602263833815261337),(1282,1121523865061171353),(1284,134702725243050),(1285,299615645461932312132019552281),(1286,8892402627796627103920),(1287,12765709902292852490266),(1288,29319845736440270149648410),(1289,1099011914909311159),(1290,783688464079659054),(1291,1135039063399309484),(1292,8523422700980582056135),(1293,1139547610493149365),(1295,1153060607593242797),(1296,1139547609687875765),(1297,140753462059223),(1299,8929070911221921120426),(1300,1094477526070411403),(1301,589316285113255926692261986334),(1302,13577312604388730871887),(1303,140752857792632),(1304,16242303203),(1305,9445854496201421283509),(1306,842273747780214938),(1307,896317493198766215),(1308,8486331036855090659496),(1309,1589839395187032124),(1310,1135041812513849533),(1311,69521204589670402100478086),(1312,9445854489604351516841),(1313,9445602263284059447449),(1315,9445854489054595702953),(1316,136905171386561),(1318,9445872506200005189811),(1319,279803768687284843354467311642),(1322,9445854495651665469621),(1324,1117010367009726510),(1325,103366643826861),(1326,1094478076094898349),(1330,999917878962176135),(1331,616567892894588971334980010152),(1333,1932097572362125344),(1334,34156139369260889183813712),(1335,1094478076094898330),(1336,14020088512500852293692),(1337,9445854468161995727008),(1338,8966117537701804040339),(1339,133604757094517),(1340,8892199937224012578862),(1341,1094477525197996179),(1342,127558852591782),(1343,102816753819823),(1346,3039575),(1347,34155991763778151360233489),(1348,12618090910408166268950),(1349,9445872513348709843125),(1350,9445872510050443428021),(1352,1099011911687790739),(1353,4787213223945863495938016134922379),(1354,9335174031210079281335),(1355,7121226927307466588188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eac07ec18f07a5 0x146c08487b10a3a 0x217c33180650b22 0x111c45f81490dc6) (w 0x46c2f4875f06be 0x27406580c9018e 0x83400e80af0f42 0x159c1148741038a)) (q (w 0x23fc079831700b2 0x7618b879f0f4a 0x2762aa83b7079d 0x189a057c00d1359) (w 0x21bc003800b001a 0x744ca88fe81e7 0x7618b80590ace 0xa8419382a71455))) (q (q (w 0x743cc857d0456 0x43c166828680b3 0xe7c17586b30302 0x8ac36a80590a56) (w 0x743cc86510afa 0x46e2af846080b3 0x8ac00e87b90f31 0xf344ef83b0838b)) (q (w 0x6a42ce85a30abe 0x1acc3d98779038a 0x117c16e82eb05de 0x8ac36a852b073e) (w 0x743cc86510afa 0x276a02cc0590252 0x11cc1ef41c58392 0x1e6419381c486c7)))) (q (q (q (w 0x111e115857d003a 0x13a4346405980b2 0x8ac36a80190682 0x111c2abc6510afa) (w 0x162223c01d0f32 0x743cc8557118e 0x137c2af8a3a8acf 0x12fc330c3d90b3a)) (q (w 0x1d041d8879f0352 0x4a405984bb060e 0x1e1422f87b305ba 0x1de4328839f05d6) (w 0x854223852b05de 0x743cc855700b2 0x1662b3822b0afa 0x1642abc1810f71))) (q (q (w 0x14ac1cf82eb0f0a 0x194400e8799088e 0x6fc08740598456 0x8ac36a868d0506) (w 0x25aa223c6510afa 0xbf418085df00f2 0x8540a984470a56 0x9f4004822b0afa)) (q (w 0x159e00e809f0142 0x157c2b484611051 0xe6c410469f803a 0x2241048815031e) (w 0x4a42be801d079a 0x1a7c16e852a8d8f 0x55c36385a1088e 0x206c23285670f02))))) (q (q (q (q (w 0x4a42be822b0ca2 0x32413e8767102e 0x30405a809f0142 0x231c48f4447803a) (w 0xaac37c4447888e 0xd0419f842b0d1a 0x19442be822b0daa 0xc1c0dd87be8857)) (q (w 0x743468283021e 0x15f410a86510daa 0xd9c14f45678456 0x31c26f88170dba) (w 0x4a440d8157097e 0x2054410801d0f02 0x43c1e68089031e 0xc0433680651052))) (q (q (w 0xbb4360836d03ba 0x7bc00e817702e2 0x14ac115857d0ca2 0x16421584470ace) (w 0x15f41898156853f 0x118c08d469f8456 0x205c30888270dfe 0x206c34f80c701ba)) (q (w 0xbf417f87811052 0xc1c0c085df04ea 0x194436a801d0f7e 0x8ac2be82150252) (w 0x111c2b3852b05ba 0x46e14f80590856 0x46c17585570d65 0x1b542b3852b053e)))) (q (q (q (w 0x111c115857d0ca2 0x1ffa08dc0590856 0xb6c077823907ca 0xbac40784bf0cea) (w 0x1dfc1ec8069009a 0x14ac22f87471002 0x5443fd820712f6 0x3340e380bd02aa)) (q (w 0x46c48f890101a6 0x8ac05a8215088e 0x10ac094831b0afa 0x6a433040cd80b2) (w 0x34e2be83070ff6 0x157c2ce80790725 0x12fc069857d0c4a 0x117c40781510efe))) (q (q (w 0x2f429582dd0d56 0x247c0aa87471002 0x16418d842b0252 0x137a069c6510456) (w 0x34c39b88e1081e 0x203c0a8877f097e 0x1d1c40080bd08be 0x10ac094891f02aa)) (q (w 0x34e11580590636 0x1aac06981830f71 0x247c11580bd0a56 0x225a069c0590636) (w 0x8ac3dc411b87b2 0x844c8429f923e 0x247c2be822b053e 0x247c02482d8853f)))))) (q (q (q (q (q (w 0x10ac177815300f2 0x81c14f8059123e 0x1aaa207c22b0afa 0x2cc2d186b90352) (w 0xc6c32880730112 0x43c14f80590856 0x15f448f81c9040e 0x72420781570456)) (q (w 0x34c02c842b123e 0xa7e046869c81a7 0x103e17682eb0d65 0x103c295856d0d19) (w 0x43c0c0829f0dfe 0x19442be822b0daa 0xa1a14fc0d3019a 0x14ac166840f0302))) (q (q (w 0x1b5414f81bb0d1a 0x334328857d0456 0xd9c40a429f81a6 0x1a722abc439088f) (w 0x19442be822b0daa 0x159e0698181019a 0x1f423f8447102d 0x243c28386230b82)) (q (w 0x137c36e86df1102 0x20840bf881b097e 0x55c1e6801d031e 0x16743c080890a36) (w 0x7a4180866d1052 0x5dc360836d0df2 0x7429582dd0ace 0x15f411581ef0ca2)))) (q (q (q (w 0xa7c02c842b0252 0x13ca223c0d30302 0x1a34155847f8ada 0x8ac36a818f088e) (w 0x111e06986510afa 0x13ce06680d3051a 0x2243a4811b1035 0x7842ce85a10a36)) (q (w 0xa4405e868d0ece 0x74413881509e6 0x10ac09486510daa 0x43c14f80d300b2) (w 0x8ac2be84470412 0x334069844701ea 0x1944118808c80b3 0x183c2148a3c8113))) (q (q (w 0x21fc29989d90212 0x14b412884f1046e 0x224155865112e2 0x33602c89571242) (w 0x19144ba8445090d 0x183c21480dd0af2 0xaac32883410212 0xc2c18e86a481eb)) (q (w 0x3d411b80890237 0xa2c1448025068a 0x255c49082ab019a 0x27c16b429f80b2) (w 0x33c22286448857 0xcf406e842b088f 0x6642bd829f05d6 0xd1408480f5046e))))) (q (q (q (q (w 0x3341458289004a 0x24844ab86510556 0xc742f440cd80b2 0x25bc0e685d101eb) (w 0xa7e49082a112ae 0x33a07ac0f512c5 0x940b98199053e 0xa84145842b0512)) (q (w 0x255c29682eb1242 0x3bc35f429f80b2 0x1f8c3be87e50fc2 0xd1618e87ef0fe2) (w 0xa7c06c847504f1 0xa24215802501ea 0xbac19e852d0516 0x2484150865112ae))) (q (q (w 0x29e419d429f80b2 0x11cc2e183df0522 0x1f8c3f287f311d2 0x19443f787630fe2) (w 0xa441ef44f38476 0xcec4c28473096a 0x1d7c3d887a30f4a 0xc7418587af0f66)) (q (w 0x1644ab865109e6 0x222a185c29f019a 0x334328830b0ad2 0x15a423e44f3853e) (w 0x159e11b899c8a5b 0x14b412d84f9000e 0x70c08680f701ea 0x13cc12882d505ae)))) (q (q (q (w 0x194417781511246 0x255c14f80cd1242 0xa2a2bdc12900b2 0x41404f800d054e) (w 0x11822e8c1c3039a 0x1ec43bc87a508e6 0x20c18e87b30ebe 0x157c094815707ce)) (q (w 0xf9c06384d887cf 0xfdc0d4859d0b46 0xcac193828b0512 0x13ac2e882d505ba) (w 0x944322825b09f2 0xa7c06689210ca2 0x15ec2bc805912ae 0x1986063828a8ba3))) (q (q (w 0x16411882370235 0x3407a411b853e 0xa32336c0070016 0x10741a246758d6e) (w 0x1076490831d0cea 0x2b423984050ebd 0x1e944d987af130a 0x10743d987b10ef2)) (q (w 0x24844ab80f5030e 0x3ac3af441d84be 0x2614056847308c6 0x1ec43bc87a50f5e) (w 0x11cc05640eb8f66 0x31c2e187630ceb 0x1fc43be87e50fe6 0x3ac18e8345068e))))))) (q (q (q (q (q (q (w 0x97c490828d0512 0x1f94077845c868f 0x117618e87e30efa 0x1e8c3d288dd0b9d) (w 0xf342ae839708ba 0x16742d184ed0abe 0x24841a381a90312 0x28a21a3c25f0af2)) (q (w 0x24840e683470ba2 0xb742bd8129019a 0x255c1cf866d0676 0x19442bc811b0daa) (w 0x16721a3c059053e 0x26cc53d81a90a8e 0x1074127825b0ba2 0x1b541cf866d068e))) (q (q (w 0xcec16e829f0af2 0x4a42bd811b0ca2 0x1644ab8921019a 0x3241a280ea88bb) (w 0x1174145825f1242 0x19b41a3841d049e 0x255c19d839f05ba 0xa7c06680591242)) (q (w 0x19442bc811b0daa 0x26821a2c57b0252 0xa9c185866d0ba2 0x24841a280bd064e) (w 0x1b5402c8957053e 0x4a432885790236 0x16842ed88b48617 0x18dc29680bd09e6)))) (q (q (q (w 0xc2c22f86d70ad2 0x255c08d86510af6 0xc2e094857900b2 0xd0427482a70cd9) (w 0x19442bc86d50616 0xa7c02c892112ae 0xc743c2430b8236 0xa9c1a3c6cb068b)) (q (w 0x255c328834109d2 0x46c14f80591242 0x1641a38920883b 0x94431e4347853e) (w 0xd161a286a488bb 0x13a63d9831d0fe5 0x1e844c2814d0369 0xc743d887790f5e))) (q (q (w 0xdfc16e8129019a 0x117c274841d0676 0xc2c2bc8a230236 0x6d6328805912ae) (w 0x170c3f28a590159 0x6d43f8877d0fde 0x4a406685791446 0xcec1bf82dd0616)) (q (w 0x117c274841d0ca2 0x6d602c811b12ae 0xb6c4b9810302d5 0x16742d1854707ce) (w 0x96c0c381a90af2 0x24840da82511366 0x117c185829f019a 0xcec1bf82dd12ae))))) (q (q (q (q (w 0x16420e811b0ca2 0x255c328839f068a 0x6d608d829f00b2 0x128c1e68a7707dd) (w 0x94432285a109ae 0xb5c16a81e10af2 0xdfe3d8829104a2 0x12fc3a081530ef1)) (q (w 0x261444c83df07b2 0x1ec4239829109d2 0xdfc3d780bd0ebe 0x6d419382a7068e) (w 0x46c20e81290616 0x1644ab8921019a 0x76404a43e78ca2 0xf9c3cf43ef8aea))) (q (q (w 0xa7c328837f07de 0x255c18581290236 0xa9c1a3841d064e 0x6d406680591242) (w 0xc2e0f082d4853f 0xa7e18e829f0f49 0xc521bfca7707bd 0x12fc2d0877d02a6)) (q (w 0x170c44c83df079a 0x19442748a5d0fde 0xa44094811b12ae 0xa9c1a3841d064e) (w 0x1fc43f284731242 0x16414f8763019a 0xf7a08dc1b5017a 0x25425983158b82)))) (q (q (q (w 0x1f94239811b0c76 0xc9c14881290ca2 0x24841538347083a 0xa7c3b180cd0fe2) (w 0x2560da80bd00b2 0x33623984bf07bd 0xa9c1a3856d0129 0x1644908095836a)) (q (w 0x11a41b3894e80b3 0xfdc0d189b28237 0x13e42c0868c836b 0x21b42e18870853f) (w 0x170c24a434790de 0x2c006862711de 0x59a1f3c347000e 0x13e4003800b001a))) (q (q (w 0x107612184f087df 0x8ca251c21d073d 0x170c43944f38846 0x604207452d90ee) (w 0xcec166833b040a 0x1dfa2bac1750446 0x1e8a2bdc7790636 0x21f425a826d1196)) (q (w 0x238411184df0c22 0xa741a6870d0676 0x14dc3d8858f08b6 0x1d7c3a086eb07c6) (w 0xc64094831f1242 0xec40a8815300b2 0xd3648f80191182 0x15dc04280690ff5)))))) (q (q (q (q (q (w 0x1d1c1f1858f0e1e 0x54c1d8834d0636 0x158c17381d70af6 0x6409481d103a6) (w 0x230402c8319123e 0x97411c41d385ba 0xb5c054840b05d2 0x135c07f860b0d22)) (q (w 0x12f43fe87ff0bca 0x11c423684b3096a 0x7445f84df08ca 0x1fe416e80190252) (w 0x140a0ebc3e31006 0x1c2c221423981fe 0xb6405986930d86 0x7242c089230d72))) (q (q (w 0xf8c16e81291242 0x1d940eb86e30cc6 0xec40a9874702a2 0xc640e9857b0032) (w 0x247c460831f00b2 0x1e8c1cb849083a7 0x83407680ff00be 0x7242c081c505b2)) (q (w 0x1b7437188eb0cc6 0xb74094892109be 0x74c18d874107c6 0x642bd83b102a6) (w 0x230402c8319123e 0x12d411c87a283af 0xec40e9831b03ae 0xb7448f89210af6)))) (q (q (q (w 0x1e8c18d87fe83a7 0x8e61ed853e83af 0xba63a087af0f3e 0x1d1c40582390ff5) (w 0xec211cc2e90636 0xc621a6c1d3097e 0x160446080590472 0x170c40642399242)) (q (w 0x26143d744bd9016 0x1fea25ec4bd0636 0xc6c2e6453f8cca 0x16418c89210a7e) (w 0x186425e453f9182 0x1676111833a897b 0x14408245a18576 0x1e7a2e6c6b905b2))) (q (q (w 0x201a2e7c7fb0636 0x17ca2e8c7ab0636 0x157c22145db8a3a 0x12f439d88068bcb) (w 0x187c1af880d0a3a 0x28b428d86df121e 0x248415f83970bca 0x25141e486e30cc6)) (q (w 0x6409486ed0dba 0xc641eb834d123e 0x193c1d888c100b2 0x17942c7820d0676) (w 0x2f403482bf072e 0xb7449081570e8e 0x25141eb81d3020e 0x1bb437186630dba))))) (q (q (q (q (w 0xd3448f80190252 0xec446080590632 0x16044ed42bf8636 0x182e11485e58392) (w 0x247c16e8921057e 0x182c3a042bf9182 0x230448f82dd1242 0x92c3d7460b857e)) (q (w 0x8fc27285eb0b56 0xb5435c8555038a 0x157c30e81c90b02 0x1b7438882dd1242) (w 0x247c00c81290dda 0x230402c8319069a 0xafe15f87a90762 0x83419d863f0389))) (q (q (w 0x55c05e82bf0b1e 0x1b8c331860b00fe 0x4a449083d70dda 0x16418c891f0032) (w 0x74c08382dd1182 0x229a0e9c3b1069a 0x74c2e742bf87c6 0xec452781d683a7)) (q (w 0x2cc53d80ed0202 0x9cc27b818309da 0xcac43e857b040a 0x4a417682eb05de) (w 0x230402c83190032 0xe5c2c081c90aaa 0x173c490891f0886 0x227c25281d68307)))) (q (q (q (w 0x19411c861b0cb2 0x92c27681910416 0xcdc29f85eb0166 0x8fc07680510452) (w 0xb5435c82d913b6 0xe5c27c85cf0306 0x7242c084430aaa 0x247c00c89210abe)) (q (w 0x27ac32b40b39182 0x74c00c81290762 0x163c38688e1123e 0x230402c83190166) (w 0x21f4350824b097a 0x87411183370a7e 0xc6400c820d0662 0x2cc0e988c100b2))) (q (q (w 0x60e48f82d51242 0x16418c83d70761 0x236c37641919182 0x15ec1d884bf0c4a) (w 0x6409489db05de 0x160405981d30632 0x247c46080591242 0xcac0c140b38b9e)) (q (w 0x247c00c88c10166 0x60e20585b88167 0x2ca0e9c40b14c9 0x2ce48f89210392) (w 0xbb417582350f09 0x1e120ebc33d0682 0x90c0c084bb043e 0x115a11cc28b051a)))))))) (q (q (q (q (q (q (q (w 0x118c2ae87a113e2 0x193c4d087b100a2 0xd3631f864108b6 0x63c25ec4ed0aa9) (w 0xd342bdc95d07e6 0xd3631f801d0f32 0x107404e818909d9 0x242c3d0460b84a2)) (q (w 0xa44ae84570c9e 0x186e320845b031a 0x17a40e6834d0c15 0x1ea430c863f0c36) (w 0x1e6412880bd12e6 0xd360598285003a 0xe7c4d081e50861 0x1ea430c860b0af6))) (q (q (w 0x1e640e680b304a2 0x15841a7457b803a 0xb2416e84530abe 0x11bc28e833b0f42) (w 0x26140d1846308d6 0x1eac32d81990f62 0x190c2c0857f12ba 0x1ea430c80030af6)) (q (w 0x90c11f845b017a 0x743cc82510f5e 0x16141a680b3050a 0x14744ee41998ebe) (w 0xe7c3d88033041a 0x10743d5865b01d2 0x10140c9801b12ba 0xd340cc85e9031a)))) (q (q (q (w 0x16143d48619050a 0x1d7c05e897308b6 0x1e64059824304a2 0x1b3421d401b803a) (w 0x16b43d5871706ce 0x1e8c26c83fd113e 0x8cc4cd842d0fb6 0x743cc86110b82)) (q (w 0x6663d087af0f3e 0x134371866300bd 0x81410584df041a 0x193c3cd895d028e) (w 0x118c3d881990c7e 0x31c2f487a1039a 0x6c14680b5018a 0x186411f82510486))) (q (q (w 0x2f4059897308b6 0x1e7c1eb801d0f32 0x299a00dc7a50ebe 0x6040c7835102d2) (w 0x219c4ae83cf0612 0x186431f864f0ab2 0xfdc32d434d8166 0x227c0d482750b02)) (q (w 0xd3402986110c8a 0xb6c081805109b2 0x118c0e687b105aa 0x198406287a10bd2) (w 0x25cc00d828b0512 0x1ea4059861908b6 0x1d7c2c28107017a 0x6e00e87990f4a))))) (q (q (q (q (w 0x51c3a081d70f35 0x1e6405687230252 0x75c3a0434f803a 0x1eba0a2c129028a) (w 0x11ae1f883fd0b7a 0x5160a381450f35 0x5c0008671017d 0x10d4246803d01e2)) (q (w 0x23ac47d83e1118a 0x412000c4dd0dba 0x25cc4bc82dd125e 0x11ac3d785c1015a) (w 0x122c00083f107fa 0x41c3c8879d04f6 0x19843d0801d0f32 0x243c059875f017a))) (q (q (w 0xa1a00bc4dd0dbe 0x554062823d030e 0x40419e833b01ea 0x1e6c0e481c3009e) (w 0xb7417182d505ae 0x743cc80bd0166 0x16f420087ae807b 0x1e443ce83f10836)) (q (w 0xe446285c10f4e 0x10e42f4836106d2 0xa2c05a80c50f3e 0xd3c230856112e6) (w 0x23ec00b87a3007a 0x16140a284dd0dba 0x19843d0801d0f32 0xf6059875f017a)))) (q (q (q (w 0xd5c3cd864f0bad 0x1b641e7814708d6 0x1e8c4338559002e 0xb6c076810300a2) (w 0x3142f481cd125e 0x18fc4b9828b016a 0x186433087a1007a 0x1d7c2c280bd0166)) (q (w 0x148a00bc01d0f32 0xedc447403d874a 0x1164146845313e2 0xff43d080bf818e) (w 0x1ea41f8803d0f46 0x24a078c1cd0f5e 0x1b3423c871d113a 0x136c38b871107ae))) (q (q (w 0x1ec44c2815d0b5a 0x40a3879b0c9e 0x1e443ce827b0c32 0x9443d7823f0f4e) (w 0x743cc80b3002e 0x115c4f880d68003 0x2fc1468415083e 0x122c00087a1018e)) (q (w 0x3c40e6824f0f52 0x190431f86190b0a 0x1d7c05e801704a2 0x6059801d0f32) (w 0xb644338a170ab1 0x1e8c08183a50fa6 0x161430c81cd0002 0x18fc320801d0f32)))))) (q (q (q (q (q (w 0x24e0ae87b08003 0x25741eb864f09b6 0x314146818d0f3e 0x1e443ce80010bd2) (w 0x93c3af80bd0f4e 0x2cc00b82510f5e 0x196a000c01d0f32 0x2fe062828d0326)) (q (w 0x186432d857f0af5 0x1e6412182510f52 0x27ea06bc0b3003a 0xf40cc86430dea) (w 0x1e8c1f883a50fb6 0x31c3d08a89118a 0x73406b828d016a 0x23ec3d880bf0bd2))) (q (q (w 0x51426e86dd02ba 0x90c12787af0002 0x6c00b823f04a2 0x1e6405986190b0a) (w 0x1e443ce87a9003a 0x1d7c05e87a50f4e 0x5e02684428003 0x15f412183c1040e)) (q (w 0x1e6402c895d038e 0x1e8a00dc0b3003a 0x231416d846b0206 0x198414587a1016a) (w 0x2b42af85c10036 0x51c05e80b308c2 0x25740e3879b05c6 0x6e00e879900b2)))) (q (q (q (w 0x1cb444082e10a0d 0x146c30885c10c46 0x118c02987ab0f62 0xa243d0817f031e) (w 0x1644ae80bd0cc2 0x26a029c0b308b6 0x3a4072803506a6 0x12ec142818102b6)) (q (w 0x14c12183c1021e 0x240e3801b08b6 0x743cc80b30006 0xb8c3d28107017a) (w 0x1644ae857d0f36 0x25cc45c85e88037 0xb6c0288442806b 0x157c4c287af04a2))) (q (q (w 0x71c30c8461015a 0x2cc3af80bd006a 0xf5205fc01d0f32 0xa3411c818102b6) (w 0x116c23187a1018e 0x190432687b1017e 0x15f44b980350036 0x1e6c4ae814705c6)) (q (w 0x41c00087ad00b2 0x1e9400e87990166 0x1bb2000c75f017a 0x17dc1eb80bf9292) (w 0x6bc03287a10f5a 0x82c063879f0782 0x10740c0828d040a 0xb6c16c824305ee))))) (q (q (q (q (w 0x3ec05e87a90c7e 0x35e00e8799038e 0x1b7c3d8890f0435 0x1e7c3d086ed08c6) (w 0x116c05e828d018e 0xbdc49140f18166 0xa2c10dc41d0333 0x1eb40788181111a)) (q (w 0x71c07d80bd0f52 0x2cc06b801d0f32 0x43c0c0821a81e3 0x3c402982430782) (w 0x743cc81c70f52 0x248a029c0b301ae 0x743cc805305ba 0x15f4116820680a7))) (q (q (w 0x1604276839081af 0x1cc30180d71452 0x14c09480e7089a 0x1e940598619038e) (w 0x743cc80fb0ebe 0x39a029c0010ef2 0x2cc029895d02a2 0x43bc875f0f4a)) (q (w 0x1e64177892280a7 0x180c27640e7803a 0x16041c8804d01e3 0x14dc2af84431452) (w 0x18643a0844d0432 0x71c3cd87a50166 0x1eb400e879912ba 0xb6417b841c8437)))) (q (q (q (w 0x1ea4021823985b6 0x10e0e380fb0012 0x9ee179824305a5 0x43c143c1810471) (w 0x9ec3d4821b0782 0x1e6407d895d038e 0x10a10dc0b3003a 0x39c4ae821b029e)) (q (w 0x1e64059861900a6 0x1de43af80bd003a 0x7445d40438002 0x1e6401a80b280a7) (w 0x10c3af80bd003a 0x7940ed84bc806b 0xa3420e82510326 0x17a406284050516))) (q (q (w 0x280c19c863f12e6 0xd44ae82ef02a2 0x2f400087790086 0x743cc80b30ebe) (w 0x28c42ad40358f52 0x283c1cb80438ab2 0xb6407680ff0f46 0x23ac331858f0abe)) (q (w 0x52426f86dd0dc6 0x1eb43ca821307c6 0x1e644ae82ef00b2 0x8d420e40e7803a) (w 0x54c19c821b845e 0x1ea417780e70e82 0x1e64059825112ba 0x57426e42e3803a))))))) (q (q (q (q (q (q (w 0xcec3d8829d06c3 0x1e443ce80b313b2 0x1643d6831f0f4e 0x23ec1b2843886d3) (w 0xfd42e586dd0b6e 0x23141a784dd08c2 0x1e8432787ab08ca 0x2d406580eb0a62)) (q (w 0x61c016828d036e 0xb74176841d0336 0x1ea430c821b06d2 0x1eb406a87910f3a) (w 0x2cc12887af00b2 0x1de40a0801d0f32 0x1ec2016c0350f4a 0xd0416e864f14e2))) (q (q (w 0x272c3d841b78672 0xb741968a710c46 0xa74327809286d3 0x146c0db8369067a) (w 0x1b7c331890f0b22 0x14ec10983e30dc6 0x1de4016874102ae 0x1e9c3c8879d05c6)) (q (w 0x1e5401a80d50f4a 0x257402c87ad063e 0x1e6405982510f5e 0x1b240f6402d803a) (w 0x1c7c10d8061121e 0x39c23985f50e82 0x1ec44c28123083a 0xa4415582a7087e)))) (q (q (q (w 0x186412887af005a 0x1ea400e87990166 0xb64ae80350f4a 0x1c15381870511) (w 0x2cc16a82eb05da 0x17a43d4801d0f32 0xb64ae85e9005a 0x1e64030c2ef1235)) (q (w 0x10a049c95d003a 0x163c2af82d900a2 0x14ec1f186e30cc6 0x2cc128821b0e82) (w 0x1eb43d4801d0f32 0x1e6416a820d00b2 0x24c3bc895d003a 0xda2073c7a5005a))) (q (q (w 0x14ec3d786df121e 0x68c0d787411366 0xc94195878503ae 0x39c17582ed065a) (w 0x1e6405980930ef2 0x1643d687a5003a 0x11da049c02d12ba 0x198c4bb80ad023a)) (q (w 0x18cc371829d0f62 0x55c29d82130682 0x3543c8879d0e82 0x1643d6831f0f2a) (w 0xd43d287790282 0x1e14153819b05ba 0x743cc82ed05d6 0x28a2073c0b312ba))))) (q (q (q (q (w 0x26143d7855900a2 0x193c23080ad0abe 0x2cc30c863f053a 0x6de18f801d0f32) (w 0x4c0f984e50d59 0x149408e82510b76 0x11dc44086630f5e 0x1b74371815d0b82)) (q (w 0x2cc23984dd015a 0x1e543d387910f3a 0x1e140cd814105ba 0x1643d682ed05d6) (w 0x4e00e879912ba 0x33c2ad83a313ed 0x14c44d9828d09da 0xc308860f0352))) (q (q (w 0x179c02d810a823b 0x16dc35385930156 0x188c238846d0e72 0x1ec408e85c1069e) (w 0x157c2b085630026 0x1e9c3c8879d0f52 0x66c01c80590f5a 0xbb41758785054e)) (q (w 0x6dc059801d0f32 0x3544ae814105ba 0x1cdc47083728073 0x39c03f80390c4a) (w 0x257402c87ad05ba 0x1de40a08093005a 0xb5201cc0350f4a 0x5743d7805b84a2)))) (q (q (q (w 0x27643d8847309ba 0x2cc3bc81410072 0x1e443ce801d0f32 0x1eb401a87a50f4e) (w 0x184049895d00b2 0x257400e8799005a 0xe607b82d2805b 0x1fe00e86b90f31)) (q (w 0xa2c049c09f05b5 0xbb43c282a70157 0xb4127807f05d6 0x257400e87990166) (w 0x16f4327865a805b 0x2b400985c10f62 0x6243d0846508c2 0xa2c14480c90146))) (q (q (w 0x1de43c28141054e 0xb7417782eb05da 0x257402c87a90c32 0x743cc80b3049e) (w 0x10fc239837e8027 0xa2c14882ab0f62 0x1de40a080b30c32 0xb5c07b80a7013e)) (q (w 0x2cc12780350f4a 0x1e94009801d0f32 0x1e12009c95d006a 0x1fe15082a70386) (w 0x39e00e87990166 0x28e414481930bd1 0xce410d8235039a 0x1d043bc82ef01ce)))))) (q (q (q (q (q (w 0x2cc09481490282 0x25743d4801d0f32 0x28e40c9828881cf 0x14643d5410b883a) (w 0x26142d5889d09ca 0xa343d7823f004e 0x42c0c389b30512 0x18640e681c30bd2)) (q (w 0x1ea400e87990166 0x1ec431f80590f5a 0x1c44442895d0c9e 0xa7426e86dd0dc2) (w 0x39c4ae831f01aa 0x64c51b8a7c8217 0x22742f887ab0a36 0x26cc012828a823b))) (q (q (w 0x107414541b784a2 0x1e7a0ebc025030e 0x29f41f187ab0736 0x8d40d784650e82) (w 0x9c065833b0f42 0xa34166841d016a 0x70c2f481d70512 0x1e64059810b039a)) (q (w 0x4c07387a9003a 0x1643d68035005a 0xb403f87a512ba 0x743cc80b312ba) (w 0xb60c685e88027 0x1e7c1eb865d0dd9 0x130c276860300ca 0xfcc2218555072e)))) (q (q (q (w 0x160434b86990f0a 0x743cc80b30392 0x17a203fc0130f4a 0x269c301801f009a) (w 0x15541cb84c309da 0x1e640e483f30886 0x194a073c581003a 0x11042258645069a)) (q (w 0x17a427680510b7a 0x6340c780cf05e6 0xa2414582d505b6 0x1e1420e896f1412) (w 0x27401a80d50f52 0x1e640e480b301ce 0x18640098581003a 0xd7c1f180be806b))) (q (q (w 0x19428b87410f3e 0x82c27681af044a 0xd40c089b3040a 0x7242c080e7013a) (w 0x743cc80b30c32 0x1fc2c280130f4a 0x1fe32785a0806b 0x1e1420e82a50511)) (q (w 0xe5c22140bf8f52 0x82c0f28065078e 0x3562c181bb040a 0x42e02c872f0f59) (w 0x168c30782a50781 0x1cbc3d6864d0a52 0xf34085895d0b06 0x145c011839c8217))))) (q (q (q (q (w 0x63c2c181bb0c06 0x150c45880d483db 0x87c3a0820d0216 0x6ec0c78583040a) (w 0x3563cf801d0f32 0x78c3d681ed0a36 0x160c0c782050782 0xabc15287850376)) (q (w 0x1552085c01d0f32 0xde43d142e38376 0x156427287a1094a 0x227c2bf8555088a) (w 0x1614190845b016a 0xb640f281af071e 0x76c00e879903c6 0x1641e0895c869b))) (q (q (w 0x1eb41a687ae86d3 0x26cc0d780bf06d2 0x743cc8243047e 0xcec1448611051a) (w 0x257417682ab0c9e 0xb8a1a6c01d0f32 0x16c27683738b02 0x1e640dd81e303ca)) (q (w 0x17a206ac0d5003a 0x35427143798092 0x1e6428d834d0376 0x12f206ac7ad003a) (w 0x23044ae81bb00b6 0x794280801d0f32 0x25742f2895d0b02 0x25721a6c01d0f32)))) (q (q (q (w 0x254428f437f8b02 0xf241e3835f072e 0x25140e4809900ca 0x8341ed858f0e06) (w 0x6044d981af06fe 0x743cc88c10356 0x157c4ae82270f5a 0x7244ae439d8f3e)) (q (w 0x100600e879907c3 0x1056153869912b9 0xfc3d184030ca9 0xb943bc805d01fe) (w 0x245c35385e70cbe 0x7d41d7850706f6 0x106410981f303e2 0x187c107858d0b16))) (q (q (w 0x1c4448786630b5a 0x1c7c39287271102 0x50c2f980110e3a 0x1443d989850bd2) (w 0x15742af8571072e 0x140428e84ed0aaa 0x1e643d387910f3a 0x1ebc0e887b1003a)) (q (w 0x192c29e401181da 0xfcc0088794807f 0x139428985550f56 0x17d438e87110b56) (w 0x9fc01f898503d6 0xb5416c86b9047e 0x1643d680bd0522 0x16c3d782ab0f62))))))))) (q (q (q (q (q (q (q (w 0x1e64150878505da 0xa843c281c3003a 0x26c2008c01d0f32 0x17622984590706) (w 0xbb40e1805b007d 0x1e6415087850556 0x3fc3bc4143803a 0x116c3d284bf01a2)) (q (w 0x1eb405e801d0f32 0x7da068c7b300b2 0x34422987a10e5e 0x1c4447085ad07e2) (w 0x14742f9871d0e4e 0x15fc3ca87ab0f3e 0x1643d682910b02 0x8fc4eb86430f62))) (q (q (w 0x1ebc4c282d50502 0x743cc82ed00b6 0x160400940d18556 0x1222068c0d10f66) (w 0x12fc3d241d18706 0x7ce0a9877903e3 0x440a181c301a1 0x743cc82a10f0a)) (q (w 0x13b2068c37f0023 0x219c2aa83970986 0x78c102818f03d2 0x1e1400e87990376) (w 0x344008895d04de 0x7b4300810a8287 0xb8a085c01d0f32 0x42c2768a2b03ca)))) (q (q (q (w 0x5dc0dd82c300b6 0x257405e801d0f32 0x3460a180d10022 0x257400e88ab0f31) (w 0x7b62348a888217 0x50c068841d0215 0x4400e87990f52 0x34617c87848023)) (q (w 0x6ac0d284010409 0x160400882a712ba 0x4600882a712ba 0xec2085c5811455) (w 0x17442e781911416 0xc6414882050b06 0xcc4094892101a6 0x1ec40e488c10032))) (q (q (w 0x1e6449080bd0ebe 0x42a0a1c011003a 0x50c15d810b856a 0x6419383311242) (w 0x743cc80111182 0xcc408589208287 0x444608019064e 0x50c0d2801d0f32)) (q (w 0x42c53f82c08217 0x444908143034a 0x4600e8799017a 0x1732085c0531241) (w 0x14fc2c74143893e 0x34c18c87150cc6 0x69610688c11242 0xec429b85ef06e1))))) (q (q (q (q (w 0x157427281a50b56 0x4342c087af0286 0x8fc125855f0966 0xb6416a86370c72) (w 0xc643d8810b1412 0x192c00c812901a6 0xdb443e820d05e2 0x117c11487410446)) (q (w 0x743cc80b30f66 0x42e49088c10022 0x157c25982bf0761 0x1d0408584671442) (w 0x834114822310fa 0x4a43d9845f06da 0x6405980d30632 0x743cc88c11242))) (q (q (w 0x109c30840d38022 0x10a085c6470bc2 0x13241ae8143077e 0x1e6416c805b0f52) (w 0x44069810b003a 0x41c0a18042834b 0x1e64069805b05b2 0x52c50841f5803a)) (q (w 0x1e8c19e83fd0f36 0x7d43bc84c7021a 0x183c3d0875f0c5a 0x116c1c7847b0906) (w 0x16c3d786470022 0x1e6416c80ed01a6 0x7de0d284b3003a 0x43419e837312b9)))) (q (q (q (w 0x83e008801d0f32 0x107410781f50ef1 0x185430885350c5a 0x191c3d484ed03ee) (w 0x1e6416c82d500b6 0x69400880d3003a 0x7de10d815683eb 0x257419e89d9021a)) (q (w 0x18541c1848312a2 0x1ea40d281f50a5e 0xb5432380d30022 0x1e9400e879905b2) (w 0x14d42b8841c834b 0x1ea430a856f06ba 0x178416a80d30022 0x1e640d2863b0c72))) (q (q (w 0x15720fac647003a 0x25742c08645094a 0x83e00e879905b2 0x83c19e81f713b1) (w 0x120c3d086070f46 0x1ebc16a87a908f6 0xb6407680d300b6 0x44323814508b6)) (q (w 0x27f400e87990ef2 0x18ec31c85e10f52 0x16c2768647034a 0x7d400e879901a6) (w 0x8439041f58f4a 0x794046834c8043 0xd7430a8535083a 0xb5431d87ab0ade)))))) (q (q (q (q (q (w 0x69431c85e10f52 0x34c323801d0f32 0x2a142d6408d8022 0x27dc3d083fd12ca) (w 0x1ebc3d4808d08b6 0x7d41ee87a30ade 0x18ec31c85c10f56 0xb5411f8647034a)) (q (w 0x34c00e879900b6 0x25dc3a0408d8f3e 0x27643d681290436 0x25743ca8059067a) (w 0x116c1c187a512a2 0x1ea41ae852f0c2a 0x34c008801d0f32 0x17842af808d0ade))) (q (q (w 0xb540d286390c76 0x236323801d0f32 0x6040d2c1af09c5 0xbd417c87850dae) (w 0x34c00e8799011a 0x7400b879883eb 0xa3405085e90132 0x1e1436b81810512)) (q (w 0x743cc82f505f2 0x440fa860f0c5e 0x5e046864701a6 0x1e640fac0210131) (w 0x5c00880d3003a 0xbe436b87850302 0x743cc808d05ea 0x4e4535401781a6)))) (q (q (q (w 0xf5c02f80730e1a 0xc1c105820d009a 0x17a400e87990f3e 0x1eb43cd895d0f4a) (w 0x183c31f864d0c9e 0x26cc144824303aa 0x34c008801d0f32 0x1de202fc45b002e)) (q (w 0x1e9400984bf00c2 0x1864ae801d0f32 0x17a400b808d8f66 0x94412182328273) (w 0xb6c024899883ef 0x1e1402d8581041f 0x5c21481f703aa 0x282400e879901a6))) (q (q (w 0x4e40c085e90c1e 0x1e6400880d300be 0x50401a42bf803a 0x3ec3bc825f0002) (w 0x743cc82db0206 0x1eb43d280170f66 0x39c20e40018c9a 0x60415f800105c7)) (q (w 0x1ea42f4805f0272 0x34c008801d0f32 0x17e0c6820a8003 0xafe31f864f12ba) (w 0x7dc0bb81d70511 0xafc307842903aa 0x1ea400081b70042 0x34c008801d0f32))))) (q (q (q (q (w 0x1644ae4001802e 0xafe0c681930b32 0x1de43d284bf0025 0x1e140d7833b05de) (w 0x90c4ae805901aa 0x17fc30282bf0512 0x743cc80d30022 0x80c1b486b485cb)) (q (w 0xa2412182e50c06 0x743cc8021057e 0x5c3d980d30022 0x4302838f0bfe) (w 0x43e1e0810e857f 0x6961c781a50641 0x3540d285310f09 0x90c00085ff021e))) (q (q (w 0x1e6406980110512 0x5c3d98061003a 0x4e206ac2bf0bd2 0xb8c1454139857e) (w 0x4400e87990f52 0x39c3c241a581a6 0x9ea172c0d30022 0x6c223427b81f6)) (q (w 0xb9413d8779097e 0x1ecc00e87990f4a 0xecc0d2857d002e 0x6a409c85ff0022) (w 0x430282bf0bd2 0xb92000c0d501a6 0x184400e87991412 0x6e00880010c9a)))) (q (q (q (w 0x840c685810415 0xb5206ac0d30022 0x78c1834139841e 0x34c00880e6834b) (w 0x1441e78558841f 0x184c19082db06a2 0x1ea420e80170022 0x282400e879901a6)) (q (w 0x83c3c280bf031e 0x6c06a85e90b02 0x4069801d0f32 0xd5c1e782e88037) (w 0x89430985c10466 0x82c1028065035e 0x26cc0b88001002e 0xa2411f801d0f32))) (q (q (w 0x60408787ad0022 0x160400d817301a6 0x1e8c25c80128037 0x190c04e40d58956) (w 0x105c211877901aa 0x8cc27682cf05de 0x6bc4d9828913b2 0x5cc0b88a470352)) (q (w 0x1ecc008801d0f32 0x1f402c864f002e 0x34c00d895d0212 0x1842f440d58002) (w 0x5c3d9802700c3 0xff4249420f8036 0x32c23c87a30f42 0x17a438b8397094a))))))) (q (q (q (q (q (q (w 0x139421885ab0ab2 0x275c076820f0a32 0x26cc3d7828d0b82 0x193c1cf81e5047e) (w 0x7dc1a98321017e 0x5c03e80110512 0x34c084801d0f32 0x6c4ae80590002)) (q (w 0x2574327864501aa 0x142c2aa40bf8036 0xbb40f2805b0cb6 0x2fc4b78785073e) (w 0x4400e87990f52 0x34c084864f002e 0x6c4ae80590002 0x15fc19040bf81aa))) (q (q (w 0x1e1449581f706a6 0x42406a80bf12de 0x257402c807d0c9e 0x743cc80010036) (w 0x600b80d30022 0xbac32d81890f09 0x1e643d4805905da 0x5e0698011003a)) (q (w 0x1e64000824f0155 0x60698011003a 0x6e25c86d114e1 0x2fe3d982f501a1) (w 0x34c12780110155 0xb52055c01d0f32 0xff400d40d1849e 0x3ec016895c8037)))) (q (q (q (w 0x34c00e879905de 0x35600f8378805b 0x942f486d70119 0x4406982890516) (w 0x157c334420f8156 0x16f41f88443091e 0xa6c09f83228467 0x1ce4330869b0ebe)) (q (w 0x1ebc00d8a710f42 0xbac504879b0466 0x4e44bd8785041a 0x43d884b90b02) (w 0xb43bc80ed05ba 0x17a408187a300a2 0xb6c055828b004a 0x83c0c0801d0f32))) (q (q (w 0x2fc00880d30512 0x1e64144820f0302 0x6e0698011003a 0x1d02016c5810ab9) (w 0x83410c820300e6 0x83e2c0898a817f 0x743cc82198132 0x8ce27680d30302)) (q (w 0x2ac11981f50bd1 0x604008801d0f32 0x157c4e641f581a6 0xd7c1ed84430792) (w 0x17a44a88741009a 0x8340d782250f3e 0x180c27b8065003e 0x743cc828d03ea))))) (q (q (q (q (w 0x34c0c080ab0022 0x10740c0810f0f5a 0x90c12887a905f2 0x743cc801b01a6) (w 0xd0409480ea83eb 0x17ac102863f051a 0x400887a90612 0x90c12882dd0156)) (q (w 0x8ce00e879901a6 0xf6c350855f0085 0x2fc02680730e82 0x842f440bf8f3e) (w 0xbbc05fc79b017e 0xb7400881710466 0x1ebc0fa89850f66 0x43c3d6800104a2))) (q (q (w 0x1e64069801b0486 0x2fa119c0ab003a 0x1ea4119841d05da 0x1ecc16e80ab0022) (w 0x9443d781f5130a 0x90c08787ad0002 0x743cc80d30036 0x2fe00e87990132)) (q (w 0x1ea405f818105c5 0x34c00d80ab0022 0x18205fc01d0f32 0x1ecc05580d3030e) (w 0x1e940a280ea80c3 0x13b404e863f051a 0x34c008801d0f32 0x1de4000895d00b2)))) (q (q (q (w 0x1cb40f88a7081d7 0xe4427285ab0e22 0x743cc80eb0afe 0x1ecc4ae80590f62) (w 0x1de400087af130a 0xbbc176841d00c2 0xb3c05f895d0dae 0x1ea400d823f04a2)) (q (w 0xb74069801d0f32 0x744b687988037 0x712030c01b01a6 0x15f403080bf8782) (w 0x14743d6805912ba 0x1e6400d80010f62 0x6c05f40eb803a 0x25742be801d0f32))) (q (q (w 0x743cc896d00b2 0xb5205fc01b01a6 0x51600e87990036 0x1e8414680c703d5) (w 0x1c1c442889d029a 0x10742af81a30b1a 0x192c01f820d1116 0x1ec400887a908be)) (q (w 0x34c00d805b0002 0x514030801d0f32 0x1e6c07580bf0f5a 0xd7c39783c8838b) (w 0x190c228879f00ce 0x7d630b809c83e3 0x7d40a681f10f41 0x1ea410d85eb0f2a)))))) (q (q (q (q (q (w 0x1ec4069801d0f32 0x116c3d680ab0002 0xa7401987a483e3 0xfc40f8833b0672) (w 0x238444285ad113a 0x1c3438389450e22 0x43d880110e06 0x16c28084ed0f5e)) (q (w 0x743cc80d30036 0x1eb40a2823f00c2 0x7143d9879b017e 0x163410987408067) (w 0x4c2af879503e6 0xce431f855512f6 0xb6405580110676 0x4e00d801d0f32))) (q (q (w 0x1d04030c3db0f3d 0x4c106821b0b22 0x1e6c0e287b30066 0x16c28084ed0f52) (w 0x743cc80d30036 0x3ac05f87ad028a 0x8941ce87408027 0x160420e855512f6)) (q (w 0x34c00887a901ce 0x743cc82d90156 0xc7c019c95d0036 0x140427681450026) (w 0x1e64069801b00b6 0x3544d34013803a 0x2ac06980110c06 0x8343978888817f)))) (q (q (q (w 0x11a419d879f0be2 0x14643af851b0c7e 0x9c06287a10a2a 0x440c9828d0196) (w 0x1eac00d80010f62 0x23206ac0d30026 0x4400e879908be 0x90c144408d92ba)) (q (w 0x1644ae818f021e 0x34c008801d0f32 0x35402885e881cf 0x25742bf80ab0aba) (w 0x39c3d682d9017e 0x1eac00d801d0f32 0x7ac08e40d58026 0x3ae0698011018a))) (q (q (w 0x86c3a080610b1d 0x743cc87a9041a 0x10c42af808d01a6 0xb6405f895d0afe) (w 0x13942d587150cc6 0x34c02d87af01aa 0x39c3d682d5047e 0x1e6400d80130f56)) (q (w 0x3ac1464061803a 0x1c7403085e90326 0x35427285ab0e22 0x39c3d682d5047e) (w 0x1ec400880130f56 0x16c3d780ab0002 0x743cc80d30036 0x1e9435f87a08027))))) (q (q (q (w 0x29f424c844f0f46 0x15742768645051a 0x4a407687b10022 0x18e408681430966) (w 0x4c4c282d90b82 0x34c00d805b0f5e 0x18600e87990002 0x15c1d6837d11e1)) (q (w 0x21404383c9078e 0x1c3c3818577128a 0x19c14a872f0b1a 0x1842bf87ab0f3e) (w 0x1de40cd81a3035e 0x4a42af810d083a 0x18e43ca8741007e 0x17ac10d833d0c6e))) (q (w 0x1ea422f864b041a 0x443d387910f3a 0x17142e385c10156 0xb5412182d90f62) (w 0x16c3d78013130a 0x1e64069801b0002 0x1803a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,106114281512990),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,1515550),(10,9445868004799736561710),(11,633901471628318948319095480350),(12,12550848672),(13,12684967966),(14,59),(16,101167351849095),(22,124258371362986),(23,1017933375103950986),(25,1017919080915877918),(26,5387012281605191630878),(28,6936818042713054355603),(29,589315076039844344524541403274),(30,999919527893885067),(33,133056746307754),(41,11745452062),(44,1974465),(45,1094478076094898346),(46,68916963067816319242567830),(47,8781474434036232470663),(49,1067447679351627914),(53,279805581965369832402776670225),(54,132506319167658),(55,116009685147786),(56,12322888959833724805134),(61,11678122127),(62,1121530462130938039),(63,1121502422705234089),(64,77682376312851226212778126),(65,1094505015002120238),(68,9187564022332975931565),(73,842270998262898835),(74,16174817463),(76,102816082608270),(77,116560246309013),(78,9298240007917234651306),(85,11409711134),(86,37783211944479808718897181),(87,4827778040735130712100415426609286),(89,1491069),(92,16308920494),(93,842273746773524627),(94,1515673),(95,1040427732599791646),(97,101167352135815),(102,309521584107469916310260129817),(104,846779546565165203),(105,1490974),(107,1085463728873414798),(109,33615931619901783123973475719641144025665392410658),(112,846779546028163211),(113,1071980969685639343),(117,113644598568537880641019934),(120,8929246549407895470222),(121,1116991675178483832),(122,95667310641286),(124,707150362641645626),(126,1040432130981740683),(132,1121523865061171383),(133,1139547609755197624),(140,139104396050608),(141,299612925378793142669138927638),(144,75264598406563314047271062),(145,869298643206905886),(156,71937986151090955817926795),(161,66800641758581733673107611),(166,66526426882078),(174,480499473734255572127530993747382554083357),(175,77380587606845628618318001),(176,91819019944070),(177,94018043199622),(178,98416089710726),(179,124804368777350),(180,134702725243055),(181,92918531571846),(182,95117554827398),(183,99515601338502),(190,133602609111123),(193,1099011914909573335),(197,9482747978299311702166),(200,12214476879),(202,1153047411036987479),(203,136353804386393),(204,102815948316811),(206,633883637721711132721687035950),(207,9150404751430072582169),(210,8781501455634198216843),(218,73450729886136926427553966),(219,1094477526137757831),(220,599232499111751435999570624679),(231,837765199746654346),(232,1117012018828206232),(233,8966117539351138852999),(234,1135041812513890484),(235,68915671629080378624761991),(236,77380403143911792570761396),(245,83571004612638),(246,103367622207080622914215958),(250,9298240007917234692266),(251,9298262511619103187123),(263,124256559161483),(264,9445602261084432310432),(266,1071953480082710663),(268,1017916331868340363),(269,68915893003520062491336849),(284,68915671624569631903293594),(285,1135043461982863540),(288,1783487032405360684),(292,67404403669590202182320266),(294,1089987120784113843),(299,837769598330101906),(300,1103483076057931942),(301,9298276039463032750258),(303,138553096110173),(304,7505127921030311341810215338016883),(305,29319808829433623911571482),(306,1139547611231781084),(313,129754184671371),(317,6899906541816393212043),(318,102816284008602),(323,564557181948496943650100715674),(329,1116976274834137143),(330,73751596268429292434415646),(331,12987588770973440737312),(335,68613661539609205741576364),(347,8781695141208057888968),(350,1121502422637977753),(355,2535600816102142132265419658395682),(356,37783212016548400826384464),(357,633901471628318969761451409588),(367,1071953480082636939),(368,56630687883294),(387,1071953480082833547),(389,1067456478330634413),(390,12987070831177165439005),(393,1071953480082661515),(394,74051171000361621958098976),(396,16107618416),(400,1080992019110232232),(417,17181687983),(418,98967724851368),(419,1135043461781430389),(420,136355885244595),(421,1153060609203863725),(423,5192752458252496592951467925815325),(432,1393961290683698279873004679899624454106644509),(433,36574286124867378299011097),(436,132503232192542),(437,136355885326525),(438,1139516820946280621),(452,1139543212178481356),(453,1153054011597332656),(456,76171182144857987270131866),(457,1071984816164249742),(460,1117024664621220008),(461,255044967790932805512935505942),(463,9445602263284059603117),(468,8929061902373466046630),(472,1491040),(473,633900564749477784462659281063),(475,130857051988138),(476,9445777918512933830745),(478,6936818041062713122950),(482,140752992321711),(485,9298158927726081425501),(487,1135039063399170220),(488,896308694488260742),(489,96218408665227),(490,36890458415875637913166207553096564880),(494,1139531114798727325),(495,36574286124867380446691360),(496,12886433963),(498,1094495120404332698),(499,76171477310752275358351477),(501,114912589840528),(502,16107839632),(503,124806650757288),(507,73450729886136926427529384),(509,8855234388183685062800),(511,17181843678),(512,12886302750),(514,100616656593031),(519,589328374592853540312551121064),(520,119861331779735),(522,1071958428422062249),(523,134706416558269),(526,8412557571359201657000),(533,846779546229465235),(535,1094495120471548102),(545,129755929600175),(550,12886081569),(558,76171477315281164759933111),(559,1139516821147680944),(560,37782916796574629366071325),(570,134702725243019),(571,2535600817311215543840439949131810),(574,1139540462862344379),(575,9445849990953465929901),(576,108207863961089854363459622),(578,9334921798841600958624),(586,8929034874177625145458),(589,633900564749477784462659281046),(590,864790096045736000),(592,1139547611231781052),(593,9445602263284059594925),(595,1139540461050355805),(606,1090001967546941610),(612,1139536064882999453),(616,138553297944732),(617,12987016787981636993041),(627,69823878667341090608521391),(628,16912859260),(630,16242229475),(632,1026919683100868776),(633,1135041812513841332),(635,1040428282691272873),(641,103366643802266),(644,29319698112943135964528654),(646,9335169526511208620205),(649,74962256325246109491724454),(656,133606166700245),(659,13872514559911175979096),(661,1085473625686343855),(662,9298249016208954138736),(667,34156139337730741036646417),(668,8818512056613516525702),(669,12987016787981905403921),(670,9445872512800698884269),(673,13577312602188029493265),(674,13208413754460270772294),(677,9445872510600199184563),(683,103370020229765360360308758),(690,14647165183078376472610),(691,9445818439364976763049),(693,9298276039463033012434),(698,5192886176331098176993722128261289),(707,981904030141407383),(708,299615645461891783585207615510),(714,3579060207452397232153),(716,77380440032895240448180391),(717,9335137990867450216649),(718,9445602263833815408809),(719,1094478076094881962),(722,1134986279256858705),(724,8781442908837834277003),(727,1094504467327066330),(740,1071980970759241866),(742,8043694750228364476572),(743,1491022),(744,15436529766),(745,58035339234529919429312576),(749,13872496542763753201720),(751,837768498281513018),(754,103366643810479),(756,80273610948638),(757,68915892971992665942253714),(764,1080944184179867760),(765,702641815480746012),(769,1040432130981970062),(784,1044962119425318983),(787,1116972981198831736),(813,42540407648904716585547831252683751591),(816,968375087236792473),(817,3481969),(819,3547423),(821,9445602253386844151953),(823,77380144857958016494444720),(825,1035943925054292115),(826,309521584107469918509283385369),(827,2744607),(828,36574286156395326617550880),(829,65893393987040003142942866),(830,9445602255585867440273),(831,133605831188693),(832,133605831123122),(833,9445602263833748349104),(834,8228094636420488282251),(835,9445602261634590703773),(836,42540123643161972552212563801826230440),(837,1040432130981437511),(839,601707171482019217629267410998),(842,8486466149785069477952),(843,102816753819818),(844,1071958427885191337),(849,1071982620563947724),(850,810743601982406702),(852,1121529911972389045),(855,130857253486810),(856,15973785818),(857,71939498793112749145948328),(858,1080992019110232241),(859,7932924206094562181166),(860,103366643761299),(861,1878069771875614780),(866,1071986468854644940),(869,7121276478999942758446),(871,1067475718978773158),(873,6420115518126182506542),(874,1153054011731779760),(875,16980091054),(876,27808651554922487624187926),(877,9298240007917235052746),(883,1153027620095860785),(885,36574175493945280184918033),(886,12987016787981905813536),(887,1139544862318493884),(888,76473487157030168680571050),(891,623996742240588306150480822446),(893,9297942706013082640430),(894,702614870398582801),(895,5192910949640801699052377146253479),(896,633897842784563548950944284816),(900,1071953480082890918),(904,3383667),(905,12765709898993713274909),(908,279805582297415733729370046486),(909,9445602263833748152473),(917,851282596369686674),(921,102816753819802),(922,13577348635934797389872),(939,9298248963432396005392),(944,684627416971264024),(951,9150566928848098377817),(957,1139544311555875029),(962,98967590600734),(964,1135026963334570077),(969,1139544311555612853),(987,1040432681274646678),(989,134705611301043),(993,864771402066083904),(994,80273610948686),(995,963869287847886934),(996,68915893012521213693763723),(997,80273610948704),(999,133606166700233),(1000,37783211944482009621430304),(1002,1135006073687965820),(1004,9298023808193931911324),(1060,131947905556497),(1071,29319698108434585984573454),(1085,534854176828931903333271257224),(1086,100067639132328),(1087,77380587629339986852446377),(1088,3383655),(1089,783720353071489158),(1090,3449209),(1091,3088753),(1093,77380587624863328548389044),(1095,1026940026482163865),(1097,284755528881373903497283764246),(1100,36574286124865180886564896),(1101,139104396099806),(1102,13872496542763753201752),(1103,17181761758),(1105,29319845686895725909377038),(1106,1139516821147566234),(1107,34156139337732942207516704),(1108,824256599686439062),(1110,599230082440861471039386992786),(1112,3023183),(1113,1094475876802961555),(1115,1094477526137757846),(1116,828762948495417479),(1118,130854568697931),(1119,12987016787981636935697),(1120,1573046),(1121,8781492448434943377550),(1124,1094477525801844870),(1126,98416425255046),(1130,8523395679932774801543),(1131,8781695141208057634991),(1132,8929066404872709161106),(1136,3514721),(1137,833262149740863630),(1138,9445818439364708212896),(1141,3383643),(1147,140754468774108),(1148,3449175),(1149,3383639),(1150,3088727),(1152,819735405792378934),(1154,8781442908839042203787),(1155,9445602263833211412640),(1156,1139536064883155144),(1158,2892119),(1159,3416445),(1160,77380440028378443594170535),(1161,1139544311555645621),(1162,9298028306845622304814),(1164,140754468774076),(1165,846779545692643467),(1166,8486502191235264069766),(1167,1523894),(1168,1491118),(1169,103366643654795),(1171,9445872513350522044600),(1172,986391685037899915),(1173,9445602263284059619501),(1174,846779546229497995),(1175,103366643826827),(1177,1071959527463968934),(1178,34156139369260888915304480),(1180,8486502191785355919560),(1182,1139547611231699122),(1185,139104194642113),(1186,3383631),(1187,1094498968963571890),(1189,3416411),(1190,73148203431966121018425546),(1191,31435871735624143372337174),(1192,1044962120432017583),(1194,12483674158),(1195,1523886),(1197,240188175867049786649616834577),(1198,1573038),(1199,13208413754460270542886),(1204,5192910949640875522083311016345768),(1207,869297544702107818),(1208,140754200338616),(1209,842274297670213779),(1213,8781442908838840983698),(1214,6494024117452704669832),(1215,73450582456316567458594962),(1216,6420169582762187407393),(1218,1135043453391888414),(1219,9445602263284059644064),(1220,130857051578507),(1221,130857051480203),(1222,13872496541113814548536),(1223,1139543212849643690),(1227,36574175471427282584936465),(1228,1071960626908471438),(1229,1103514963975757970),(1232,106115422855322),(1233,9445872510600199282875),(1234,633897239760607875672899977280),(1235,1040432681274695830),(1236,9150449786876590481433),(1237,77379960309436541844815936),(1238,8781438389294415822982),(1239,999917328870465671),(1241,1094477526137757862),(1242,9150449853405299318936),(1243,130855441088621),(1244,1697914241036337190),(1245,1026942225236975816),(1247,13872496542762007986201),(1248,633900564749477809754446954696),(1249,9445854480806110961833),(1250,69519986937908557633470598),(1251,8486326530506415587462),(1252,1153027619627073696),(1255,633900260636220797006654996632),(1257,1094477526070509718),(1258,1094477526070542490),(1259,869297544030929050),(1260,1121502422705299632),(1261,8781496958631842013354),(1262,1589832797848731696),(1264,8966117539351138853014),(1267,1153058410180837545),(1270,999919527894032538),(1271,1094498968359362743),(1272,133056142303399),(1273,828762948898046099),(1274,1026941125792456904),(1275,1121521666105204940),(1278,1139541013155184840),(1279,109412682498185),(1280,29319698144468883111936022),(1281,9445602263833815261337),(1282,1121523865061171353),(1284,134702725243050),(1285,299615645461932312132019552281),(1286,8892402627796627103920),(1289,1099011914909311159),(1290,783688464079659054),(1292,8523422700980582056135),(1293,1139547610493149365),(1295,1153060607593242797),(1297,140753462059223),(1299,8929070911221921120426),(1300,1094477526070411403),(1303,140752857792632),(1305,9445854496201421283509),(1306,842273747780214938),(1308,8486331036855090659496),(1311,69521204589670402100478086),(1312,9445854489604351516841),(1313,9445602263284059447449),(1316,136905171386561),(1318,9445872506200005189811),(1322,9445854495651665469621),(1324,1117010367009726510),(1325,103366643826861),(1326,1094478076094898349),(1334,34156139369260889183813712),(1335,1094478076094898330),(1336,14020088512500852293692),(1337,9445854468161995727008),(1338,8966117537701804040339),(1342,127558852591782),(1347,34155991763778151360233489),(1348,12618090910408166268950),(1349,9445872513348709843125),(1350,9445872510050443428021),(1352,1099011911687790739),(1353,4787213223945863495938016134922379),(1354,9335174031210079281335),(1355,7121226927307466588188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1872411 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257405f84ed0065 0x16c16a82d90002 0x743cc80d30036 0x25742be897a8003) (w 0x43d6805906d2 0x6c16a82d90486 0x34c00e87990156 0x9404f85e88003)) (q (w 0x13c16882890516 0x34c008801d0f32 0xd3c3d240138002 0x940e685e88037) (w 0x400e87990516 0xce00880d30512 0x8ec3d882950235 0x15344f7879f002e))) (q (q (w 0x324051875f0f42 0x6243d5803312e6 0x16417587ad0f0a 0x2d40ee895d0dae) (w 0xa2c16b817f0402 0x4400e87990512 0x4c31f800101a6 0x76c10d83fa8067)) (q (w 0x8044ae80590676 0x1aa01fc2cd0c7e 0x32c3af87a108d2 0x17a43d5879f080a) (w 0xa3405a81cd0afe 0x76c11e87ad007e 0x90c2f5879500b2 0xcec10d8741049e)))) (q (q (q (w 0x18fc00082cd0022 0x743cc87a90066 0x47a02bc7b101a6 0x33c4fb81570996) (w 0x18606e8003008a 0x1eac033c06b0f3d 0x17a4065889f0f42 0x3740ea80b100c2)) (q (w 0x1854307845b0852 0x1e543a081af00ae 0x76c2f5821b047a 0x16419d833d0f5a) (w 0x944009863f0c86 0x2d412782cd0486 0x4019803f051a 0x34c3d4801d0f32))) (q (q (w 0x743cc83e10022 0x14c00040338002 0x14e064828a807f 0x202bc18f0511) (w 0x26e444e40618802 0x1643d681eb0a3a 0x116c00d406b80c2 0x444d986411222)) (q (w 0x292400e879901a6 0x6243d5806b0f62 0x17043bc87b30f0a 0xbbc17882eb09ca) (w 0x16fc2de82dd03ba 0x1bc2f482d70182 0x6dc009828b02fe 0x4400e87991366))))) (q (q (q (q (w 0x184019800101a6 0x1e6417880168037 0xb5c030864f003a 0x6c00e87990026) (w 0x1e6400982d6802f 0xb844af4013803a 0x53444e871d1102 0x1eac2f480530f42)) (q (w 0x26143c28189030e 0x4c0ee82f105d6 0x1e640bf80170f62 0x40698011003a) (w 0x1ebc03080590f5a 0x34c00882890036 0x1ea44d0841c8027 0x4c00082d100c2))) (q (q (w 0x5e00e879901a6 0x1e8c38e871104c1 0x12fc25a80eb0ef2 0xd414687a50966) (w 0x1ecc4c287b10252 0x117c4ec833b0672 0x18402c87ad0022 0x61c12887af059a)) (q (w 0x34c009824f0bd2 0x5c000801d0f32 0x1eb40f580668037 0x1d0401f879500b2) (w 0x10143d480610436 0x1eac06587a1016a 0x4414680270a2e 0x93c2f481870066)))) (q (q (q (w 0x743cc80d30026 0xd600b801b035e 0x1ec4084845b00cd 0x1e8428b87ab006a) (w 0xa3405a80cb004e 0x1643d680330022 0x1e5412785e9030e 0x1d0400b81af007e)) (q (w 0x4c030801b0436 0x34c00e87990f52 0xa340c4841c8023 0x73400840138516) (w 0x600e87990002 0x46247817d0c45 0x5e29982cb0211 0x185200dc22309ed))) (q (q (w 0x6a019c60f03aa 0xabc1f7401b8392 0xbd416b4035854a 0x2c0068760807f) (w 0x1863b980070ee6 0xa32033c6470c71 0x1ae2035c2ad0302 0x1c0b140858376)) (q (w 0xfbc12d4087801a 0x2ae15582a7011b 0x3400580070f89 0x14cc08c40b1908e) (w 0x192419d40bf846e 0x39e122828881ab 0x263a075c5690ddd 0x34005800702c6)))))) (q (q (q (q (q (w 0x3ac27f85e307de 0x15e406a8231017e 0x3ae2bc898e81ab 0x1c084c3ef02c6) (w 0x1924517800d0016 0x35417f83030bda 0x175430740bf817e 0x43e17882d481ab)) (q (w 0x2fc15a82bb0211 0xb140e780ea8213 0x2fc15a82bb07de 0xbc431b411b83de) (w 0x13fc08d881f023b 0xad43248109000e 0x4262b480bf0576 0x13fc27d815f0231))) (q (q (w 0x15a432481090016 0x42605f82b50576 0x3427d83250231 0x2fc15a82bb0212) (w 0x42400684ff0c6e 0xaec15a85690c92 0x1b543594109817e 0x1a94115857d0237)) (q (w 0xaec15a86490212 0x180408c4109817e 0x8c405f86490c6e 0x2fe2b481090606) (w 0x2c00680070f95 0x1e6405b88168213 0x4dc3a841458ece 0x2c00741338266)))) (q (q (q (w 0x4264318108829b 0x12520afc2ff0679 0x174255417d801a 0x71626b840b13da) (w 0x73e1c2838f085d 0x29720f5c12f0f49 0x297405541f185f2 0x25ea0f9c3290542)) (q (w 0x18fc13e82d5065a 0x165c0fa42018392 0xa32109c63f0aaa 0x2a44145423383ae) (w 0xf0c1e7423b84a6 0xa6e1558288852b 0xa7641983110f49 0x11d415dc42b02c1))) (q (q (w 0xa24145802504ea 0x1e9215fc26d04e2 0x2165c7e5063a 0xc7400042e18622) (w 0x13fc27d860c85c7 0x12c0208a9285cb 0xba6114833e8097 0xc4616a827f0409)) (q (w 0x47218fc2510b79 0x284229411d8c96 0x26d2054c6410152 0x63c367432382ee) (w 0xd3623b86ba867f 0x276a1a7c1c907b9 0x155404e821303d2 0x1f821b4c63f0392))))) (q (q (q (q (w 0xb84417437185c6 0xe942ae43738c96 0x96c23a806e86f3 0x9444f788b71366) (w 0xa32037c45d1426 0x4e212dc193018a 0x8c4664139838e 0xe4c18389a70512)) (q (w 0x146428981af0366 0xdee31f88d7031e 0xb7a1bec1cd1251 0xea16fc63f1316) (w 0xee31f83070c7e 0xdfe31f80731209 0x276a1c2c4b509bd 0x18fc0e4801b081e))) (q (q (w 0xe7634583c88727 0x8221d6c4bf0f0d 0xebe31f8021031a 0x276a1e0c6970585) (w 0xf0e31f832f066e 0x80413e809f116d 0xfba100c25103e6 0x13b41c9801b043a)) (q (w 0xf0c00c896f0402 0xdc432881c906d2 0x186400e881710a6 0xdcc42b82e1105e) (w 0x806294860e8037 0x42120c5650481 0x280a008c90f1296 0xe12159c2fd0566)))) (q (q (q (w 0x99c295436987c6 0x175431c426784d2 0x76c0f2855886e3 0xc1c10a88cc86e7) (w 0x8560c789a70512 0xe162cc826d0cb5 0xe4e138826f0c6d 0x1ad2124c3070491)) (q (w 0xf0e49380d5071e 0x178c190838f0c21 0x9bc14443219436 0x6041d443c784d2) (w 0xfce05a828c87c3 0xfee2f085411299 0x47a200c04d06e5 0x634124406380c6))) (q (q (w 0x3ec14383068807 0x20dc20187c3038e 0x25cc143c95d05c2 0x106e0e3891a8833) (w 0x82c29b804d136d 0x8e411381a31076 0x20dc3e181c701f6 0x8344ae82e11172)) (q (w 0x20fa20cc9730832 0x230420c846305c2 0x1d2a20fc12902b6 0x107e05e841f05c2) (w 0x1c0058161051d 0x47a211c41d001a 0x77e17b823903be 0xb5c16d81dd0611))))))) (q (q (q (q (q (q (w 0xc2608184d883bb 0x1072218c1cd02c5 0xd9c41644358386 0x5fc41c883b12be) (w 0x1cc105860301ae 0x257445c87c3038e 0x12fc26e86dd1102 0x210441f878308c6)) (q (w 0x4a4460897305c2 0x77220fc41f029e 0x2f420f443f8e66 0x25cc0e687ca883f) (w 0x107c14e4441880a 0x111e20984ae883f 0xa340d481df0839 0x184430780dd01be))) (q (q (w 0x37e32082b112e2 0x11460e185730ab1 0x127222ec0d71075 0x6a407d847503be) (w 0x31430a86110f86 0xa2c14480dd01b2 0xac44b988370c82 0x8e40ea89c283bf)) (q (w 0x1f0c07d81c701be 0x1904143895d1172 0x9441588973106e 0x107c0ad81df0486) (w 0x127206fc2e11182 0x89410f859908ea 0x81c301820b01ae 0x22e43e181c700e6)))) (q (q (q (w 0x257415889730c82 0x107c17088c101be 0x37e166820481af 0x21243a683d70ea9) (w 0x34c18d880e83bf 0x76c4eb40d38166 0x11d40054287873e 0xa1e3208286883f)) (q (w 0x60403f822301bd 0x19042518971083a 0x37e320857480ff 0x119e25f815d0a75) (w 0x1d4c3c6886b0faa 0x13bc3e68843032a 0x37c20e80f3092a 0x128c128824300fe))) (q (q (w 0xcac4bd407f8c82 0x5840e382d505b6 0x5445c807f0512 0xaa44b982e300b2) (w 0x5540a8864101a6 0x11ae1d8819581ae 0x128c06f85eb0d65 0x190412182e30fca)) (q (w 0x37e154897310c6 0xbac08481810595 0x24ac06287cb125e 0x25cc06f828b0512) (w 0x35c0ca846b0552 0x14c428b40d78c82 0x45408682d6832b 0x134424c843e8597))))) (q (q (q (q (w 0x10b40fb443f8596 0xa340d4843483ef 0x28bc308860f01ba 0x7dc32085ed0562) (w 0x43408a82d91182 0x118c20c443581ae 0x22e420d800f0c4e 0x454460812912ba)) (q (w 0x10d405e814f01ae 0x10720a7c8c1049e 0x37414681a908a2 0x13542f68a2f0c1e) (w 0x19041588611084e 0x134424b88c103ee 0x11720fbc0d7029e 0x13740ae8073038e))) (q (q (w 0x20f445c84630f86 0x20ac420883f0f06 0xb844ae88350f82 0x53c0ad81f7017a) (w 0x12cc0948251049e 0x25720a7c8c101ae 0xb6c17087c3038e 0x25cc1458499018a)) (q (w 0x53c165843f09a2 0x520a7c8c101ae 0x1904171805900fe 0xaa40a8897302aa) (w 0x26b203fc14f01a6 0x16400a81ff038e 0xa2416d80c505c6 0x12644b9807f0516)))) (q (q (q (w 0x54406984d10552 0x1fe06b8641029e 0x37c1d8414f853a 0x42422083b081bf) (w 0xb5c17582ed064e 0x134424c80df05b6 0x35c03f814f02a2 0x12d41ec884480ff)) (q (w 0x121a06bc4dd09c2 0x183c21380df871e 0x87c103414f8c22 0x67c3b2415b8376) (w 0x26a43b4415d8526 0x2c043419f8526 0x340058104810f 0xab4151842283ef))) (q (q (w 0xa4e17c830a83ff 0x190417a82bf0c6d 0x7fe0ff828a853b 0x12ba0bec86d02f9) (w 0xb5c31d83490a92 0x131c17d80ff0c72 0x1562158c64107ba 0xa2215fc643074a)) (q (w 0x1c005830b82c2 0xd261be87ca864f 0xd641ad84cf11ed 0x2774376437d8c82) (w 0x12d43a7438f87ae 0x7dc16d43dd8eb6 0x10740ff41f7810e 0x10d60c483a88833)))))) (q (q (q (q (q (w 0xb6221fc5290c29 0x412220c2f90382 0xfa082c003000a 0x7da01fc00b083a) (w 0x340a641f789e2 0x13c4193414d800e 0xc2e0b2830a864f 0x7fa22ec1a70519)) (q (w 0x91c33041ff84a2 0xab43db446b8546 0x24bc061816288db 0x190c2e4446f85aa) (w 0x1904526888a88e3 0x7fe52e81fe88ef 0x212c42684630a4d 0x1c00685fa88f3))) (q (q (w 0x342fc44838016 0x1662243c00b000e 0x117407444898f76 0x123617c849c88bb) (w 0x1e0a247c5d90c1d 0x3ec3e144938262 0x76e0ed8086892b 0x1cfa24bc6411485)) (q (w 0x19aa25dc1310276 0x135c3e344c38c82 0x3419344c783ee 0x31c43d8660864f) (w 0x5cc0bb823c89b7 0x12ec37e874089c7 0x13be2a188228977 0x7da27bc0590029)))) (q (q (q (w 0x7de1f786430d5e 0x190c23886af010d 0x4ec3a9450187de 0x130e0aa84c28a0f) (w 0x28e2096c12d0f15 0x288c15b8555059a 0x7dc1aa84fb09fa 0xbac176832707de)) (q (w 0xdca15bc6430c82 0x90c0fb81c30b9a 0x7de32184d90cc2 0xd56061892f01e9) (w 0x10743e3891900fd 0x1fe12186430c82 0x1fc4d084a506e5 0xcec0fb8a2306aa))) (q (q (w 0x25cc24b82b7067a 0xaa4321864112ae 0x5aa03fc95d1242 0xd4c26d41f7874a) (w 0xedc506888f07d6 0xcec166809d0aba 0x6a40d384ed08be 0xa3423682510346)) (q (w 0x190c32080c70cc2 0x125c261817502e2 0xa5402a41a78552 0x5ac08181cd057e) (w 0x7dc0b882f100b2 0xaa44b981a709b2 0x296429b4055880a 0xd2417187450fda))))) (q (q (q (q (w 0x6a626c84770abe 0x6a40fbc2e30029 0x26cc14680dd140a 0x8dc0d781a306aa) (w 0xcf419d8129041a 0x255c4b981a700aa 0x1fc20284c300f6 0x257432089210552)) (q (w 0x1fe0a7863880ab 0x69e09e81370ed1 0x52e09e814b0ebd 0x6a609b81310eb9) (w 0x6a43af81410ef1 0xa5643584868353 0xade3b584731099 0x18ea15fc473104d))) (q (q (w 0x11cc39e4349821a 0x137c15b83d90eb2 0xa9454542b789ba 0xede043810e86ab) (w 0x5321f5c919083a 0x147441c414d8ea6 0x1ddc2398878880b 0xafe15f876688db)) (q (w 0x121e0cb84d70edd 0x97c26b83ad10ad 0x137425a85a484bf 0x12d423643ad89c2) (w 0x1d7a1d6c3ad056e 0x1cf2236c13b0292 0x11b62368741026e 0xce224bc2a711c9)))) (q (q (q (w 0x29ca117c153045e 0xc5c40a44a58c9e 0xffe32883fe862f 0x2972261c4eb00dd) (w 0x86c51c450b85da 0x1164014891c8a3f 0x1dbc06b4523851a 0xadc1d683dd10c2)) (q (w 0x8be180822e81af 0xade146850f08b1 0x2aa1d6c1530cf9 0x32c0b340ab8542) (w 0xc043e441678192 0x143e00e882687bb 0xe4221ac1730869 0xe4631f89a107de))) (q (q (w 0x15744f888ad056d 0x7341c8810300a2 0x64c0b082430c7e 0xade145824f051a) (w 0x19441538173002d 0x13c400389c6802f 0x249c20885b88723 0xc0c1a545258baa)) (q (w 0x74422c434b8c96 0x265c3a441d188a6 0x149e41388211046 0xc0c2b881d90695) (w 0x6dc0b1434b8c96 0x27bc0438673054e 0x2464285854d0f26 0x94416b804f0c96)))))))) (q (q (q (q (q (q (q (w 0x147a297c2f100b6 0x68c20e4235846a 0x246422f828b051a 0xe4228fc64b05e2) (w 0xbf40d44391854e 0x79411e453580c2 0x5441ee8338847b 0x14ee00e882287bb)) (q (w 0x26a29fc0c113e5 0x198422980e5084a 0x83419c409b818e 0x28e40dc83a881cb) (w 0x109600e88208373 0xb5a2a4c01d0bbd 0x9415d40f981f2 0x86c0098289125e))) (q (q (w 0x8be1778339045e 0xada15dc9230615 0x120a0c4c28d0312 0x54419c42b78f1a) (w 0x734185448385de 0x149e29387668ac3 0x22c047838d006d 0x22e26b81d2806f)) (q (w 0xdc206ac64701a9 0x191c49341d38c8e 0x806326820086e3 0x21fa1bfc21f06fd) (w 0x160c46b438d8c8e 0x107e27f841e8ac7 0xd2a201c6430805 0x284215434b82ee)))) (q (q (q (w 0xf0e32383c28857 0x92210ac5830429 0x2fc00b42498c86 0x159636a8968802f) (w 0x7ca066c1410199 0x13d4120414184a2 0x50e0a182d88483 0x5021c2c9710709)) (q (w 0x191c29241418c96 0x11e623c884e89eb 0x3c31386eb0bf1 0x784043400f8ec2) (w 0xede27883b68a4b 0x1d9a2b7c51d150d 0x1a0a0a4c7490292 0x138e32582ff09c6))) (q (q (w 0x57e32582a102bd 0xbc448c83910a3d 0x93429143918c96 0x7440d424d8516) (w 0x15ce15089868a47 0x15d614481a31471 0x43a2bbc25b0615 0x222c2b88525083a)) (q (w 0xfaa292c64b1232 0xf6c03843eb8c96 0x23ec0f687e280e3 0x1cd4443889c8af7) (w 0x6042c089328aff 0x163612781648b0b 0x144e0c785830a25 0x20843a4856f1035))))) (q (q (q (q (w 0x206a2c9c01d1046 0x164c2cbc81708c6 0xd0c00a45a1803a 0x23ec2ab45a385c6) (w 0x11a42e1889d0e3a 0x20944118821028a 0x209c3b388171052 0x1d2423387808aaf)) (q (w 0x207440987bd1036 0x7441488251046 0x1f5423180ac8b4b 0x42415b87c707ce) (w 0xb7417782eb05da 0x16b62e180ac856f 0x209440d878108c6 0x7415b88171052))) (q (q (w 0x72404e42b785ba 0x1a922dbc58105da 0x16ee4aa82eb05da 0x12ec3a8812d0f49) (w 0x17162c08554825b 0x46a0cec5bb0339 0x674115857d1392 0x134c3a4411b892e)) (q (w 0xc042ef419d9036 0x16ee1808906892f 0x19e22d1c3ff0b45 0x170c28e847307c6) (w 0x20843b3881b0e92 0x5cc1f045c7904a 0xc0410e833a87c3 0x10d615384348b93)))) (q (q (q (w 0x852254c40b0951 0xe722e5c2a70446 0xc5c36e838f128a 0x14ec29180d703be) (w 0xa8434340d78002 0xe7615383e0862f 0x1f8452c87190fc9 0x43b180b70fbe)) (q (w 0x1f94543874502aa 0x1fac28e87e10252 0x296410687f10fda 0xb8c1a586cb0676) (w 0x1f2a1f0c5a305e2 0x157c0ab8923001e 0x32411a84e31116 0xcc428f80c70196))) (q (q (w 0xd2c1788919041a 0xfaa007c5a307c2 0x3c22f8683054e 0x3e2d182f10696) (w 0x15cc19e82a70a49 0x3e2d182f1001e 0x168c007852f0c89 0x147449a400f87fe)) (q (w 0xd2e11185848663 0x3e4ab8343001d 0xf8600e85a1104d 0x20821f5c2ff0d05) (w 0xffe41388230ade 0x4220cec19d1045 0x3ce3e380f308c6 0x209a084c2a70d65)))))) (q (q (q (q (q (w 0xd0c00744e38b2e 0x14961118340801f 0x15be10682290b25 0x3a2b9c36d09e1) (w 0xc3454b400f913e 0x1c9c1f188e10e8a 0x14742e185f10cf2 0x1fac3f687ef0fca)) (q (w 0x19441718a590fe2 0x4a4007864b09d2 0x1df40a88762861b 0xb2433c84bf08e6) (w 0x70c11942c98252 0x155406389730ac2 0xb24239855f0ec6 0xcd4094863f0cf2))) (q (q (w 0x1f9432887ed0fd2 0xb2612780528467 0x14742e18a150465 0x1fac3f687ef0fca) (w 0x13b418682e30fe2 0x3c32584e90ca2 0x1d8c1af85948467 0x1df428d81510a22)) (q (w 0x4a41f184670cf2 0x170c3ee87b50fce 0xd8625f8360861b 0x7b411f819301f1) (w 0x23ec38885ab0a2e 0x1b74272851b06be 0xc3405b86790b2a 0x1d143b183e309a6)))) (q (q (q (w 0xd843be815302a2 0x1fbc3f285c30f2a 0x1f9c3da87dd0fda 0x6c1718a590fe2) (w 0x192c27486510c7e 0x3c1978129058a 0x192c0c440f98466 0xaec0ab41898ca2)) (q (w 0x62406380cb0192 0xd820f6c335065e 0x5543be876308e6 0x1fbc3f281ed02a6) (w 0x1f9c3da87dd0fda 0x8cc07c82e30fe2 0x4a432584e90ca2 0x27c0b140f9801e))) (q (q (w 0x16c0db82d7125e 0xcd407c8251116e 0x134a07cc00f065e 0x4c41b041ed8276) (w 0x8fe50a86788467 0x1d8c15482350905 0x1df411f8235826e 0x1e540f687450466)) (q (w 0x147444e872711c2 0x1fa43f38a590fd6 0x19443f687dd0f6a 0x1fc43f785c30fca) (w 0x3c32584e905c6 0x14dc14880e48577 0x39609d83e31132 0xa6421b83f5058d))))) (q (q (q (q (w 0x25cc2bb4299816e 0xa4447d82990ec6 0x39444c86790dba 0x1ed409d83e303da) (w 0x1f9432887ed0fba 0x3fc2bd40e58b86 0x1d8c4d0871d016e 0xa4415486cb0bea)) (q (w 0x248c0728745045e 0x1e54119877d05de 0x1fbc3f285c30576 0x1fa43da87dd0fda) (w 0xb8c52c87f10fce 0x192c27486510036 0x1d12072c0f9001e 0x23840f6823f046a))) (q (q (w 0x17c411987270efa 0x1f743da87e90fce 0x1fac28e87ef0b86 0xf520f6c7f10fda) (w 0x120c22e828d0436 0x31c154809b0cc2 0x7b422d84730ec6 0x1fc43f487e50f2a)) (q (w 0x192c274865105c6 0x7b607280f9001e 0xbbc0c489230d6d 0x12d413087e28313) (w 0x4dc1b187110966 0xaa42fa87630e3a 0x1df417781890522 0x1f743da87e70466)))) (q (q (q (w 0x170c3f286510fda 0x1e5432584e90fde 0x115c11783d08313 0xaa404d845d01d2) (w 0x11cc46a8763018e 0x1fa43f2818908b6 0x3940f682e30fe2 0x118204dc0f9001e)) (q (w 0x1bcc25f8131069a 0x253c282877d06ca 0x5fc0cd82dd05de 0x139419c80b50002) (w 0x6d445b89b307ee 0x1fac0a0806f0a3a 0x1f743da87f10c96 0x130c3f286510fda))) (q (q (w 0x13a400d82e314b2 0x26c07c800f0c96 0xd44171808281cb 0x28a40288559079e) (w 0x6dc02981670ac2 0x142c0a0806f116e 0x3c328864b0c7e 0x255c072809b04a2)) (q (w 0x33c04f83bc80df 0xcbc19b85e48107 0x7240fa83388137 0x7e416a40e58b6e) (w 0x18fc07240e98512 0x26c27686510c96 0x21a04dc00f00de 0xca42f240e58376))))))) (q (q (q (q (q (q (w 0x1bc007809b0666 0x24bc04f830a8137 0xbb404640f985ae 0x6dc0c080f905d6) (w 0x192c12888b71366 0x26c325825103e6 0x3a2046c00f00de 0x90c2f5409b883a)) (q (w 0x63c1448215049e 0xa7c0dd831081f3 0x13e407c83330652 0x194431f808d06f6) (w 0x155a046c06f001e 0x72c0b780c5003a 0xa1405083a90426 0x234325806f0ca2))) (q (q (w 0x27207cc00f09da 0x18fc146814183f2 0x192c037821d0ca2 0x3e607c84ed001e) (w 0x3e40c4c1410511 0x1bc10e86510c7e 0x3e6276800f0c96 0x7e414680cb1199)) (q (w 0x62427682130396 0x192c31f84ed01f2 0x1bc10e800f0ca2 0xafc0a483fe81f3) (w 0x91c2a441498e92 0x20c4c223043a 0x741f087490276 0x19440468229041a)))) (q (q (q (w 0x5220cdc00f00de 0x66c0c48661003a 0x1944106822901f2 0x3e6046806f001e) (w 0x138c2e381510b49 0x7441388291046 0x62632586510252 0x116c05482df02c1)) (q (w 0x170c0638679051a 0x20942e3851d07c6 0x20a441188210e92 0xebc328864b104e) (w 0x1bc00e80a989da 0x3e419c81890252 0x1e020cdc00f011a 0x204c3de88250466))) (q (q (w 0x7b600e8829103a 0xafc0f641f3832e 0x4287853b003a 0x19440cd815302aa) (w 0x3c32580f90672 0x171c411419b811a 0xc2a0f6c8271052 0x6240fac05305be)) (q (w 0x3e419c806f075e 0x3c0cd84ed011a 0x14ec0f9850e8313 0x54c0aa800103ea) (w 0x192c276819b0312 0x3c1d7808d0ca2 0x62607c833900de 0x81c2c5855f0095))))) (q (q (q (q (w 0xf8c37181bd0cc6 0x1d240ce85df0a3a 0x12e40f88231042 0x143c2318129003a) (w 0x66e328863f0036 0xddc203838709b5 0xafc22b845302a2 0xa14094804b08b6)) (q (w 0xc1c0c086510336 0xebc12981650c7e 0x3e419c8189048e 0x74007806f011a) (w 0x36a025c08d0a1e 0x1b8c4a786790cc6 0x67410b851d07c6 0x204c3de88210e92))) (q (q (w 0x741f088291046 0x234328864b08c6 0x2d407c83390252 0x12c144817f0516) (w 0x234287800f0036 0x1704440848081b7 0x147445f86790dba 0x20843a48767057e)) (q (w 0x77c287801d1046 0xa240bf80db0cc2 0x4a404686510096 0x3c0c480f90672) (w 0x5941bf85488097 0x14ea06dc253048e 0x2214212850f113a 0x17041e584dd0dc2)))) (q (q (q (w 0x33c11d80a3013e 0xa2c0aa8651032e 0x54c01d818101b6 0xce409481890096) (w 0x1bc04680f9075e 0xc2a051c00f0c96 0x36c05180530626 0x624025803b0302)) (q (w 0x3c31f80f9075e 0x1aca025c08d00de 0xadc40f830105fa 0xcb431f80a3803a) (w 0x36e287839d0c96 0xc0417e87530d65 0x36c000812d0276 0xcb4046863f073a))) (q (q (w 0x36e007806f0096 0x8ec2af82730615 0x19e433185c10b16 0x67428e83e30dc6) (w 0x7441188210e92 0x118c04680f9875e 0x12c19680db0036 0x626007865100de)) (q (w 0x143a0cdc181060d 0x1aca0c4c08d0312 0x48e0c081230a0e 0xbf4459830b060e) (w 0x624096846d0602 0xcb41d7863f01b6 0x36e037800f0096 0x192c0f680a90cc1)))))) (q (q (q (q (q (w 0xc0435940a98ca2 0x1bc00e80a88313 0x3c025832d011a 0x11741ea40a981b6) (w 0x116c15f80c7051a 0x1bc328801d01f2 0x12c197832d011a 0x2a6054800f01b6)) (q (w 0x143a07cc25300a5 0xa32054c08d0152 0xc0417e80c70246 0x36c054812d08da) (w 0x12c196806f0c7e 0x28c28740a9801e 0x234325863f073a 0x3c037804b065a))) (q (q (w 0xcb431f83128147 0x177c180878081b7 0x8ec2e08275015a 0x7441480db0616) (w 0xec0c083af05ba 0x6c231832d0c96 0x23402580a90146 0x234287800f00de)) (q (w 0x14c134824c8147 0x18fc189830b0192 0xcb405480a3075e 0x234007806f0096) (w 0xdc235854880a7 0xdfc0398207008a 0x60402980f90616 0x23431f80a30076)))) (q (q (q (w 0x12c19683af065e 0xde054806f001e 0xd641ee801d0f01 0x114018808f07d2) (w 0x1cc29a820712fa 0xcb4328863f06fe 0xc60988137065e 0x1d9c3c0853f092d)) (q (w 0x4c4018830b003a 0xcb41d78001026e 0xe7401b80a90096 0x116007806f011a) (w 0x6a2018c0310001 0x22cc27f82750312 0x14e196863f0476 0x60402980310615))) (q (q (w 0xebc04680450076 0x1bc007804b065a 0x23429180370152 0xdd406380d68063) (w 0xe6425689510f12 0x4b41e78351077e 0x12402681170ab2 0xf4c0e580650082)) (q (w 0x172c046864b0616 0x8a410e8337041a 0x13e42f5826b065a 0xa2410a89a70142) (w 0x1bc31f818f06f6 0xde00780310ca2 0x19e43ab85430a59 0xee27086e30cc6))))) (q (q (q (q (w 0xec43a8a870eb1 0x146c370888508f2 0x6c4a881df09c2 0x32c013846d032e) (w 0x834325803704b6 0x13e42f582470452 0xa2410a89a70142 0x1944037818f06f6)) (q (w 0x234291800f0062 0x282c1eb88148037 0x20843b38799026e 0x234328801d1046) (w 0x6c154800f0522 0xa7a018c08d0a1e 0x63c2898205037e 0x1bc328863f0062))) (q (q (w 0x6c153800f0666 0x1c2200dc08d0a46 0x52c3cd4031831e 0xbdc1694037834e) (w 0x9444e289d28077 0x741708810808b 0x14e170883a8097 0xb2037c6951059)) (q (w 0xbe401f408d80a2 0x2f4330408f85b2 0x118c239882f0ed2 0x23c0e0803e8147) (w 0x1e0c07b8494807f 0x58a047c79b0262 0x2a616c82d7049e 0xde2056c4930f35)))) (q (q (q (w 0x32405d40d78396 0x36e12782da8177 0x4f43bc41178392 0x17a2056c0ad028e) (w 0x2b404780f7027a 0x4b6113819a8247 0x81209ec3b5074d 0x15f411381478302)) (q (w 0x62600e88188297 0x1f42054c0e10151 0x15f444d40e18b86 0x676136854a8337) (w 0x69e05280a70b7d 0x144024804f0101 0x109c49c40818af2 0x2b407d8122837b))) (q (q (w 0x7b633f84cc8247 0x82410581ab01c9 0xa6014845681cb 0x1b6a0f9c01d1029) (w 0x7d633f856b1376 0x10ba104c6fb0fdd 0x67c3fb42139432 0x8c00f8456833f)) (q (w 0x1dc409987a4842f 0x8b43a5413388da 0x1da4095879a844f 0x4d43ae412b8f06) (w 0x8be27c86a2845b 0x8ce1a883530999 0x16bc27583bf03d9 0x8d61dd866e83db))))))))) (q (q (q (q (q (q (q (q (w 0x14aa11dc2e30235 0x133408a867f053e 0x8ac23f82350236 0x194426882e312aa) (w 0xdcc11a423f8af2 0x194411d424d876a 0x140508a3e8477 0x96e17289c084a7)) (q (w 0x1492097c12f0459 0xacc2dd83ef0572 0x1224145415182a2 0x1e2a116c2ab051a) (w 0x2b6056883303d6 0x7ae32485690715 0x13ac1df877b099d 0x17741f742618b5e))) (q (q (w 0x94e12982568533 0x95e09482e90265 0x18dc11b82310531 0x192c2b481eb0d8a) (w 0x1ac2b9828a83d7 0x1ae06382a908d6 0x132c11781eb0991 0x54c17441eb860a)) (q (w 0x13ac2e585128463 0x1d7c09f8778846f 0x112095c12b025e 0x2032014c9d30052) (w 0xf644ad412f8636 0x64c06589d2827f 0x13c07b81628327 0x48214cc05b14de)))) (q (q (q (w 0x6140ca41218822 0x64c14c41858b06 0x94409089ee8327 0x4ee09d813e8243) (w 0x8fc2de826704a5 0x7b4210842d084e 0x8ac11a84cd0466 0x4fe2c0804b0ca2)) (q (w 0xc2a059c0b31051 0x9cc14880f90806 0x4dc2af856f1416 0x54415f876714da) (w 0x2cc00d86410f32 0x7d441083d70a3a 0x12c11981ed1036 0x12cc2c0813f1046))) (q (q (w 0x209c40a881f09a2 0x110a059c957003a 0x276a09fc3bf076a 0x95446085eb05de) (w 0x10b418f85bd0496 0x4fc266822f0842 0x2cc26881c90b02 0x65621081bc82a3)) (q (w 0x13320dec1511241 0xc7a0fac35906b6 0x11ba11fc421085a 0x2574177850b0156) (w 0x8fc37b831f081a 0x5440f681bd04a2 0x96a055c4d10166 0x2482059c9390b62))))) (q (q (q (q (w 0x10b412d41518686 0x7d411984cd13ee 0x7d62bc824c837b 0x7d42a980350369) (w 0xed41df8579046a 0x10c42ad41b5827e 0xa40598a750196 0x16c08889d48053)) (q (w 0x191401481210a9a 0xed41df823309a2 0x8fc26681b5027e 0xa605581ed01a6) (w 0xd40db82c90ac1 0x154c2ac80b388a2 0xefc1da80290c86 0x2ac025823f099a))) (q (q (w 0x2cc025402981a6 0xefc1da85530ab2 0x190431f8195099a 0x7b411980ab0052) (w 0x45411d402981a6 0x72c0b340b38a56 0xed42a98559045a 0x172405981bd077e)) (q (w 0x193c17189550b02 0xbbc23740b38556 0xaac07c80b304a2 0x2ac0f680d30052) (w 0x4fc4ae402989a2 0x2ce28e838e8157 0x106c31583a70885 0x3e617d84cb0686)))) (q (q (q (w 0x446178867b021d 0x92c10e8223098d 0x24640e4810f13b6 0x45632182f10c96) (w 0x133c1da83bf0aa5 0x88c27841218ef6 0x72408789db0496 0x656178864b1232)) (q (w 0x6d648985470725 0xa4460864b02a1 0x54408a892082a3 0x247c46080290866) (w 0x24840e488a4822b 0x230400c8115021a 0xf0a08ac91f0052 0x13c02d41518356))) (q (q (w 0x2ac267404f94de 0x2ae08a804b047e 0x12c05580f912b9 0x61c02240ab8052) (w 0x734263816713a6 0xed409f8559053a 0x48413084cf077e 0x7c411f843306fa)) (q (w 0x1163218029022a 0x7fc0c381b50585 0x16c06581b713a6 0x132c17d822f0532) (w 0x2ac3208643008a 0x2ae08a80290096 0x143437f829f0491 0x3e632585690456)))))) (q (q (q (q (q (w 0xa44106817f0491 0x147450585910a0a 0x208407c882307ae 0x2054090826109ca) (w 0x198c36e88810c86 0x4dc15f84dd0dc6 0xb8c4aa806b0ece 0x206c3cc881f104e)) (q (w 0x45405580290036 0x149a07cc4b3003a 0x8dc11881490dce 0x1ac07c81eb060a) (w 0x190c40d82e312aa 0x192c00e881f0036 0x1ae08a80ab0052 0x192c4a1889f0a5d))) (q (q (w 0x3e6128810f0392 0xa640af80cb0721 0x3e402282cb0326 0xbc4087850b0392) (w 0xa4055806b04a2 0x10441454045822a 0xc7c0f8803506e2 0xd62ea8a9504a2)) (q (w 0x88c27a827302cd 0xc0c4aa85df0936 0xefc25082e305fe 0xaac05f807d13ee) (w 0x175401a881f0096 0xa408a80450c8e 0x1a5c1454029803a 0xa3201ac423083a)))) (q (q (q (w 0x190c01a81810d32 0x107c519800a806b 0x6bc18340458c82 0x190402281811482) (w 0x7c10540458c86 0x12e127828502ca 0x1a1202fc01f00bd 0x10aa035c643034a)) (q (w 0x75c067800d05d6 0x25c420e828b0536 0x2261558089002e 0x2ae0e485cd0059) (w 0x184207cc64d087d 0x161208ac2a504b2 0xc8c20e81218356 0x4fe0c789a7051e))) (q (q (w 0xe20a4c66102ad 0x3fc11c4039849e 0x2600485a882cf 0x268a0c3c3d70a11) (w 0x12c14641938c96 0x16040e481810512 0x6ae0a18042834b 0x15f441c80711075)) (q (w 0x2644ae40718b06 0x26620dac01d1022 0x21629c808500f2 0x93c04280a705b5) (w 0xb2415285d3093a 0x74408818d02c2 0x216460895d0302 0xb2415285d301b5))))) (q (q (q (q (w 0x74408818d02c2 0x36e460895d0302 0xddc0f383810121 0x14e44ff89db02b2) (w 0x36c07b80a708aa 0x12742e98085043e 0x2f40c0818f054a 0x25740c681610592)) (q (w 0x21600e88111182 0x21441f80a31065 0x6340b0824f08b6 0x7440888c112ba) (w 0x7439988108123 0x28c2e982da8147 0x584164824f0302 0x2044460895d031a))) (q (q (w 0xe5c22840a3803a 0x2144fb883304c6 0x3b404888370646 0x4ac3c181011062) (w 0x204416480bd01ee 0x28c0538539003a 0x2574460818d02c2 0xc7c27680aa810b)) (q (w 0x21424e827104de 0xb2408080f7014e 0x7440881610146 0x25740c0818f031a) (w 0x16c27640859182 0xd42ae81e9067e 0x20dc1cb81c90886 0x32404240918c86)))) (q (q (q (w 0x7440881c702c6 0x28e4ae88c1031a 0x1e0c42084730b59 0x48c3b4883f107a) (w 0xc7c16e82f305ea 0x111422580c70c22 0x1a5c50482d505b6 0x127420e80a3006a)) (q (w 0x204441b818d0302 0x1904460895d003a 0x25442028a868147 0x11cc09681af1076) (w 0xf1c41f874b093a 0xdc342804500e6 0x31c10687c30ed2 0x81400f8445089e))) (q (q (w 0x257441b80350416 0x230405180bb0c86 0x20440e4801d1022 0x26aa051c95d003a) (w 0x24409d84b3096a 0x1d40f180cb0e96 0x1ac10582050f86 0x23043cd80bb0d9e)) (q (w 0x6ec41686430c82 0x74408895d0146 0x3de039815a81b7 0x1e0c25b813b0e96) (w 0x204404880850332 0x23044ae879b003a 0x36c051882d0c86 0xa1409c816c8123))))))) (q (q (q (q (q (q (w 0x36c0c680910192 0x257400e88110146 0x20c426c86431182 0x72440840919066) (w 0x199c09340a3803a 0xb6414b80ed0dd2 0x8140f1821f0442 0x2dc23280a3006a)) (q (w 0xa3405e8769006e 0x1e6c00e8811106e 0x20cc32188c112ba 0x19404884d7105e) (w 0xbe40ee4035836a 0x59c35c804b013e 0x5c40dd806b02da 0x74408883702ee))) (q (q (w 0x1ae32188c112ba 0x1a52049c24f0125 0x20fa064c35f12a2 0x280422d8463008a) (w 0x13c41ec81af0192 0xa241e3874b089a 0x1f0c05e868500e6 0x20dc1028093019e)) (q (w 0x23044ae801d1022 0x135c41788330c86 0x7c03580b5105a 0x1160488035036a) (w 0x61c06dc3cd1349 0x340d980c91402 0x1da401b873308ca 0x58c12480c1013e)))) (q (q (q (w 0x1ac02281c703f6 0x19401a80b5003e 0x744088837036a 0x190c32088c112ba) (w 0x20b426b882f1066 0x36c1cd400d8122 0xd632186410e32 0x10643a580f70f85)) (q (w 0x1da442f80bd12e6 0x20dc05a80b7024a 0x190c3cd801d1022 0x634416882f1066) (w 0x340c7806f0302 0x24426b88c112ba 0xf641138034808b 0x1c641cd851b1076))) (q (q (w 0x20bc4198045129e 0x1bc41c817f105a 0x23044ae800d031e 0x12ba01ac09109ae) (w 0x94420b804d09e6 0xb6c05488c30882 0x11d40e38103083e 0x2f44b986110f86)) (q (w 0x11942318769107e 0x190400e881108b6 0x135c41788330c86 0x340c0818d0122) (w 0x59a022c8c112ba 0x2b40478a350ba6 0x6340c08045006a 0x20dc4198091001a))))) (q (q (q (q (w 0x23044ae801d1022 0xd602f80ce801b 0x89441d83db0e95 0xf240e485850296) (w 0x23044ae801d1022 0x23e41f9843a808b 0x20f41fe80450d7a 0x23044ae81811366)) (q (w 0x852022c01d1022 0x17e34a80c9035e 0x17c02280650131 0x23044ae8181105e) (w 0x116416801d1022 0x157c22183a50349 0xf244a287030b1e 0x20b4064874b07b6))) (q (q (w 0x8340d782251076 0x2642c2814b00ca 0x204402288310392 0x23044ae8181003a) (w 0x163c45883c8808b 0x25442af83db06be 0x6bc27684430e96 0x1940268073041a)) (q (w 0x160404c85851316 0x52c41d882d0302 0x257400e8811038e 0xa3406587c31182) (w 0x6044d980450592 0x23044ae801d1022 0x17e17a848c808b 0x9ec07d803b0939)))) (q (q (q (w 0xb5201dc01d1022 0x17e00e881100be 0x107410284010415 0x1ae2c081c7050a) (w 0xb6c02480f11311 0x230441b858100d6 0x7440881c7008a 0x13b4046407392ba)) (q (w 0x20440e38073134e 0x236460895d003a 0x2a43ec81e904e5 0x23401f808f8472) (w 0x1cc145841d0006 0x20dc460895d038e 0x1ce00e8811008a 0x20ec2c783d71065))) (q (q (w 0x24040855f041a 0x1c142c083430886 0x210441884b90022 0x3b408180510f06) (w 0xb6c16e803b00be 0x71c039804f04a2 0x23044ae801d1022 0x45a008c045001a)) (q (w 0x1163e1803b813e 0x13b4017404f836e 0x74408818f00e7 0x122c00888c112ba) (w 0x23600f80988103 0x1144ae801d1022 0x74408804f0102 0x11600888c112ba)))))) (q (q (q (q (q (w 0x13e022828b1181 0x269c027825100e5 0x74408848b008a 0x11600888c112ba) (w 0x45a027c28d1181 0x6343e180738202 0x1144188011009e 0x23044ae801d1022)) (q (w 0x20633b8126809f 0x1cc3e1818d0119 0x440228831009e 0x23044ae801d1022) (w 0x63412781608023 0x20b2022c28d0516 0x28c4ae40118022 0x20442f683c0809f))) (q (q (w 0x1ce00880bd003a 0x20ca01cc2f70071 0x20bc05b86d908ca 0x1e6c00880bd0ed2) (w 0x17f432240918972 0xff441e831f0b02 0x40405388310122 0xe43c182db01da)) (q (w 0x1cc41f82a5093a 0x20bc027805f1082 0x6340c0808502c2 0x257400e8811051e) (w 0xe6008800d1182 0x3940c5802312a1 0x8e2c1813f0c8a 0x20ec41983db0b29)))) (q (q (q (w 0x2f43b4879b0c9a 0x344ae83430022 0x10e447e89be809f 0x13c41f84690b86) (w 0x94441e804f8522 0x2dc00e88111182 0x1e6c00880bd0ed2 0x16240cd883a80bf)) (q (w 0xa44006895d08d2 0x2f43cd8769016e 0x3b404040738022 0x191417c82d900e2) (w 0xabc32380070ba6 0x17c4208073107e 0x1d4416806f0e96 0x8c41c81b500ca))) (q (q (w 0x90c006895d106e 0xe4127816504fe 0x10cc00e88111182 0x4ac3cd8769016e) (w 0xba02fc011017a 0x1c600e88110916 0x2f43b480b7009d 0x2102027c79b0022)) (q (w 0x1c4418804f069e 0x1d4416806f0e96 0x9fc4ae84ed036a 0x20f412781650022) (w 0x7440888c104a2 0x594011805f0866 0xe4121827f049e 0x23040068011017a))))) (q (q (q (q (w 0x20dc00e881112ba 0xe413f80988047 0x20444ae88c10022 0x18241a1404f803a) (w 0x17e008800d12ba 0x85c02f81210585 0x594011882f009e 0x204401c8243049e)) (q (w 0x34460895d003a 0x83a006c011017a 0x2f441b813f09da 0x2304008895d001a) (w 0xb6a011c01d1022 0xa9424e8003011e 0x275401182af007e 0x2304008895d038e))) (q (q (w 0x20440068049106e 0x4e424e4023803a 0x160404c869704fe 0x340e3802311c6) (w 0x23044ae801d1022 0x78c24e400d8022 0x1a5c16a8415040a 0x257400e88110392)) (q (w 0x230400682810506 0x364ae85810022 0x2ba008c90d0871 0x289a003c00b000e) (w 0x5740cf40238d2e 0xdc09a88328073 0x13e170800c807f 0x16f202fc64706a9)))) (q (q (q (w 0x1672037c27504d2 0xcea038c641054e 0x190425180710136 0x1d60bd82eb00e7) (w 0xb62040c2ef0461 0x8744ed408585de 0x123a047c1bb05da 0xc241a14091856a)) (q (w 0xbd450486368137 0x8040ea80f88147 0x7400c87f4814f 0x20344c68806815b) (w 0x9f401288cc815f 0x243454440b78132 0xa2a060c46509c2 0x21ac20e829504de))) (q (q (w 0xbb402740c98302 0x2a2064c0c901b7 0x2aa072c0c9031a 0x2942fc810301f6) (w 0x63c276818d01ca 0xb540dd80c900b6 0x342055c0c90376 0x107449685f90392)) (q (w 0x3240c0886b0156 0x862055c18d01ca 0x2ac4e989a709da 0x1a640f182948193) (w 0x3462c0826f040a 0x32606481c70156 0x160410580490151 0x2ac0e380c90006)))))))) (q (q (q (q (q (q (w 0xa9c17682948153 0x2a4022804f04de 0x1c404786b2808b 0x17ac4ec801b0c86) (w 0x13c147824f0486 0x116055886b008a 0x190c124808f0211 0xa8c15682948153)) (q (w 0x32609082948157 0x11400f80bb0105 0x71c02482d28107 0xa0c00f808302de) (w 0x26413780450502 0x2ac02282830192 0x6ec06882d48107 0x11414182810106))) (q (q (w 0xbac02740838512 0x16044358999000e 0x6040c685f90092 0x11404982db0106) (w 0x8142f58052800f 0x1c12182850b02 0x1e022809310d6 0xa1410580490095)) (q (w 0x1c16a82d90b02 0x6a003c1c9008a 0x1a22022c6410c9e 0x12e3218641081e) (w 0x12c0b981810151 0x14e3218753011e 0xc4203ac2a100e9 0x128c10e81bb05da)))) (q (q (q (w 0x14a041c6430c82 0x1d4041814d0446 0x23e18d800080a7 0x160410381a30131) (w 0x282451340938392 0x1140fb40a98c72 0x1dc02489a08157 0x13c41cf84a30436)) (q (w 0x1144b8801f0486 0x12445240bb8502 0xe3410d888300ee 0xa0402289710156) (w 0x94400f80bb002e 0x38a00bc0bb0696 0xa1404c401f8b02 0x1de140858d0042))) (q (q (w 0x1c0411e834902ad 0x190405f828708be 0x86c1a040ab85f2 0x1dc401f87a48177) (w 0x4a409980bb006e 0x1c6404487ec806f 0x1d8c3f0846512ba 0xdc17187eb0fca)) (q (w 0x190403b828112e2 0x2d42c680c50196 0x1b4c060403f84a2 0x117c3f187ed0436) (w 0xb8c3ef40bb802a 0x2aa01fc077007e 0x257400a845f0436 0x14a4171864112e2))))) (q (q (q (q (w 0x146453e853107de 0x90c3218077007e 0x9c06282850502 0x150431a403f8b1a) (w 0x1de25584ad1336 0x104c16c854f0961 0x1dc085814f0c62 0x18b424f804280ef)) (q (w 0xfec03340bf829e 0xb3c16880bf0c76 0x1914127825100ee 0x22404c8015008a) (w 0x841428251008a 0x163406580c50502 0xfe02782e3007e 0x17ac10182cd0675))) (q (q (w 0x1fbc05d87e080cf 0x19c17187e50ec6 0x1140448971006e 0x93c128803f009e) (w 0x8414280b50486 0x163406580c50502 0x13c40e0806c8043 0xcc053853309da)) (q (w 0xe8c1c480f8807f 0x3ac2b4804309da 0x25c40108251039a 0x94401f82810c9a) (w 0xa0432689710486 0xc3c006403f8042 0x113c0c284ec801b 0x9441a1806b0432)))) (q (q (q (w 0xa044b88021050a 0x93c0108003019e 0x257401f80148007 0x1294491815680d7) (w 0x1ac22f821b05e2 0x257414089710042 0x8f425340038006 0x185428d81af071e)) (q (w 0x1294106821b01ba 0x1e54178845f0262 0x543be87ed0fbe 0x5c15e80670fca) (w 0xfc1428243049e 0x13c001828112e2 0x5e0e681aa8007 0x13a001c2e30005))) (q (q (w 0xca001c0030c9e 0xe12010c2af0a66 0xabc010828d0026 0xc121825109e2) (w 0x864c087e48027 0x1904019c2e309ed 0xaac29e403f8106 0x222a033c2510c82)) (q (w 0xe7c0f2821b0156 0x90c128864100ce 0x154176817902e2 0x1faa01fc03f0106) (w 0xb8c3f887ed0afe 0x32c01383b914fa 0x15432085c1119a 0x1f8452c889280cf)))))) (q (q (q (q (w 0x1f943f786b70fc6 0x19c0c984b305c6 0x11dc158855f1246 0x86c05a800302ae) (w 0x147c10681a3035e 0x15401b833d0676 0x13c403882a70ace 0x94432082f11232)) (q (w 0x216a01bc03f0486 0x1c3426b88e106d2 0x147433c859101e6 0x53428983e310d2) (w 0x13e4437834710c6 0x1cc1148223000e 0x9441718015122a 0x4a401b803f0486))) (q (q (w 0x190419d820d067a 0x159c1158344800f 0x90c320833b000e 0x82433a4007807e) (w 0x1d8c010877d0fe2 0x15417187f30fca 0xbbc16e803704a2 0x52c36a840e802b)) (q (w 0x190c32080150456 0xfbc04e4015859a 0x88c0a340218c86 0x7dc12186430042) (w 0x190400382cd002a 0x1712003c037007e 0x13f417186cb0392 0x1c15384f107de)))) (w 0x3c03f0486 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,30),(1,1121499123834839191),(3,9150589469392264159411),(4,1071953480082743435),(5,1026919682631073931),(6,1572911),(7,1153057858948440247),(8,1589819052812451862),(9,633901471628255894625374855340),(11,73148719945286740270612619),(12,12550848672),(13,136354341593271),(14,59),(15,124258371461295),(17,8929070911222122463402),(20,133605495619799),(22,124258371362986),(23,1017933375103950986),(24,8781690611216795689133),(25,140754401370286),(26,589324142983486947894005784722),(27,9335056910129359675571),(28,1116998272919207993),(29,842273747377512595),(30,999919527893885067),(31,8228117154419162112173),(33,133056746307754),(34,17248559287),(37,4624941569227672839207503931998376),(39,192),(41,67404735729001775754248208),(42,14966702233),(43,1040432681274720431),(44,1974465),(45,1094478076094898346),(46,68916963067816319242567830),(47,1139547609419407541),(48,810742502202212376),(49,4807475826508591366795195292188810),(55,133604757184693),(56,8228117154968917893289),(58,8228117154419162128559),(61,11678122127),(62,1121530462130938039),(63,633901773859782870720449020056),(64,9445602263283455467665),(65,8228117154419162079405),(66,869297543829495962),(67,1026919682631098536),(69,1094495120471548039),(70,842269348727021703),(71,55),(72,9445854495652739293365),(73,102816082632846),(74,16174817463),(77,9445696838875630231691),(81,9445872506199938080938),(84,633901773601420353003740119210),(86,12215124022),(87,931005871429744064899861381174),(88,98967590600782),(89,299615645461932318730632953888),(91,6899870498174692081802),(92,16308920494),(94,1515673),(96,284755528844462396549617623062),(97,101167352135815),(102,37783396497493886268317721),(105,2064566),(106,1139547611231748280),(107,1071980970826391691),(109,12685107373),(111,1049458024551973016),(112,309521584070576447957808676896),(115,828762948898177171),(116,56826413432934087280435375),(122,95667310641286),(126,1040432130981740683),(130,119857237680263),(135,1139516821147631786),(136,76472601740338977031028882),(138,9445854480806043885734),(140,139104396050608),(141,77380144655275140125556782),(142,1139544861982597307),(151,136351656640543),(158,121510666264714),(160,623994324130676626219697799335),(161,8154375214670621786268),(162,963872585039691799),(164,64986552030362042404929680),(166,810742502202146832),(168,76473745663680668939722921),(175,1139516820879220896),(176,91819019944070),(178,98416089710726),(180,134702725243055),(181,92918531571846),(183,99515601338502),(190,1089970077414260850),(193,1099011914909573335),(195,34155733468823776454246414),(196,14631256154),(200,12214476879),(201,1139544860908855483),(202,76473524280207944879300780),(203,136353804386393),(206,1153060607593193651),(211,133605830647955),(212,85772108308513),(220,599232499111769452597506064552),(226,8966144560948835467414),(231,1094502817254269129),(232,74961592138866218084008086),(233,1139547611231649980),(236,77380403143911792570761396),(237,1026919682966642856),(239,131951059804241),(249,1523790),(251,1153060059179655342),(264,9445602261084432310432),(265,601708682971479263127449272524),(266,1040432681274704047),(281,138553297944777),(288,33853944681719847509622818),(292,8228076619823022727334),(299,9445602263833211240481),(303,9298163401634934923350),(306,1139547611231781084),(307,1085473625216540847),(313,129754184671371),(318,102816284008602),(329,1139541010403442861),(330,1080962878159519856),(333,1121502422369714342),(345,1153027619626918041),(351,9150422813660022513722),(355,2535600816102142132265419658395682),(369,47),(389,828762946549137542),(394,74051171000361621958098976),(395,9445602261084834889885),(396,16107618416),(400,5192923331459193775044723643687080),(403,8412544060560386654376),(408,299615645646426783814875996192),(415,8744797145060078903469),(417,17181687983),(436,106390084321065885076029457),(437,136355885326525),(438,1139516820946280621),(457,1153060608666968245),(460,1117024664621220008),(461,255044967790932805512935505942),(468,8929061902373466046630),(470,1153027619090047121),(472,1491040),(473,633900564749477784462659281063),(475,76472970675220451356410024),(481,76473745663680668939780273),(482,140752992321711),(483,103916131229862),(487,1135039063399170220),(495,36574286124867380446691360),(498,1094495120404332698),(499,76171477310752275358351477),(501,9445872482560169648304),(502,16107839632),(503,124806650757288),(526,8412557571359201657000),(530,15436562534),(533,103366643605651),(535,1094495120471548102),(538,8929264569304701395113),(547,599229478014840648822615654546),(559,1139516821147680944),(568,1017936125963354250),(574,1139540462862344379),(575,9445849990953465929901),(578,9334921798841600958624),(579,9150589446846235230297),(589,633900564749477784462659281046),(593,9445602263284059594925),(596,8966117539901095993546),(605,85771571437601),(606,1090001967546941610),(625,1117010367815032890),(627,69823878667341090608521391),(630,16242229475),(631,911196411325873973292039536657),(632,1026919683100868776),(640,8228229740560817389706),(641,103366643802266),(647,16644522104),(656,133606166700245),(657,1523808),(661,1085473625686343855),(662,9298249016208954138736),(669,16107651184),(671,828762948898070675),(673,13577312602188029493265),(674,13208413754460270772294),(676,102266662387880),(689,1044962122311065775),(690,633900262407333437754310000808),(693,9298276039463033012434),(695,4868347815632005959108420971462688),(698,8486331036855090684078),(707,981904030141407383),(716,77380440032895240448180391),(717,9335137990867450216649),(719,1094478076094881962),(733,9445602256686251507869),(740,9445602261634188157085),(743,1491022),(744,15436529766),(749,13872496542763753201720),(754,103366643810479),(784,1044962119425318983),(816,968375087236792473),(817,3481969),(828,36574286156395326617550880),(831,133605831188693),(832,133605831123122),(833,9445602263833748349104),(839,601707171482019217629267410998),(852,1121529911972389045),(856,15973785818),(857,71939498793112749145948328),(860,103366643761299),(866,1071986468854644940),(869,7121276478999942758446),(874,1153054011731779760),(885,36574175493945280184918033),(886,12987016787981905813536),(888,76473487157030168680571050),(905,12765709898993713274909),(908,279805582297415733729370046486),(909,9445602263833748152473),(917,851282596369686674),(939,9298248963432396005392),(957,1139544311555875029),(962,98967590600734),(999,133606166700233),(1086,100067639132328),(1088,3383655),(1090,3449209),(1095,1026940026482163865),(1102,13872496542763753201752),(1103,17181761758),(1105,29319845686895725909377038),(1106,1139516821147566234),(1107,34156139337732942207516704),(1108,824256599686439062),(1116,828762948495417479),(1118,130854568697931),(1124,1094477525801844870),(1132,8929066404872709161106),(1136,3514721),(1141,3383643),(1152,819735405792378934),(1156,1139536064883155144),(1159,3416445),(1164,140754468774076),(1167,1523894),(1168,1491118),(1169,103366643654795),(1173,9445602263284059619501),(1175,103366643826827),(1178,34156139369260888915304480),(1182,1139547611231699122),(1187,1094498968963571890),(1192,1044962120432017583),(1194,12483674158),(1195,1523886),(1215,73450582456316567458594962),(1220,130857051578507),(1221,130857051480203),(1227,36574175471427282584936465),(1228,1071960626908471438),(1235,1040432681274695830),(1239,999917328870465671),(1255,633900260636220797006654996632),(1257,1094477526070509718),(1260,1121502422705299632),(1264,8966117539351138853014),(1267,1153058410180837545),(1270,999919527894032538),(1274,1026941125792456904),(1275,1121521666105204940),(1278,1139541013155184840),(1285,299615645461932312132019552281),(1289,1099011914909311159),(1295,1153060607593242797),(1297,140753462059223),(1299,8929070911221921120426),(1303,140752857792632),(1322,9445854495651665469621),(1325,103366643826861),(1336,14020088512500852293692),(1347,34155991763778151360233489),(1350,9445872510050443428021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1872411 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x17b41558a2f0025 0x190401f8037000e 0x1d40c08326800f 0x28bc49580330027) (w 0x1c14d86410bda 0x10ac07a40158556 0x541788021925e 0x24ac14580c30026)) (q (w 0x17b4155829b145e 0xa2a00ac0070c82 0x8600380c30042 0x4c01082f10065) (w 0x1c14486411256 0x21ac1b4814c8043 0x8ac114885b0262 0xb6c00481030f52))) (q (q (w 0x238401d8161038e 0x1e3425f8a710e6e 0xa2432182dd05de 0x284c0be80c30516) (w 0x1904495817b09f2 0x13f408e887102ea 0x21bc17187e909fe 0x24074833a8013)) (q (w 0x8443182e30fd2 0x2600a80070c82 0x190c320822b0da9 0x334040878c8043) (w 0x84435899700a6 0x21c4365856310d2 0x284c08e82e307ce 0x13f443788630ee6)))) (q (q (q (w 0x13e427f817909f6 0xaa414880150c82 0x5600482a70542 0x12c043832505a9) (w 0x8615382a10106 0x296a019c2e30d95 0x54010803305da 0x12f2003c009000e)) (q (w 0x9b4144805703f2 0x190c2ee839307d6 0xc9a004c6410c6e 0x288c014401586da) (w 0xc52010c6430c82 0x65c12b80150522 0x76400a82a90042 0x18dc31d84b30012))) (q (q (w 0x26320891900e2 0x88c0c082a70491 0x1acc1928326802b 0xbfc2a440338c86) (w 0x1c00480150606 0xbfc00a80328013 0x18201bc4fd0606 0xaa414a814d0dd6)) (q (w 0xc9c106822b0452 0x229a01dc6430d66 0x4a42af803f83be 0x57c1f58229041a) (w 0x12cc00480370a56 0x19041508289033a 0x2401b852b0a76 0x18a025c2a1000e))))) (q (q (q (q (w 0x27c04b82790c5a 0x91429f828b02ae 0x47c0a440538616 0xb44c484d9008e) (w 0x177413b84ed01ae 0xb632186410c72 0x9e408980d902ad 0xb6145802d0c5a)) (q (w 0xb40ce84b3007d 0x14c0c7820d0252 0x12c0c6852b03f2 0xa8432083eb0452) (w 0x157c038803b02be 0x14ec004803709fa 0x13f401d82a10a56 0x2401b80710abe))) (q (q (w 0xcc440a402d800e 0xde4108823057e 0x2600485710059 0x24016c0070a1d) (w 0xd0411484ba8013 0x6a409486410552 0xfe09b87848077 0x18438d86b10065)) (q (w 0x16ec2458643007e 0x19040948211062e 0x1522019c9550076 0x190410883170b76) (w 0x542a4403f92aa 0x61c3108820808f 0x150c034851b0a3a 0x1d241068823102a)))) (q (q (q (w 0xbf40a9833b0a56 0x11c1508641007e 0x12d426e86e30cc6 0xb4019801d1052) (w 0xfe00389550012 0x15c19d852b0add 0x1c320824700de 0xb1c120404b8542)) (q (w 0x187c17381a10756 0x3841fc83df0be2 0x124402588250b86 0x1e0438980ef07e2) (w 0x204c023825d007e 0x243c36e88eb0f7a 0x137437088850dbe 0xcc00e8829096a))) (q (q (w 0x1c4aa8009005a 0xfe003801d0f32 0xcec410820d0165 0x16413489a71046) (w 0x138c40a8661018e 0x20a425a803f057e 0x190402382a1003a 0x2554004802d0066)) (q (w 0x9cc03c403f800e 0xcec0aa81e91332 0x12e15488b90682 0x8743218641057e) (w 0x19040254053800e 0x1242025c21d0c86 0xcec3c080ef117a 0x87432186410b92)))))) (q (q (q (q (q (w 0x15b401b40618f32 0x6fc2ac855f067e 0x190c0778491072e 0x11fc5058822806f) (w 0x6fc102818f1042 0x1e041d6874907b2 0x1d9c0308291006e 0x190440a87990096)) (q (w 0x1b74475821d0c86 0x20a425a805309ba 0x240168033007e 0xce00e800712aa) (w 0xde10e86430061 0x138c4118367030d 0x744108817102a 0x7a44cc856500ca))) (q (q (w 0x19042e4833b0076 0x87400380150c86 0x4426e401589ae 0x1d9c0a2813706ce) (w 0x208440b8799102a 0x4a42dd803a8023 0xaa400a403f8c82 0x135c00e84e30022)) (q (w 0x190c01880070312 0x282c3b34015843a 0x208c14882a903be 0x208402c85c9075a) (w 0x5425f80370f02 0xb4019803f1052 0x7bc00386410012 0x1bb440a4015803a)))) (q (q (q (w 0x1704311873711c2 0x16425f83b31046 0xb7401f88290f02 0x27641b685c90492) (w 0x190400e80150556 0x1c291821d000e 0xc60038522802b 0x15bc40c84d709c5)) (q (w 0x240a04037803a 0x91c24d868309da 0x269c133826d04d2 0x190c320828d0516) (w 0xfe1508031002a 0xb4019822b006d 0xde01881ef000e 0x24420480dd01bd))) (q (q (w 0x135c32086a914aa 0x205438c88168097 0x452029c01d1046 0x13b4029845b0282) (w 0x190c32084d70096 0x8ac0188015000e 0x4a401f80b5006e 0xacc38987808097)) (q (w 0x30436e876711d6 0x205c1fe83e306d2 0x20a440c87490f32 0x743208823104a) (w 0x1aa42c38a5480a7 0xc4003864100a6 0xfc114822b016a 0x13b40a040538252))))) (q (q (q (q (w 0x112c22286a9022a 0x190c320804b00a6 0xfc01b822b002a 0x37403f404b8252) (w 0x190402f85e3088a 0x14c025842480a7 0xa84003832b006e 0x1092025c129007e)) (q (w 0x1640ef4053800e 0x2054008839b02aa 0x205c2718781097e 0x1c094801d1052) (w 0xcec17e80530062 0x2d4320804b07d6 0x1662008c2a1007e 0x9d41e3801100b2))) (q (q (w 0x1904150804b0676 0x217424380e08023 0x1f4016803310c2 0x1114063825f00de) (w 0x4421984d70896 0xcec16e82fd04ea 0x7bc320804b07d6 0x4a401f82a10062)) (q (w 0xd5c1df84468023 0x13426c8559079e 0x3f4024800903f6 0x31c06e816f022a) (w 0xc400a86411172 0x85411580e7007e 0x15c123818f0c86 0x14b2019c2a10022)))) (q (q (q (w 0x77c33c8757150e 0x146c018802d032e 0x20542778748805b 0x13843718663003a) (w 0xb403e845b03be 0x146428d85470c6e 0x33c01a802712a2 0x139c01880070c82)) (q (w 0x8ac10680e702f6 0xcc02b824704da 0x8541148129007e 0xa84008818f0c86) (w 0x8cc020811e804f 0x241cc80fd0092 0x32c4a8811502de 0x9c26b844f088a))) (q (q (w 0x8a4135803302ae 0x15c27380e70456 0xfc008818f042a 0x5ec0b980310c82) (w 0x166401b40098542 0xec1e3827509ce 0xc5c08d8341067a 0x19040bd82a10012)) (q (w 0x26018801503de 0x17b41558a2f064d 0x5400380468023 0x1c4ab40098012) (w 0x5441d440158012 0x192c31d40278346 0x128c0098342805b 0x11418e88470fbe))))))) (q (q (q (q (q (q (w 0x4e1418001009e 0xa6c018c015001d 0xc2019c04f008a 0xc602780450006) (w 0x7cc01880130065 0x4e000831b0ff6 0x22940ce810d0285 0xc6178864b021e)) (q (w 0xa2c25181810839 0x2c2019c045051a 0xaac153800f0106 0x4c42380330542) (w 0x1f7c02785cf008a 0x7440a8001063a 0x3e02283428003 0xa84003889f0ae9))) (q (q (w 0x4e02283eb0486 0x1bc2001c0030519 0xc144403382ee 0xd602c804e8007) (w 0x64400040378632 0xee26b84a88003 0xc8201fc5d50b71 0x190405440418c8e)) (q (w 0x5e4918016808f 0x652020c2a50081 0x1ec01540498b02 0x6e00a801a8057) (w 0x13f443680290c69 0xbfc546404b89fe 0xbc448c83b6809b 0x1404358800a80a7)))) (q (q (q (w 0xaac013400b8c86 0x10d2013c1730036 0x6c155853101aa 0x114008801a80af) (w 0x9e02b80268023 0x104008836d0371 0x6c15583c3004e 0xaac22f8956804f)) (q (w 0x3e00a800f0036 0x2602280090685 0x1140138015113d 0x127c09e4015801e) (w 0x79423e8043002e 0x76c00888a500b6 0x68c32281fd0026 0x5400182f1000e))) (q (q (w 0xaac2f68a2f001e 0x1140fb80450036 0x34a001c0950012 0x13c001891f0326) (w 0xbc4c58092800f 0x262c10380b88013 0xf3c0f281e108e2 0xd5c26b86c50ef6)) (q (w 0x3e01a86810c86 0x190417c82930c75 0x4e001804e8023 0x9542df401581a6) (w 0x7a42784017881a 0x6e49e81d304ca 0x279a013c013123d 0x175401f801b087a))))) (q (q (q (q (w 0x169c00a804b0042 0x1a00dc64109ae 0x2402a402f8042 0x10632184d7004e) (w 0x135c00a8111009d 0xaa021c027002e 0xae11181a3035a 0x4641f6839513f9)) (q (w 0xac19d81b30362 0x5ac02789cf02a6 0x10c17d863b125e 0x12c00780210082) (w 0x190426b85a7002a 0x112c00d8027002e 0x3e01785b50892 0x16d400788a913a5))) (q (q (w 0x3e013844b005e 0x3c00bc0b90b7d 0x9c26b86430012 0x135c3218008801f) (w 0x10f400b4009804e 0x13c2004c00f0012 0x44005400f943e 0x9c0048641001e)) (q (w 0x19042d380150096 0x1a004c02109ae 0x2e00480210b66 0x2c0e180db05a9) (w 0x247a004c00907de 0x24013400b8006 0x5c402480268013 0x2482004c04f0012)))) (q (q (q (w 0x24027800f8006 0x26027800301a6 0x2401785dd01a5 0x41446c40098026) (w 0x232413e4005800a 0x5e175859e8023 0x6e29087cf06b9 0x86395836b0b79)) (q (w 0x13c001808f1015 0xe5c25988a28057 0x1212017c4b10956 0x72400f8a270062) (w 0x94046401f8006 0xc617885e4804b 0x5a020c9470055 0x88c10e80530392))) (q (q (w 0x7a00bc64b0062 0x192c04d403185e2 0x227a021c2f10a06 0x10c0b280050932) (w 0xb5435c803109da 0x64c28181c9021a 0x121400b82f10006 0x5a4325822300a6)) (q (w 0x16325822300a6 0x1419d81c90045 0x5c32582f10006 0x140dd8032800b) (w 0x160078003002e 0x5e3d88013025d 0xaa011c40b0055 0x95401540318b7a)))))) (q (q (q (q (q (w 0x10e1f2802a8067 0xaa022c5a709d9 0x19fc01540498ad6 0x14e217802a8097) (w 0xaa02ac97f0055 0x22c01540578d1e 0x16e0c1802a80b3 0xaa02fc1c50055)) (q (w 0x74c0154061839e 0x19e2d38a2680c7 0xaa034c1a70055 0xec01540298052) (w 0x1ae109802a8077 0x11a01fc03f0055 0x13401540478b4e 0x26004802a809b))) (q (q (w 0xaa00fc5a7003d 0x84015401b8036 0x46008802a8043 0x13a015c9e10055) (w 0x1601380d3000a 0xea036c1290159 0xc2e8406f8742 0x13942e0805a80e3)) (q (w 0xd7c4038545113a 0x14e402805300d6 0x47431b80a10041 0x24d42e0855f0062) (w 0xe428e889d0c96 0x223c40380af0ff6 0x166c40480530036 0x1304262802300ba)))) (q (q (q (w 0x1b7444088051212 0x12cc26e86e1110a 0x17a00dc80d00da 0x15402080690142) (w 0xb6016804e8043 0xb431485410c89 0x104167805b0076 0x2440280210956)) (q (w 0x2402016c0150046 0x27dc02c8039807a 0xcc011800913da 0x14e40280210082) (w 0x1454403889d006d 0x1841b7880d110a 0x1374484803f0dc2 0x26bc22d8801002a))) (q (q (w 0x1b4081805700b2 0x201401080230012 0xfe259805b0b82 0x2402c845b0035) (w 0x12c02980491002 0x8c00480390046 0x201401080410066 0x1f5a010c02d007e)) (q (w 0x963cb8025063a 0x940e88429000d 0x201403789f7111e 0x9602c80090046) (w 0x9400ec01d0fe9 0xe0c21489f4804b 0x29422c802b0062 0x1440128901013e))))) (q (q (q (q (w 0x24402803b0956 0x242400a40258046 0x1352016c805004a 0x200421381070036) (w 0xb41a8847b08b6 0x3200dc009004a 0x2dc2a887d7010a 0x10c0178065007a)) (q (w 0x8400d877f01fe 0x1b43fd880107ae 0x24012835100ba 0x7401688050046) (w 0x72006c0351012 0x16404f8901007a 0x8c004800d0056 0x1f5c00880268037))) (q (q (w 0x10c1d28797063a 0x3600680590036 0x7a008c013006d 0x3c00a82f1008a) (w 0x137c1d840138016 0x12cc2c7870d11c2 0x19c05180470abe 0xf142f281c9041a)) (q (w 0x3c00880010026 0x4a400a82f10c96 0x2e001800b0032 0x5c41b680bd0581) (w 0x22142ed400f8006 0x162c22f87070522 0x5c43e851d0446 0x1342e0855f001e)))) (q (w 0x1c4003847d00c6 0x2400683c50052 0x14000864b05e2 0xc00a8011011e) (w 0x247c00189210016 0x4f0006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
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
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4041 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1168,Z2080,Z3112⟩,⟨Z359,Z1370,Z2265,Z3493⟩,⟨Z663,Z1540,Z2594,Z3823⟩,⟨Z948,(R u98 Z1826 98),(R u127 (R u117 Z2847 117) 127),Z3945⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4059,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1212,(R u98 Z2148 98),(R (R Z3199 u61 61) u64 64)⟩,⟨(R u65 Z446 65),Z1421,Z2313,Z3633⟩,⟨(R u31 Z727 31),(R u31 Z1612 31),Z2654,Z3860⟩,⟨(R u18 Z985 18),(R u117 Z1886 117),Z2909,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4078,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1256,Z2200,(R u127 Z3251 127)⟩,⟨Z541,Z1444,Z2361,Z3706⟩,⟨Z790,(R Z1657 u95 95),(R u117 Z2729 117),(R Z3897 u79 79)⟩,⟨Z1057,(R u98 Z1949 98),Z2965,Z3987⟩⟩,⟨⟨⟨Z287,Z4132,Z287,Z287⟩,(R u18 Z1299 18),Z2228,Z3333⟩,⟨Z610,Z1510,(R (R Z2460 u47 47) u64 64),Z3760⟩,⟨(R u82 (R u65 Z859 65) 82),Z1751,Z2767,Z3921⟩,⟨(R u82 Z1109 82),Z2028,Z3003,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4046,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1180 u95 95),Z2096,Z3116⟩,⟨Z388,(R (R Z1389 u95 95) u123 123),(R Z2275 u112 112),Z3553⟩,⟨Z674,Z1552,(R (R Z2620 u55 55) u59 59),Z3829⟩,⟨Z952,(R u98 Z1836 98),Z2878,Z3951⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4064,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1216,(R u98 Z2157 98),Z3214⟩,⟨(R u65 Z452 65),Z1426,(R Z2323 u125 125),Z3649⟩,⟨Z777,Z1645,Z2678,Z3866⟩,⟨(R u82 Z1000 82),Z1905,(R (R Z2933 u59 59) u61 61),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4110 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1267,Z2207,(R u127 Z3292 127)⟩,⟨Z554,(R u31 Z1450 31),Z2374,Z3719⟩,⟨Z795,(R u34 (R u1 Z1669 1) 34),(R u117 Z2736 117),Z3902⟩,⟨(R u117 Z1064 117),(R (R Z1983 u47 47) u55 55),Z2971,Z3998⟩⟩,⟨⟨⟨Z309,Z4142,Z309,Z309⟩,(R u82 Z1319 82),Z2233,Z3341⟩,⟨Z616,Z1521,(R Z2513 u53 53),Z3764⟩,⟨(R u18 (R Z900 u2 2) 18),Z1764,(R u117 Z2781 117),Z3925⟩,⟨(R u82 Z1120 82),(R (R Z2058 u103 103) u112 112),Z3016,Z4027⟩⟩⟩,⟨⟨⟨⟨Z88,Z4050,Z88,Z88⟩,Z1191,(R Z2112 u97 97),(R Z3120 u123 123)⟩,⟨Z405,Z1394,(R (R Z2300 u47 47) u61 61),Z3603⟩,⟨Z707,(R u63 (R u31 Z1563 31) 63),(R Z2641 u123 123),Z3833⟩,⟨Z962,(R u98 Z1840 98),(R (R Z2884 u55 55) u64 64),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z185,Z4069,Z185,Z185⟩,Z1223,Z2166,Z3222⟩,⟨(R Z509 u66 66),Z1430,(R Z2328 u125 125),Z3665⟩,⟨Z781,Z1649,Z2682,Z3875⟩,⟨(R u82 Z1010 82),Z1929,Z2946,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4115 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1274,(R Z2217 u123 123),(R u127 Z3299 127)⟩,⟨(R Z561 u79 79),Z1490,(R Z2378 u112 112),Z3733⟩,⟨Z815,(R u98 Z1735 98),(R u117 Z2745 117),(R Z3909 u112 112)⟩,⟨Z1076,Z2014,Z2989,Z4012⟩⟩,⟨⟨⟨Z320,Z4152,Z320,Z320⟩,(R u82 Z1329 82),Z2241,Z3424⟩,⟨Z625,Z1530,(R u34 (R u18 Z2551 18) 34),Z3784⟩,⟨(R u82 Z906 82),Z1782,(R u117 Z2788 117),(R Z3931 u112 112)⟩,⟨(R u31 Z1131 31),Z2064,(R (R Z3092 u59 59) u64 64),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4055,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1202,(R u34 Z2122 34),Z3177⟩,⟨(R u65 Z437 65),Z1410,Z2306,Z3617⟩,⟨Z719,(R u63 (R u31 Z1571 31) 63),(R Z2646 u123 123),Z3848⟩,⟨Z966,Z1854,Z2901,(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z194,Z4073,Z194,Z194⟩,Z1227,(R (R Z2195 u47 47) u59 59),(R Z3226 u125 125)⟩,⟨Z522,Z1437,Z2339,Z3680⟩,⟨Z785,(R Z1653 u95 95),Z2696,Z3879⟩,⟨Z1023,(R u98 Z1938 98),(R (R Z2959 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨Z262,(R Z4124 u112 112),Z262,Z262⟩,Z1285,(R Z2222 u123 123),Z3319⟩,⟨Z592,(R (R Z1497 u95 95) u125 125),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3739⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1740 98),(R (R u117 Z2750 117) u125 125),Z3916⟩,⟨(R u18 Z1094 18),Z2020,Z2995,Z4018⟩⟩,⟨⟨⟨(R (R Z348 u79 79) u103 103),Z4167,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1337,Z2253,Z3467⟩,⟨Z651,Z1535,(R u98 (R u82 Z2577 82) 98),Z3791⟩,⟨(R u82 Z912 82),Z1799,(R u127 (R u117 Z2834 117) 127),(R Z3940 u79 79)⟩,⟨Z1156,Z2070,Z3108,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4042,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1176 u95 95),Z2083,Z3113⟩,⟨Z361,Z1375,Z2269,Z3495⟩,⟨Z664,Z1541,(R (R Z2615 u55 55) u59 59),Z3826⟩,⟨Z949,(R u98 Z1827 98),(R u127 Z2850 127),Z3946⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4061,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1213,(R u98 Z2151 98),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u65 Z447 65),Z1423,Z2315,Z3635⟩,⟨(R u31 Z736 31),(R Z1632 u64 64),Z2655,Z3861⟩,⟨(R u82 Z997 82),(R u117 Z1888 117),Z2910,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4088,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1262,Z2201,(R u127 Z3260 127)⟩,⟨Z542,Z1446,Z2362,Z3708⟩,⟨Z791,(R u34 (R u1 Z1663 1) 34),(R u117 Z2730 117),Z3899⟩,⟨(R u117 Z1058 117),(R u98 Z1950 98),Z2966,Z3988⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4134 u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1303 18),Z2229,Z3335⟩,⟨Z612,Z1516,(R Z2461 u64 64),Z3761⟩,⟨(R u82 (R u65 Z862 65) 82),Z1752,Z2768,Z3922⟩,⟨(R u82 Z1113 82),Z2031,Z3004,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4047,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1181 u95 95),Z2102,Z3117⟩,⟨Z400,(R (R Z1390 u95 95) u123 123),Z2276,Z3582⟩,⟨Z697,(R u63 (R u31 Z1557 31) 63),Z2624,Z3830⟩,⟨Z953,(R u98 Z1837 98),(R (R Z2880 u55 55) u64 64),(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z139,Z4065,Z139,Z139⟩,Z1217,(R u98 Z2158 98),Z3217⟩,⟨Z471,Z1427,(R Z2325 u125 125),Z3651⟩,⟨Z778,Z1646,Z2679,Z3868⟩,⟨(R u82 Z1007 82),(R u34 Z1911 34),(R (R Z2934 u59 59) u61 61),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4111 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1268,Z2209,(R u127 Z3294 127)⟩,⟨Z558,(R Z1472 u61 61),Z2375,Z3721⟩,⟨Z796,(R u34 Z1719 34),(R u117 Z2738 117),Z3903⟩,⟨(R u117 Z1065 117),(R (R Z1984 u47 47) u55 55),Z2972,(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z310,Z4146,Z310,Z310⟩,(R u82 Z1322 82),Z2235,Z3368⟩,⟨Z617,Z1527,(R u117 Z2525 117),Z3765⟩,⟨(R u82 Z901 82),Z1769,(R u117 Z2782 117),(R Z3928 u103 103)⟩,⟨(R u82 Z1121 82),(R (R Z2059 u103 103) u112 112),Z3017,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4051,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1192,(R Z2114 u97 97),(R Z3121 u123 123)⟩,⟨(R u1 Z417 1),Z1400,(R (R Z2302 u47 47) u61 61),Z3613⟩,⟨Z710,(R u63 (R u31 Z1566 31) 63),(R Z2642 u123 123),Z3837⟩,⟨Z963,(R u98 Z1841 98),Z2896,(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z187,(R Z4070 u112 112),Z187,Z187⟩,Z1224,Z2170,Z3223⟩,⟨(R Z510 u66 66),Z1432,Z2329,Z3668⟩,⟨Z782,Z1650,Z2691,Z3876⟩,⟨(R u82 Z1011 82),(R u98 Z1932 98),Z2947,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4117,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1277,(R Z2219 u123 123),(R Z3316 u112 112)⟩,⟨(R Z564 u79 79),(R Z1494 u95 95),(R Z2379 u112 112),Z3735⟩,⟨Z817,(R u98 Z1736 98),(R (R u117 Z2747 117) u125 125),Z3911⟩,⟨(R u18 Z1087 18),Z2016,Z2990,Z4014⟩⟩,⟨⟨⟨Z329,Z4162,Z329,Z329⟩,(R u82 Z1331 82),Z2242,Z3458⟩,⟨Z628,Z1532,(R u34 (R u18 Z2557 18) 34),Z3786⟩,⟨(R u82 Z907 82),Z1792,(R u117 Z2789 117),Z3933⟩,⟨(R u31 Z1134 31),Z2065,(R (R Z3093 u59 59) u64 64),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4056 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1203,(R u34 Z2125 34),Z3194⟩,⟨(R u65 Z440 65),Z1413,Z2307,Z3619⟩,⟨Z720,(R u63 (R u31 Z1572 31) 63),Z2647,Z3854⟩,⟨Z970,Z1867,Z2906,(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4075,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1228,(R (R Z2196 u47 47) u59 59),(R Z3227 u125 125)⟩,⟨Z525,Z1438,Z2341,Z3682⟩,⟨Z786,(R Z1654 u95 95),Z2697,Z3881⟩,⟨Z1051,(R u98 Z1942 98),(R (R Z2960 u123 123) u125 125),Z3984⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4126,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1286,Z2223,Z3325⟩,⟨Z596,(R (R Z1499 u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3756⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1742 98),(R (R u117 Z2751 117) u125 125),Z3917⟩,⟨(R u82 Z1103 82),Z2021,Z2997,Z4019⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1341,Z2257,Z3488⟩,⟨Z652,Z1536,(R u98 (R u82 Z2583 82) 98),Z3810⟩,⟨(R u82 Z914 82),(R u34 Z1800 34),(R u127 Z2837 127),Z3942⟩,⟨Z1158,Z2074,Z3109,(R Z4038 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1177 u95 95),Z2089,Z3114⟩,⟨Z377,Z1381,(R Z2270 u112 112),Z3496⟩,⟨(R Z666 u79 79),Z1542,(R (R Z2616 u55 55) u59 59),Z3827⟩,⟨Z950,(R u98 Z1828 98),Z2859,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4062,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1214,(R u98 Z2152 98),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u65 Z449 65),Z1424,Z2317,Z3639⟩,⟨(R u31 Z741 31),Z1643,Z2664,Z3862⟩,⟨(R u82 Z998 82),(R u117 Z1898 117),Z2911,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4104 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1264,Z2203,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩,⟨Z546,Z1447,Z2363,Z3716⟩,⟨Z792,(R u34 (R u1 Z1666 1) 34),(R u117 Z2732 117),Z3900⟩,⟨(R u117 Z1059 117),(R (R Z1979 u47 47) u55 55),Z2968,(R Z3994 u103 103)⟩⟩,⟨⟨⟨Z300,(R Z4139 u112 112),Z300,Z300⟩,(R u18 Z1306 18),Z2230,Z3337⟩,⟨Z614,Z1519,Z2488,Z3762⟩,⟨(R u82 (R u65 Z864 65) 82),Z1754,(R Z2776 u53 53),Z3923⟩,⟨(R u82 Z1115 82),Z2053,Z3013,(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,Z2106,(R Z3118 u123 123)⟩,⟨Z402,(R (R Z1392 u95 95) u123 123),(R (R Z2297 u47 47) u61 61),Z3593⟩,⟨Z701,(R u63 (R u31 Z1560 31) 63),Z2630,Z3831⟩,⟨Z960,(R u98 Z1838 98),(R (R Z2881 u55 55) u64 64),Z3954⟩⟩,⟨⟨⟨Z173,(R Z4067 u103 103),Z173,Z173⟩,Z1218,(R u98 Z2160 98),Z3220⟩,⟨Z472,Z1428,(R Z2326 u125 125),Z3656⟩,⟨Z779,Z1647,Z2680,Z3873⟩,⟨(R u82 Z1008 82),(R u34 Z1912 34),(R (R Z2935 u59 59) u61 61),(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4112 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1271,Z2211,(R u127 Z3295 127)⟩,⟨(R Z559 u79 79),Z1478,(R Z2376 u112 112),Z3722⟩,⟨Z797,(R u34 Z1723 34),(R u117 Z2739 117),(R Z3906 u103 103)⟩,⟨(R u117 Z1069 117),Z2011,Z2977,Z4002⟩⟩,⟨⟨⟨Z315,Z4148,Z315,Z315⟩,(R u82 Z1323 82),Z2236,Z3380⟩,⟨Z618,Z1528,(R Z2538 u97 97),Z3773⟩,⟨(R u82 Z902 82),Z1780,(R u117 Z2783 117),Z3929⟩,⟨Z1126,(R (R Z2061 u103 103) u112 112),Z3071,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4053 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1198,(R Z2115 u97 97),(R Z3122 u123 123)⟩,⟨(R u1 Z421 1),Z1401,Z2303,Z3614⟩,⟨Z713,(R u63 (R u31 Z1568 31) 63),(R Z2644 u123 123),Z3839⟩,⟨Z964,Z1850,Z2898,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4071,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1225,(R (R Z2191 u47 47) u59 59),(R Z3224 u125 125)⟩,⟨Z512,Z1433,Z2332,Z3670⟩,⟨Z783,Z1651,Z2693,Z3877⟩,⟨(R u82 Z1012 82),(R u98 Z1936 98),Z2948,Z3981⟩⟩,⟨⟨⟨Z244,Z4122,Z244,Z244⟩,Z1280,(R Z2220 u123 123),Z3317⟩,⟨Z565,(R (R Z1495 u95 95) u125 125),(R Z2381 u112 112),Z3737⟩,⟨Z820,(R u98 Z1737 98),(R (R u117 Z2748 117) u125 125),Z3914⟩,⟨(R u18 Z1089 18),Z2017,Z2992,Z4016⟩⟩,⟨⟨⟨Z332,Z4163,Z332,Z332⟩,(R u82 Z1332 82),Z2245,Z3460⟩,⟨Z634,Z1533,(R u34 (R u18 Z2560 18) 34),Z3787⟩,⟨(R u82 Z909 82),(R (R Z1794 u97 97) u103 103),Z2794,Z3938⟩,⟨(R u31 Z1137 31),Z2067,(R (R Z3094 u59 59) u64 64),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4057,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1210,Z2140,Z3195⟩,⟨(R u65 Z441 65),Z1414,Z2309,Z3620⟩,⟨Z721,(R u63 (R u31 Z1573 31) 63),Z2652,Z3858⟩,⟨(R u18 Z981 18),(R Z1875 u53 53),Z2907,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4076,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1231,Z2197,(R Z3228 u125 125)⟩,⟨Z531,Z1439,Z2343,Z3683⟩,⟨Z787,(R Z1655 u95 95),Z2699,Z3895⟩,⟨Z1052,(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4130,(R Z273 u2 2),(R Z273 u2 2)⟩,Z1288,Z2224,Z3327⟩,⟨Z598,Z1500,(R (R Z2458 u47 47) u64 64),Z3758⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R u117 Z2752 117) u125 125),Z3918⟩,⟨(R u82 Z1107 82),Z2025,Z2998,Z4020⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u31 Z1342 31),Z2258,Z3489⟩,⟨Z653,Z1538,(R u98 (R u82 Z2586 82) 98),Z3813⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1803 34),(R u127 Z2841 127),Z3943⟩,⟨Z1162,Z2076,Z3110,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1179 u95 95),Z2093,Z3115⟩,⟨Z378,(R Z1388 u95 95),(R Z2271 u112 112),Z3546⟩,⟨Z671,Z1551,(R (R Z2619 u55 55) u59 59),Z3828⟩,⟨Z951,(R u98 Z1829 98),Z2872,Z3950⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4063,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1215,(R u98 Z2154 98),(R Z3203 u64 64)⟩,⟨(R u65 Z450 65),Z1425,Z2320,Z3641⟩,⟨(R Z746 u47 47),Z1644,Z2665,Z3863⟩,⟨(R u82 Z999 82),(R (R Z1900 u97 97) u103 103),Z2912,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4107 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1265,Z2205,(R u127 Z3291 127)⟩,⟨Z548,(R u31 Z1448 31),Z2365,Z3718⟩,⟨Z793,(R u34 (R u1 Z1668 1) 34),(R u117 Z2733 117),Z3901⟩,⟨Z1063,(R (R Z1982 u47 47) u55 55),Z2969,Z3996⟩⟩,⟨⟨⟨Z308,(R Z4140 u112 112),Z308,Z308⟩,(R u82 Z1316 82),Z2231,Z3339⟩,⟨Z615,Z1520,(R Z2511 u53 53),Z3763⟩,⟨(R u82 (R u65 Z866 65) 82),Z1763,(R Z2778 u53 53),Z3924⟩,⟨(R u82 Z1119 82),Z2056,Z3015,Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4049,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1189,Z2109,(R Z3119 u123 123)⟩,⟨Z403,(R (R Z1393 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3602⟩,⟨Z703,(R u63 (R u31 Z1562 31) 63),Z2636,Z3832⟩,⟨Z961,(R u98 Z1839 98),(R (R Z2883 u55 55) u64 64),Z3960⟩⟩,⟨⟨⟨Z175,Z4068,Z175,Z175⟩,Z1222,(R u98 Z2163 98),Z3221⟩,⟨Z497,Z1429,(R Z2327 u125 125),Z3661⟩,⟨Z780,Z1648,Z2681,Z3874⟩,⟨(R u82 Z1009 82),(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4113 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1273,Z2214,(R u127 Z3297 127)⟩,⟨(R Z560 u79 79),Z1479,(R Z2377 u112 112),Z3726⟩,⟨Z814,(R u34 (R Z1729 u2 2) 34),(R u117 Z2742 117),Z3908⟩,⟨Z1070,Z2013,Z2978,Z4010⟩⟩,⟨⟨⟨Z318,Z4150,Z318,Z318⟩,(R u82 Z1325 82),Z2240,Z3399⟩,⟨Z622,Z1529,Z2541,Z3774⟩,⟨(R u82 Z903 82),Z1781,(R u117 Z2787 117),Z3930⟩,⟨Z1129,(R (R Z2062 u103 103) u112 112),Z3085,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4054,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1201,Z2117,Z3123⟩,⟨(R u65 Z434 65),Z1404,Z2304,Z3616⟩,⟨Z718,(R u63 (R u31 Z1569 31) 63),(R Z2645 u123 123),Z3840⟩,⟨Z965,Z1852,Z2900,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4072,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1226,(R (R Z2193 u47 47) u59 59),(R Z3225 u125 125)⟩,⟨Z519,Z1436,Z2333,Z3675⟩,⟨Z784,Z1652,Z2694,Z3878⟩,⟨Z1021,(R u98 Z1937 98),Z2958,Z3982⟩⟩,⟨⟨⟨Z261,Z4123,Z261,Z261⟩,Z1282,(R Z2221 u123 123),Z3318⟩,⟨Z571,(R (R Z1496 u95 95) u125 125),(R u127 Z2420 127),Z3738⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1739 98),(R u117 Z2749 117),Z3915⟩,⟨(R u18 Z1093 18),Z2019,Z2994,Z4017⟩⟩,⟨⟨⟨(R Z347 u79 79),Z4164,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u82 Z1334 82),Z2252,Z3464⟩,⟨Z650,Z1534,(R u34 (R u18 Z2561 18) 34),Z3789⟩,⟨(R u82 Z910 82),(R (R Z1795 u97 97) u103 103),Z2805,Z3939⟩,⟨(R u31 Z1146 31),Z2068,(R (R Z3096 u59 59) u64 64),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4058,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1211,(R u98 Z2145 98),(R (R Z3198 u61 61) u64 64)⟩,⟨(R u65 Z443 65),Z1415,Z2311,Z3632⟩,⟨Z722,Z1606,Z2653,Z3859⟩,⟨(R u18 Z983 18),(R Z1877 u53 53),Z2908,(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨Z218,Z4077,Z218,Z218⟩,Z1235,Z2198,(R u127 Z3250 127)⟩,⟨Z533,Z1440,Z2345,Z3684⟩,⟨Z789,(R Z1656 u95 95),(R u117 Z2727 117),Z3896⟩,⟨(R u117 Z1053 117),(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),Z3986⟩⟩,⟨⟨⟨Z275,Z4131,Z275,Z275⟩,(R u18 Z1290 18),Z2226,Z3328⟩,⟨Z604,Z1504,(R (R Z2459 u47 47) u64 64),Z3759⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,Z2753,(R Z3919 u79 79)⟩,⟨(R u82 Z1108 82),Z2027,Z3001,(R Z4022 u103 103)⟩⟩,⟨⟨Z353,Z1369,Z2259,Z3491⟩,⟨Z654,Z1539,(R u98 (R u82 Z2587 82) 98),Z3816⟩,⟨Z917,Z1824,(R u127 (R u117 Z2843 117) 127),Z3944⟩,⟨Z1167,Z2077,Z3111,Z4040⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
