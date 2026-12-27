import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2569983 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 786467) (lf 90119) (lf 90119)) (lf 127005338427527) (lf 62128917192781) (lf 843831)) (node (node (lf 1171471) (lf 133053792796736) (lf 1171471) (lf 1171471)) (lf 106114751783057) (lf 53332287348821) (lf 3440927)) (node (node (lf 47830836371475) (lf 138554706460786) (lf 47830836371475) (lf 47830836371475)) (lf 1116998272919437480) (lf 14967062742) (lf 3244381)) (node (lf 8117414155484147122316) (lf 98531217821732469624815622) (lf 68727060930605) (lf 102264782405656))) (node (node (node (lf 4764917767) (lf 105564793733166) (lf 4764917767) (lf 4764917767)) (lf 15637815465) (lf 118211795902611) (lf 1711436585662906428)) (node (node (lf 95667176464522) (lf 827470) (lf 95667176464522) (lf 95667176464522)) (lf 92487031301390908245950482) (lf 136903762026649) (lf 3457327)) (node (lf 10330320810210796666888) (lf 102816283967642) (lf 1892455) (lf 3408241)) (node (lf 35736342749201) (lf 14564270279) (lf 1657386792527921200) (lf 95667980976156))) (node (node (node (lf 9740205152083120300038) (lf 117659958689846) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7315234859) (lf 6241820693) (lf 3260675)) (node (node (lf 1543675923) (lf 14630518874) (lf 1543675923) (lf 1543675923)) (lf 7852236853) (lf 122610245066907) (lf 3440961)) (node (lf 50029859659795) (lf 106115557187741) (lf 66528037642313) (lf 3391869)) (node (lf 105563922038928) (lf 119860459298954) (lf 134706483585203) (lf 286750))) (node (node (node (lf 10403029131) (lf 12483076154) (lf 10403029131) (lf 10403029131)) (lf 1071952929991475342) (lf 5839052823) (lf 3244303)) (node (node (lf 29138736029715) (lf 16107044965) (lf 29138736029715) (lf 29138736029715)) (lf 12282405017) (lf 53332555702301) (lf 3342667)) (node (lf 1286173) (lf 175926222913568) (lf 9150634525732254580904) (lf 9664315408)) (node (lf 1482921) (lf 14027432077) (lf 134706483601589) (lf 16643981342)))) (node (node (node (node (lf 1335431) (lf 15435874339) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 62128917192721) (lf 8121131097)) (node (node (lf 25840603766799) (lf 14362001475) (lf 25840603766799) (lf 25840603766799)) (lf 132504104607913) (lf 66526426882073) (lf 3178789)) (node (lf 84023517546404981246148614) (lf 33539064422427) (lf 1585320401323032608) (lf 3440993)) (node (lf 1288047087694594070) (lf 127008023044231) (lf 16175177933) (lf 117657945423896))) (node (node (node (lf 13355786375) (lf 119858445107246) (lf 13355786375) (lf 13355786375)) (lf 1400875) (lf 133605092909203) (lf 139104127525053)) (node (node (lf 26940249612303) (lf 16241279054) (lf 26940249612303) (lf 26940249612303)) (lf 133603213615283) (lf 1794139) (lf 3326257)) (node (lf 84122774184073) (lf 35738222026781) (lf 128108608643271) (lf 3539313)) (node (lf 53328528777241) (lf 15638077641) (lf 1085498367919587536) (lf 10469531676))) (node (node (node (lf 92919001391241) (lf 15369420854) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 16443416787) (lf 3482023)) (node (node (lf 5570453523) (lf 131956025983066) (lf 5570453523) (lf 5570453523)) (lf 16443154611) (lf 999920078253801626) (lf 3547567)) (node (lf 102814874558611) (lf 139100906021021) (lf 136905372803303) (lf 3539325)) (node (lf 1368227) (lf 7315497035) (lf 134156727763122) (lf 12482723870))) (node (node (node (lf 11476787339) (lf 133053390143546) (lf 11476787339) (lf 11476787339)) (lf 35737416622097) (lf 122610110881991) (lf 3424531)) (node (node (lf 117108257235091) (lf 16643981413) (lf 117108257235091) (lf 117108257235091)) (lf 16711688375) (lf 121510733455517) (lf 3490127)) (node (lf 51131384569877) (lf 614467) (lf 16040960171) (lf 9664503824)) (node (lf 1368103) (lf 44535523139599) (lf 9298276040563618513076) (lf 12215148598)))) (node (node (node (node (lf 89070240874630) (lf 16241279011) (lf 89070240874630) (lf 89070240874630)) (lf 7046766631) (lf 131955422757064) (lf 16712114409)) (node (node (lf 43432789794827) (lf 15435874371) (lf 43432789794827) (lf 43432789794827)) (lf 1080969475564880040) (lf 53332287234073) (lf 3326245)) (node (lf 118207768879239) (lf 1414162721943142426) (lf 1876069) (lf 3539297)) (node (lf 1318945) (lf 5436416071) (lf 1974511) (lf 126454038577176))) (node (node (node (lf 11208417415) (lf 131953073193006) (lf 11208417415) (lf 11208417415)) (lf 10994520700901422022666) (lf 1089988771796639890) (lf 139104060407996)) (node (node (lf 114908697043081) (lf 14362083414) (lf 114908697043081) (lf 114908697043081)) (lf 133602945163411) (lf 1558296054712582170) (lf 3473723)) (node (lf 17044376608787) (lf 33539064438813) (lf 8781695141208057757862) (lf 3252619)) (node (lf 35736342700049) (lf 1663051) (lf 1085498367650955440) (lf 10469769244))) (node (node (node (lf 900812294652502150) (lf 136351656640566) (lf 900812294652502150) (lf 900812294652502150)) (lf 1360113478899384334) (lf 14832803989) (lf 3178761)) (node (node (lf 10403111059) (lf 1876064) (lf 10403111059) (lf 10403111059)) (lf 16443220149) (lf 53332555817045) (lf 3260741)) (node (lf 120409073885339) (lf 139100905971869) (lf 136904835915945) (lf 9663922192)) (node (lf 368675) (lf 7315628109) (lf 68727597867061) (lf 14362001438))) (node (node (node (lf 13624500363) (lf 12885540928) (lf 13624500363) (lf 13624500363)) (lf 62126769446957) (lf 118211661586583) (lf 3211543)) (node (node (lf 954862087250813074) (lf 131956831289446) (lf 954862087250813074) (lf 954862087250813074)) (lf 12953493657) (lf 139103053717661) (lf 3342675)) (node (lf 121506840682651) (lf 1745097) (lf 16040878283) (lf 133050571571216)) (node (lf 100617059377319) (lf 1504246261309030414) (lf 991347) (lf 12886237248)))) (node (node (node (node (lf 1543626759) (lf 16912449571) (lf 1543626759) (lf 1543626759)) (lf 11342766217) (lf 63228026183699) (lf 2072701)) (node (node (lf 81605370723237347941498886) (lf 16912449603) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 63225878454323) (lf 119311441764505) (lf 3309867)) (node (lf 819738705199775878) (lf 846779546229620890) (lf 1876195) (lf 3244397)) (node (lf 53328528793629) (lf 5973352521) (lf 1958063) (lf 138548666662936))) (node (node (node (lf 1122313) (lf 102266795671606) (lf 1122313) (lf 1122313)) (lf 12550758539) (lf 7852433491) (lf 3162371)) (node (node (lf 7674638256168252850316) (lf 131955757547606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8929061900174174208146) (lf 121510733439179) (lf 3326269)) (node (lf 32437539397651) (lf 68723839311917) (lf 1908841) (lf 3449251)) (node (lf 88521223381137) (lf 12175256454401242972170) (lf 7852679219) (lf 131951865233436))) (node (node (node (lf 1812062219) (lf 12482887738) (lf 1812062219) (lf 1812062219)) (lf 1071953480082866342) (lf 5973401683) (lf 3195149)) (node (node (lf 14161240211) (lf 16643981408) (lf 14161240211) (lf 14161240211)) (lf 12282388631) (lf 68725718605853) (lf 3211591)) (node (lf 981870491076804746) (lf 1581121) (lf 132506789159081) (lf 100065222246416)) (node (lf 434221) (lf 15906480331) (lf 136905641320661) (lf 1875998))) (node (node (node (lf 86321394720907) (lf 12885729344) (lf 86321394720907) (lf 86321394720907)) (lf 91882494649641645356941328) (lf 972895731106496662) (lf 3391773)) (node (node (lf 30238650343447) (lf 133057014022256) (lf 30238650343447) (lf 30238650343447)) (lf 16711688361) (lf 1135028616763703452) (lf 3391835)) (node (lf 6936696433977169445004) (lf 1876181) (lf 130857723052202) (lf 10200793112)) (node (lf 127005875314855) (lf 53331750412361) (lf 942183) (lf 14362001443))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1335392) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875298439) (lf 53331750395921) (lf 712759)) (node (node (lf 17043571204107) (lf 136352327729216) (lf 17043571204107) (lf 17043571204107)) (lf 132504104607919) (lf 53332287348809) (lf 3473695)) (node (node (lf 30238650327047) (lf 138555109113976) (lf 30238650327047) (lf 30238650327047)) (lf 1116992775226982552) (lf 53332555800657) (lf 3318163)) (node (lf 8117414157133615890572) (lf 127008023060679) (lf 13429734148748914294828) (lf 105563317338136))) (node (node (node (lf 4765048839) (lf 11677491246) (lf 4765048839) (lf 4765048839)) (lf 1384585) (lf 133605361361107) (lf 1711436585126035516)) (node (node (lf 95667176464518) (lf 1876046) (lf 95667176464518) (lf 95667176464518)) (lf 102816619602099) (lf 136903761928345) (lf 3506479)) (node (lf 10330573015638421454868) (lf 1548349) (lf 7047274567) (lf 3457393)) (node (lf 53328528793617) (lf 15638012103) (lf 1657386792527724592) (lf 100066027552796))) (node (node (node (lf 9740205152083657170950) (lf 119858981978166) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094042157) (lf 7852433429) (lf 3293443)) (node (node (lf 1812111379) (lf 14630559834) (lf 1812111379) (lf 1812111379)) (lf 1482931) (lf 999920078253867210) (lf 3473729)) (node (lf 32437673615371) (lf 139101174472891) (lf 66528037642281) (lf 3416479)) (node (lf 319523) (lf 1679437) (lf 133605898215603) (lf 1335326))) (node (node (node (lf 11476770955) (lf 15369453626) (lf 11476770955) (lf 11476770955)) (lf 1450033) (lf 122610110882003) (lf 3457297)) (node (node (lf 10182981059645284720658) (lf 16108003440) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16711606453) (lf 68725987057693) (lf 3359055)) (node (lf 33537051025429) (lf 12953559217) (lf 9150666052578913616040) (lf 117657408552976)) (node (lf 1876137) (lf 15906611405) (lf 139104933028053) (lf 16912449566)))) (node (node (node (node (lf 1204363) (lf 15436374118) (lf 1204363) (lf 1204363)) (lf 8486322021408760414342) (lf 101553901283135817486237712) (lf 8121032793)) (node (node (lf 43432789811215) (lf 14630469699) (lf 43432789811215) (lf 43432789811215)) (lf 132503030800529) (lf 66526963769429) (lf 3227941)) (node (lf 100615582834835) (lf 1414163272303001642) (lf 1585320401054597152) (lf 3473761)) (node (lf 1288047087694594062) (lf 117661167575174) (lf 16980484301) (lf 119856968712216))) (node (node (node (lf 10134610055) (lf 11677728814) (lf 10134610055) (lf 10134610055)) (lf 32438747504683) (lf 133605361344659) (lf 139104597410012)) (node (node (lf 82209907356971112272592904) (lf 16643981390) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 133602810945683) (lf 51133398212635) (lf 3326259)) (node (lf 14563877013) (lf 68723839311931) (lf 131407143526567) (lf 3178869)) (node (lf 35736342732817) (lf 15638143177) (lf 1085498367919587504) (lf 10469621788))) (node (node (node (lf 110511187435657) (lf 126456051843126) (lf 110511187435657) (lf 110511187435657)) (lf 26941189349391) (lf 14832836821) (lf 3514795)) (node (node (lf 82814444134824463330082835) (lf 133055537627226) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1548469) (lf 990912328639266970) (lf 3178821)) (node (lf 120407060603027) (lf 106115557138589) (lf 132506789404873) (lf 3383707)) (node (lf 1400995) (lf 6241787981) (lf 133605831098546) (lf 12885426206))) (node (node (node (lf 13624270987) (lf 136351925076026) (lf 13624270987) (lf 13624270987)) (lf 62126769446959) (lf 122610110881943) (lf 3178773)) (node (node (lf 99516339626131) (lf 16644874360) (lf 99516339626131) (lf 99516339626131)) (lf 12282306713) (lf 139103053766861) (lf 3539279)) (node (lf 51131384569869) (lf 680003) (lf 15906660555) (lf 15369109520)) (node (lf 56628540203047) (lf 43435743043599) (lf 9150688575524852891828) (lf 12482723875)))) (node (node (node (node (lf 1105927) (lf 16241680498) (lf 1105927) (lf 1105927)) (lf 3288670217) (lf 114912656949392) (lf 16712114393)) (node (node (lf 25840603750407) (lf 16107044931) (lf 25840603750407) (lf 25840603750407)) (lf 1080969475564830864) (lf 66526963769369) (lf 3162407)) (node (lf 118209782161559) (lf 103916399648939) (lf 860261) (lf 3211625)) (node (lf 18144022470681) (lf 5973286983) (lf 16175194343) (lf 131951596797976))) (node (node (node (lf 13355901063) (lf 133052584837166) (lf 13355901063) (lf 13355901063)) (lf 102816082649227) (lf 1089990970819895442) (lf 1139544861982818492)) (node (node (lf 6493974569610265067656) (lf 14362124374) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133603213598867) (lf 1558295504352788506) (lf 3506491)) (node (lf 17044376608779) (lf 68723570860061) (lf 1044962122311188646) (lf 3277175)) (node (lf 53328528744465) (lf 50033081294923) (lf 1085497268139327664) (lf 10469810204))) (node (node (node (lf 1138699) (lf 138550679928886) (lf 1138699) (lf 1138699)) (lf 1360112928808026126) (lf 16443416725) (lf 3211529)) (node (node (lf 12013723795) (lf 15435874400) (lf 12013723795) (lf 12013723795)) (lf 1499191) (lf 53332555817037) (lf 3293509)) (node (lf 120409073868947) (lf 864795044787683484) (lf 128108608430249) (lf 9663963152)) (node (lf 434211) (lf 6241755149) (lf 112434528969722038816768052) (lf 14630469662))) (node (node (node (lf 7453250302387237781643) (lf 117660629778496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446953) (lf 122609976533143) (lf 3277079)) (node (node (lf 1237015) (lf 133056342933606) (lf 1237015) (lf 1237015)) (lf 16711688373) (lf 139103053652125) (lf 3211609)) (node (lf 121506572230797) (lf 1876169) (lf 16040878251) (lf 136349106503696)) (node (lf 96218610196615) (lf 1504245711217672206) (lf 991335) (lf 1335363)))) (node (node (node (node (lf 2617368583) (lf 16912769148) (lf 2617368583) (lf 2617368583)) (lf 15637749927) (lf 102158438002440724053245970) (lf 68726792364093)) (node (node (lf 96216999387275) (lf 14362001486) (lf 96216999387275) (lf 96216999387275)) (lf 63225475784723) (lf 136903762043081) (lf 3326251)) (node (lf 963853893275631750) (lf 103366643826858) (lf 1908965) (lf 3309933)) (node (lf 18144022437905) (lf 5973286921) (lf 16040911023) (lf 10469228572))) (node (node (node (lf 13745036271623) (lf 105565330604086) (lf 13745036271623) (lf 13745036271623)) (lf 837765199679471754) (lf 6241853525) (lf 3187075)) (node (node (lf 7674638256168252850312) (lf 133055269191766) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482805) (lf 121510733439131) (lf 3350935)) (node (lf 32437539397643) (lf 68723839311901) (lf 66528037642343) (lf 3187075)) (node (lf 106113677893785) (lf 14698520779) (lf 7718199347) (lf 133051376877596))) (node (node (node (lf 2885902347) (lf 117660227125306) (lf 2885902347) (lf 2885902347)) (lf 8781442908838841073806) (lf 5973401671) (lf 3244301)) (node (node (lf 14161436819) (lf 16912449632) (lf 14161436819) (lf 14161436819)) (lf 12282290327) (lf 68725987057749) (lf 3342663)) (node (lf 981886983818403986) (lf 175926223011888) (lf 136904835670185) (lf 102264245534736)) (node (lf 10773348927599370633250) (lf 13758980237) (lf 136905641320629) (lf 15435874334))) (node (node (node (lf 112710479126669) (lf 15369502784) (lf 112710479126669) (lf 112710479126669)) (lf 106114751783081) (lf 999917878962077846) (lf 3490077)) (node (node (lf 47830836387863) (lf 136355548954736) (lf 47830836387863) (lf 47830836387863)) (lf 16711688345) (lf 1135028616763637916) (lf 3473755)) (node (lf 8117288054694580748428) (lf 125358554317000) (lf 129757540335786) (lf 10939990040)) (node (lf 127004935774343) (lf 62128917192783) (lf 942167) (lf 14362632278))))) (node (node (node (node (node (lf 1138823) (lf 1876003) (lf 1138823) (lf 1138823)) (lf 6715398561535624495238) (lf 62128917192777) (lf 13798705061769037660214)) (node (node (lf 43431850270731) (lf 138551351017536) (lf 43431850270731) (lf 43431850270731)) (lf 132503030849681) (lf 66526963769431) (lf 3490079)) (node (lf 47830836371463) (lf 1116998272785121432) (lf 1585320401323098192) (lf 3375457)) (node (lf 17044242358287) (lf 118210990497927) (lf 13429788191944442740780) (lf 10201096216))) (node (node (node (lf 9597689991) (lf 11677581358) (lf 9597689991) (lf 9597689991)) (lf 1908905) (lf 133605361377491) (lf 139104664527069)) (node (node (lf 1187857) (lf 15435874382) (lf 1187857) (lf 1187857)) (lf 133602945179827) (lf 977398781112287384) (lf 3522863)) (node (lf 10330573015638421454856) (lf 35738222026805) (lf 7047274535) (lf 3482023)) (node (lf 53330676293663) (lf 13490512009) (lf 1657386792259289136) (lf 102265050841116))) (node (node (node (lf 84122371432583) (lf 12214599734) (lf 84122371432583) (lf 84122371432583)) (lf 7315267629) (lf 14564368595) (lf 3326211)) (node (node (lf 1812127763) (lf 15369715802) (lf 1812127763) (lf 1812127763)) (lf 12685058227) (lf 8191345281055680184474) (lf 3506497)) (node (lf 50029859659787) (lf 103916399665309) (lf 108807456308923179341512744) (lf 3473789)) (node (lf 352291) (lf 5436448843) (lf 134156727894226) (lf 11677319198))) (node (node (node (lf 13624254603) (lf 126456320278586) (lf 13624254603) (lf 13624254603)) (lf 35737416622125) (lf 119311441748167) (lf 3490065)) (node (node (lf 10182981059645553156114) (lf 16241279077) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12953510057) (lf 105181121517887267174711324) (lf 3408207)) (node (lf 51129237069837) (lf 106115489988768) (lf 16040960227) (lf 119856431841296)) (node (lf 1876149) (lf 14832738445) (lf 139104933028021) (lf 11678277678)))) (node (node (node (node (lf 1335435) (lf 16107044899) (lf 1335435) (lf 1335435)) (lf 1384489) (lf 132505178579089) (lf 1693419988130267224)) (node (node (lf 43433863553039) (lf 786499) (lf 43433863553039) (lf 43433863553039)) (lf 132504104607889) (lf 53332287332377) (lf 3260709)) (node (lf 118207768879251) (lf 1414163272303001626) (lf 16309346531) (lf 3490145)) (node (lf 1288047087694561294) (lf 126457260597382) (lf 139104396091597) (lf 10201333784))) (node (node (node (lf 11208351879) (lf 15369355310) (lf 11208351879) (lf 11208351879)) (lf 32438747488267) (lf 1089990970954121427) (lf 139104597409980)) (node (node (lf 82209907429036952849072140) (lf 16912449614) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 102816619585683) (lf 1558296054712647754) (lf 3359035)) (node (lf 7969714099905612644488) (lf 33539064504349) (lf 1071984270166999238) (lf 3309941)) (node (lf 53328528777233) (lf 15638012041) (lf 8892402629997261095088) (lf 117658213859356))) (node (node (node (lf 110512261177481) (lf 131953610063926) (lf 110512261177481) (lf 110512261177481)) (lf 1360113478899417126) (lf 16443449557) (lf 3547567)) (node (node (lf 10403094675) (lf 136354072559706) (lf 10403094675) (lf 10403094675)) (lf 1482901) (lf 999919527894007962) (lf 3195205)) (node (lf 102814874558603) (lf 139101174472885) (lf 132506789404841) (lf 83572547584016)) (node (lf 1466531) (lf 7315529805) (lf 2007157) (lf 548894))) (node (node (node (lf 11476885643) (lf 138550948364346) (lf 11476885643) (lf 11476885643)) (lf 62125695688721) (lf 122609976631495) (lf 3326229)) (node (node (lf 99516339658901) (lf 16912449637) (lf 99516339658901) (lf 99516339658901)) (lf 16711606441) (lf 121510733389981) (lf 3211601)) (node (lf 85837127663781805736280084) (lf 11953940565911115726914) (lf 15906660523) (lf 126453501706256)) (node (lf 56628003266567) (lf 1504246261309063238) (lf 9298262528114529304756) (lf 12483584058)))) (node (node (node (node (lf 1006706695) (lf 16643981347) (lf 1006706695) (lf 1006706695)) (lf 11879653543) (lf 1728595) (lf 16712016089)) (node (node (lf 43432789794823) (lf 16241279043) (lf 43432789794823) (lf 43432789794823)) (lf 1466419) (lf 103972048106303450790821912) (lf 3326247)) (node (lf 118209782145171) (lf 103916399648923) (lf 893029) (lf 3309929)) (node (lf 18144022470673) (lf 7047028807) (lf 16175194287) (lf 133051108442136))) (node (node (node (lf 13356032135) (lf 136351119769646) (lf 13356032135) (lf 13356032135)) (lf 12550791339) (lf 1744981) (lf 1958111)) (node (node (lf 7674566190327676371080) (lf 15369683030) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 6863008549520194945170) (lf 122610379350227) (lf 3522875)) (node (lf 32437673631771) (lf 35738221977629) (lf 1071984270166769830) (lf 3342711)) (node (lf 53330676293657) (lf 50033081278475) (lf 1990771) (lf 15369207836))) (node (node (node (lf 1006739467) (lf 105565599039546) (lf 1006739467) (lf 1006739467)) (lf 97318524477583) (lf 9003002018649834406036) (lf 3227913)) (node (node (lf 14161207443) (lf 16107044960) (lf 14161207443) (lf 14161207443)) (lf 3691307031) (lf 68725987057755) (lf 3342661)) (node (lf 120409073868939) (lf 1135012671898730676) (lf 136905372803273) (lf 10939924496)) (node (lf 368681) (lf 14027432139) (lf 112434676543674628493180980) (lf 786462))) (node (node (node (lf 1155085) (lf 119859653066816) (lf 1155085) (lf 1155085)) (lf 62126769446929) (lf 999917878962176198) (lf 3424537)) (node (node (lf 17044108140563) (lf 136354877866086) (lf 17044108140563) (lf 17044108140563)) (lf 16711590041) (lf 1135028616763703500) (lf 3277145)) (node (lf 121508719730843) (lf 1745101) (lf 130857723248842) (lf 138548129792016)) (node (lf 127005338443943) (lf 1712209) (lf 991319) (lf 639011)))) (node (node (node (node (lf 4764852231) (lf 100067235512366) (lf 4764852231) (lf 4764852231)) (lf 1450153) (lf 120410953392339) (lf 1711436585663037532)) (node (node (lf 96216999387271) (lf 14630469710) (lf 96216999387271) (lf 96216999387271)) (lf 63225878470707) (lf 119311441666201) (lf 3359023)) (node (lf 1253401) (lf 103366643826842) (lf 1941733) (lf 3285391)) (node (lf 35736342749209) (lf 7047028745) (lf 1974385) (lf 10469269532))) (node (node (node (lf 22541129293831) (lf 12214362166) (lf 22541129293831) (lf 22541129293831)) (lf 3288703019) (lf 7852466261) (lf 3195139)) (node (node (lf 7674638256168252833928) (lf 136353804124246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7852171315) (lf 121510733373595) (lf 3375425)) (node (lf 50031738724379) (lf 95509714816837451367415836) (lf 62129454243913) (lf 3219847)) (node (lf 106113677893777) (lf 13758980235) (lf 134706483716307) (lf 136349911810076))) (node (node (node (lf 5033385995) (lf 119859250413626) (lf 5033385995) (lf 5033385995)) (lf 1071953480082866318) (lf 5973401623) (lf 3326221)) (node (node (lf 7748434236364146507923) (lf 15435874405) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100617260679318) (lf 53332555767837) (lf 3162443)) (node (lf 981886983818403978) (lf 175926223011872) (lf 9150666052579048063144) (lf 105562780467216)) (node (lf 1384611) (lf 14832771277) (lf 139104664576213) (lf 16107044894))) (node (node (node (lf 112159850864778) (lf 126456722931776) (lf 112159850864778) (lf 112159850864778)) (lf 97318524493969) (lf 999917328870719638) (lf 3359007)) (node (node (lf 47832447000599) (lf 138554572243056) (lf 47832447000599) (lf 47832447000599)) (lf 16711491737) (lf 1135028616360984732) (lf 3490139)) (node (lf 8117414157133615939732) (lf 1630279) (lf 130857051963562) (lf 95667712540696)) (node (lf 100617059360903) (lf 53331750412305) (lf 942135) (lf 14630469667))))) (node (node (node (node (node (lf 1204359) (lf 1335397) (lf 1204359) (lf 1204359)) (lf 8486322024707362447522) (lf 53331750363153) (lf 2039929)) (node (node (lf 43431850270727) (lf 639043) (lf 43431850270727) (lf 43431850270727)) (lf 106114751733905) (lf 53332287348761) (lf 3522847)) (node (lf 47832447049751) (lf 1531963) (lf 1585320401323098144) (lf 3408225)) (node (lf 10551681742394114621454) (lf 127007083520135) (lf 16980517101) (lf 10201186328))) (node (node (node (lf 11208302727) (lf 117659421818926) (lf 11208302727) (lf 11208302727)) (lf 15637749897) (lf 120410953375891) (lf 139104664527037)) (node (node (lf 44531361898509) (lf 16107044942) (lf 44531361898509) (lf 44531361898509)) (lf 102816485367955) (lf 1117012018828214424) (lf 3178801)) (node (lf 10330573015638421438472) (lf 35738222026797) (lf 6912794663) (lf 3506545)) (node (lf 35736342732825) (lf 14564335817) (lf 132507057856689) (lf 105563585773596))) (node (node (node (lf 110512261111943) (lf 12214640694) (lf 110512261111943) (lf 110512261111943)) (lf 7315365933) (lf 14832804051) (lf 3350935)) (node (node (lf 5570224147) (lf 126458467762266) (lf 5570224147) (lf 5570224147)) (lf 12148170901) (lf 999920078253867162) (lf 3522881)) (node (lf 50031738740763) (lf 139100906021045) (lf 108807751456828358694338600) (lf 3506557)) (node (lf 417827) (lf 6241755211) (lf 134156727894194) (lf 12214255646))) (node (node (node (lf 10403045515) (lf 131953878499386) (lf 10403045515) (lf 10403045515)) (lf 35737416622121) (lf 119311441748119) (lf 3522833)) (node (node (lf 86321931657363) (lf 16242221170) (lf 86321931657363) (lf 86321931657363)) (lf 12953510041) (lf 139103053766869) (lf 3457359)) (node (lf 51131384569883) (lf 581699) (lf 16040960203) (lf 9664462864)) (node (lf 125356406538402) (lf 15906480269) (lf 136905641074869) (lf 12214255651)))) (node (node (node (node (lf 1335443) (lf 16107462768) (lf 1335443) (lf 1335443)) (lf 2751782921) (lf 132505178546321) (lf 136905641238745)) (node (node (lf 25840603750411) (lf 1876035) (lf 25840603750411) (lf 25840603750411)) (lf 864788446912512144) (lf 66526963769417) (lf 3309861)) (node (lf 100615582834823) (lf 1414163272302936090) (lf 1089997568963535010) (lf 3514795)) (node (lf 1288046537603203086) (lf 1646665) (lf 1135039063399366860) (lf 15369175064))) (node (node (node (lf 13355835527) (lf 126455514972206) (lf 13355835527) (lf 13355835527)) (lf 10994466657705893576714) (lf 981902380739747986) (lf 139104597278908)) (node (node (lf 82209907429036952849072136) (lf 119861129461846) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 133603213631667) (lf 1558296054712647706) (lf 3391803)) (node (lf 1269787) (lf 68723570860085) (lf 1071984270166999206) (lf 3342709)) (node (lf 53330676293661) (lf 8560262142083443769480) (lf 1085498367919390896) (lf 119857237147676))) (node (node (node (lf 756688309946753158) (lf 133053121708086) (lf 756688309946753158) (lf 756688309946753158)) (lf 1360113478899417102) (lf 16443482325) (lf 3383707)) (node (node (lf 14161191059) (lf 138553095848026) (lf 14161191059) (lf 14161191059)) (lf 2007221) (lf 1810525) (lf 3227973)) (node (lf 120407060603019) (lf 139101174472861) (lf 136904835915977) (lf 85771570872336)) (node (lf 1859747) (lf 5436448781) (lf 68727597867093) (lf 639006))) (node (node (node (lf 13624369291) (lf 12885450816) (lf 13624369291) (lf 13624369291)) (lf 35737416605713) (lf 122609976631447) (lf 3162391)) (node (node (lf 117108525703317) (lf 16913309820) (lf 117108525703317) (lf 117108525703317)) (lf 16711606425) (lf 139103053766813) (lf 3162451)) (node (lf 85837127663781805736280076) (lf 1679561) (lf 15906463915) (lf 131951059927056)) (node (lf 88859811120682653817520134) (lf 1504246261309063182) (lf 9298276040562678857908) (lf 12885426211)))) (node (node (node (node (lf 2617319431) (lf 16644333688) (lf 2617319431) (lf 2617319431)) (lf 1384615) (lf 63228026200147) (lf 136905574121688)) (node (node (lf 43433863667727) (lf 16643981379) (lf 43433863667727) (lf 43433863667727)) (lf 32439284441139) (lf 136903762043093) (lf 3162411)) (node (lf 118209782145159) (lf 103916399583387) (lf 958565) (lf 3342697)) (node (lf 35736342749213) (lf 4899528713) (lf 1958119) (lf 136349643374616))) (node (node (node (lf 7305658333200028598407) (lf 138550143057966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745452171) (lf 5973385299) (lf 1949918)) (node (node (lf 7674638247921714299016) (lf 126458199326806) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8929043885775664726162) (lf 122610379350171) (lf 3277117)) (node (lf 50029859676187) (lf 68723839311925) (lf 1071983720075411622) (lf 3424633)) (node (lf 53330676293649) (lf 12175202411205714526218) (lf 7852679251) (lf 126454307012636))) (node (node (node (lf 5033271307) (lf 12482797626) (lf 5033271307) (lf 5033271307)) (lf 792729753094504590) (lf 1761367) (lf 3326217)) (node (node (lf 12013756563) (lf 16241279072) (lf 12013756563) (lf 12013756563)) (lf 12282388647) (lf 53332555816989) (lf 3162439)) (node (lf 837755303000948874) (lf 1135012671898681500) (lf 136905372803241) (lf 95667175669776)) (node (lf 434217) (lf 14832738507) (lf 139104933028083) (lf 827422))) (node (node (node (lf 9887797121271134789642) (lf 12885688384) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 91882494582086001678942224) (lf 999917878962176150) (lf 3522841)) (node (node (lf 17044108140551) (lf 138553901154406) (lf 17044108140551) (lf 17044108140551)) (lf 12953395353) (lf 995415378645057692) (lf 3359067)) (node (lf 121508719763613) (lf 1876173) (lf 130857723248810) (lf 85772107743256)) (node (lf 100616656707719) (lf 53331750412365) (lf 991287) (lf 1335374)))) (node (node (node (node (lf 2617434119) (lf 102266258800686) (lf 2617434119) (lf 2617434119)) (lf 11879653513) (lf 133605092925651) (lf 1711436585663037500)) (node (node (lf 79174434898054) (lf 786510) (lf 79174434898054) (lf 79174434898054)) (lf 63225878437907) (lf 136903762043033) (lf 3408175)) (node (lf 48929945346057) (lf 103366643761306) (lf 2007269) (lf 3375473)) (node (lf 53328528793625) (lf 14027399367) (lf 1657386792527921232) (lf 10940022812))) (node (node (node (lf 22541666164743) (lf 12214452278) (lf 22541666164743) (lf 22541666164743)) (lf 4094009387) (lf 5973385237) (lf 3227907)) (node (node (lf 1204243) (lf 138552827412566) (lf 1204243) (lf 1204243)) (lf 4094074901) (lf 122610245066955) (lf 3408193)) (node (lf 32437673615379) (lf 106115557187765) (lf 62129454243881) (lf 3375485)) (node (lf 105563922071704) (lf 14698504331) (lf 134706483716275) (lf 138548935098396))) (node (node (node (lf 9597722763) (lf 12483035194) (lf 9597722763) (lf 9597722763)) (lf 1071953480082833550) (lf 5839151127) (lf 3162383)) (node (node (lf 1220629) (lf 15436914790) (lf 1220629) (lf 1220629)) (lf 12953510069) (lf 68725987057741) (lf 3244363)) (node (lf 981886983751221386) (lf 1441187618913386528) (lf 8855486620552901755048) (lf 9664225296)) (node (lf 1482915) (lf 15906513101) (lf 139104664576181) (lf 16241279006))) (node (node (node (lf 112160656171146) (lf 131954281152576) (lf 112160656171146) (lf 112160656171146)) (lf 132503030849705) (lf 1777753) (lf 3408159)) (node (node (lf 30238650327059) (lf 136355683172466) (lf 30238650327059) (lf 30238650327059)) (lf 864791196094234776) (lf 14967070935) (lf 3539291)) (node (lf 8117414157133615939724) (lf 56630687948871) (lf 1941613) (lf 100065759117336)) (node (lf 127005875364007) (lf 62127843434513) (lf 843863) (lf 14631067738))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2082482c5150b09 0x1d72483c26d04ea 0x241e483875704d6 0xdea484c3fb07d9) (w 0x224127490b874e 0x243e3a5867c921b 0x244e0c489118d7a 0x1af248ac4930f21)) (q (w 0x24441af49178e96 0x235424987929233 0x51c0c4491b91f6 0x1f8443581a5123b) (w 0x1934363491f919a 0x234a490c3610d8f 0x1b1248ac8f5122a 0x248e34283610c96))) (q (q (w 0x1cda492c12f0639 0x51c42f47378e72 0x24a6286852c924f 0x1a72495c49d06f5) (w 0x694285492d8e96 0x24c64878704925f 0x1d2c3564933831a 0x1db249bc705126b)) (q (w 0xb7249cc8f10812 0x245c34e493b842e 0x158a49ec361122f 0xf54485493f8436) (w 0x250e3a5871e9283 0x1c62343c64d0d0d 0xdb42c286cf0e62 0x199638786648b0b)))) (q (q (q (w 0xc7a4a2c23504c1 0x62c127812f0452 0x251e327867d0d3a 0xd824a4c12f063d) (w 0x135c3dc494b84d6 0x1c94341494d9192 0x44423d494f8d42 0x17cc2fa88b692a3)) (q (w 0x23d42ff88bc92a7 0x51c0c5495592a6 0x209a4acc1a512af 0x21424adc8350bea) (w 0x21024aec5f50c06 0x25764ae88bd0bee 0x257e2f985f71095 0x257c428860111e9))) (q (q (w 0x6940d0876692c3 0x259635e836092c7 0x259e0e682b30021 0x17cc465850d118d) (w 0xcac1ad49698be2 0x25b616785ee92d7 0xcbe2e8832f0c3d 0x11ea4b7c02700a1)) (q (w 0xe324b8c39f074e 0x253c0c54973873e 0x25de191892492eb 0x1af4341835d0316) (w 0x1a74350864f0c92 0x67c07c818c8c9f 0x25e616182b48d3b 0xc2c4bdc9350d79))))) (q (q (q (q (w 0x25f60d2832b06ba 0x14ba4bfc5870b51 0x164c2a4898183fe 0x26162eb85c89307) (w 0x6324c3c5870ae9 0x1c1a4c4c35f1222 0x14244c5c7410e86 0x263e2aa8616931b)) (q (w 0x1c324c8c7fb0021 0x265636289938e1e 0x1c9437349978a12 0x1ba638786e88dcf) (w 0x24c428449998d46 0x1afa0c3c1871337 0x1bda4cec7410e86 0x2686382899f8e96))) (q (q (w 0x1aba4d1c64b0d65 0x269633f86af8e86 0x424d1c9a30df9 0x267c39f47ff8ffe) (w 0x26a640d8010934f 0x423f8c7f10021 0x1fb400848039006 0xdb432386d48fdb)) (q (w 0x126449549ab8d22 0x26b60ff82589257 0xd7a4d7c42508e9 0x192435049b1932a) (w 0x26ce36182510d43 0x147428f83530c59 0x2c0ad49b583ca 0xa54186415b82ba)))) (q (q (q (w 0x147428f862a82bb 0x22fc2fa8902936f 0x19f64a1867c9373 0x22ac4ddc5f7107d) (w 0x21cc301883a937b 0x1f1c30187d0937f 0x1fa63f480109383 0x214a352c64d0d49)) (q (w 0x7fc16e49c38c06 0x271e275837a938b 0x1a124e4c7430e81 0x17d446c464b8c96) (w 0x1fec0f346859162 0x1b2c1b647fb916a 0x147428f862c9397 0x23bc40d81e6939b))) (q (q (w 0x1f442fa87e09037 0x1f1c2fb87e0939f 0x76c323869093a3 0x1a4628f85c68c8f) (w 0x1b418d49d38a32 0xb724ebc31d13ab 0x9624ecc1c9039a 0x8d42bc49db846a)) (q (w 0x220c2f8888093bb 0x20ec2fb888293bf 0x21142fb88d893c3 0x21cc2fd888093c7) (w 0x279e06b801093cb 0x15da4f4c5d70b8d 0x26cc1af49eb8a1a 0x27be3a586e293db)))))) (q (q (q (q (q (w 0x27ce1f889f18e0a 0x172a4fac7430df1 0x152447e49f78a1a 0x175c30b49f991ee) (w 0x27f6373868293f7 0x16342d749ff87e2 0x7d42a685349403 0x28164ff818c9407)) (q (w 0x281e0ff859b0a69 0x1efa504c1ff04c1 0x1eda505c32b0652 0x21a2506c8650652) (w 0x632507c7bb0652 0x1f940084a119246 0x27664ec80109427 0x17123fbc7f70021))) (q (q (w 0x97250ac5190a3e 0x25cc2d84a178466 0x286e21084769433 0x7241044a1d8932) (w 0x16ac1d485608413 0x17e445d4a1f8b5e 0x4d43db4a218bfe 0x16c2511c8650fb6)) (q (w 0x1c8a512c3a70756 0x1bc2bc4a278c92 0x209c24288349453 0x236c26c88c09457) (w 0xf7c2c74a2d8f62 0x9a41b04a2f8a3a 0x81e10b82069463 0xeba519c99d06b9)))) (q (q (q (w 0xb2c18e4a35844a 0x25ec1864a378586 0x1cec31c4a3986ba 0x76c00186891477) (w 0x28fe13185ae947b 0x2906127891706bd 0xa521c2690656 0x1c8231cc63b0c72)) (q (w 0x25ec187463b9392 0x193632686b4948b 0x143a35ac57f0c45 0x15f2287c1cf0a32) (w 0x15f2523c06d00de 0x15da524c06900d6 0x250c3714a4b8b0e 0x192632486c28dc7))) (q (q (w 0x1c8a4a1c44f09ed 0x161c31546498c92 0x271e27389c6949b 0x12ec18f4a4f8986) (w 0x294e0a984c694a3 0x295631882d10c55 0xc3252bc34d0c5d 0x15fc3184a59853a)) (q (w 0x152c2d44a5b8646 0x297e227863094bb 0x1bbe365873b0ddd 0x18ba36ec73b0db9) (w 0x16c443f4a618686 0x20c4134876e94c7 0x299e124826b14cb 0x1332532c90714c9))))) (q (q (q (q (w 0xd423e4a69884a 0x112c1bd4a6b8062 0x16bc110856094db 0x15fc51f45618b52) (w 0x29be14a82dc947f 0x17b2538c57f0af1 0x157a539c617059e 0x82253ac617044a)) (q (w 0x29e616e8a77842e 0xd923bdc77b0021 0x28ec3654a7b8596 0x42365c36d0006) (w 0x87418141dd83ba 0x147c539430386ca 0xabc16e4a3b8c2e 0x29fe157832094fb))) (q (q (w 0x18aa4d5c9ab03b5 0x19341864a81889a 0x78c026837a9507 0x26c64d88506809b) (w 0x13e627c837509f5 0x1c9a27dc4090a15 0x85c0f34a858e1e 0xabc18e82dd0596)) (q (w 0x2a262128476950f 0x2a2e27583bb0991 0x17124a8c92b12a1 0x108c2638a8d889e) (w 0x156c24d8616951f 0x2a4611286168ab7 0x2a4e23e83a108ed 0x424f5c59713d5)))) (q (q (q (w 0xd7254ac115022e 0x24c42834a978d7a 0x131a54dc1891533 0x62254ec4cd07ae) (w 0xabc2e54a9f81f6 0x2a8e3a1867e9543 0x2a961d983b50d95 0x2a9e0cb833b152d)) (q (w 0xc3a554c50d0b89 0xcec1ae4aab934a 0xb242e085ea955b 0xa41d28050955f) (w 0x2ace2a485b09563 0xcac4294ab58c6a 0x2a8e55186f8956f 0x2ae60a384b1123a))) (q (q (w 0x142a55dc7250df5 0x2afe0c58abd9262 0x622560c08b07fa 0x10741e04ac3826a) (w 0x940284ac586f6 0x12c2012c0bd0172 0x2684283405189aa 0x162c2ba4ac7895e)) (q (w 0x2a16542870c9593 0x20a2565c2af0b8d 0x189c2c74acd884a 0xad410a831f0b62) (w 0xb5c1648635040a 0x10bc29785c50b96 0xe2c1b883a3073e 0x189e28686350aee))))))) (q (q (q (q (q (q (w 0x171a567c5e103cd 0x86c1bd8acf05ae 0x1c8c55d84b2959f 0xfec40f859f028e) (w 0x11bc3e2882b150e 0x20b43f28415085e 0xb240f347239052 0x20c439185c50b96)) (q (w 0x81456783710a96 0x14b429b85390436 0x143431a882d0fca 0x6441ae47238afe) (w 0xd040bd83231042 0x4dc40f87a1063e 0x1afc37b8051028e 0x1d0439f87430e96))) (q (q (w 0x113c41b84d50c3a 0xdec2e685dd08a6 0xe0c3e285c51056 0x20a4391862708da) (w 0x194037857f104a 0x15dc1d883bf077a 0x18d441687e50afa 0xad2313c00b0a1a)) (q (w 0x17142e582390bc2 0x2c3f2850d0c4e 0x1c8e4f883ec8c4f 0xb0c0f34a878a16) (w 0x20ba567ca911577 0x189e40e86270c02 0x1722568cabd0311 0x2b3e2ec8497159e)))) (q (q (q (w 0x1f12569c3fb0b3d 0x180440e4ad5833e 0x2b6611c8a7e95af 0x20d456dc5f3105d) (w 0x2b763f2882d159e 0x7e456fc54d0a5d 0x17740f3858f15c3 0x1f9428685c50bc2)) (q (w 0x2b8e31a8375105a 0x2b72572c3f90a15 0x209a56ec62715c6 0x20bc56e8ae78bfe) (w 0x20ba313c62715c6 0x17cc41a4add95ce 0x2ba641785d915c7 0x20b45678603104d))) (q (q (w 0x17dc41a4aeb8fca 0x2bbe383850695db 0x8ea575caeb15d9 0x18d42e5857d12ce) (w 0x2bc61c6847895db 0x2ba42e44af3952a 0x1434575881d0562 0x1f94313801115da)) (q (w 0x2bae2fb881c95d3 0x20d43f280110562 0x15ac2e285cb0bb2 0x1e82313c62715d2) (w 0x135426b88370692 0x1f945678ae695d3 0xdb2576c82f105a 0x2bb457146d58daa))))) (q (q (q (q (w 0x7ec56f4aed905e 0x177456fc1e70b1e 0xdd428685c50bc2 0x18d43138aed15eb) (w 0x188a313c82d0fca 0x6d41ae899d933a 0xfd42844af78656 0x2bee11c896695f3)) (q (w 0x2bf615a800b0475 0x62257fc38d08e9 0x1b1c5564b019262 0xcc23b4b038e22) (w 0xcac4104b0588ea 0x2c0e5818506960f 0x2c262cf8a850a09 0xad2371c6e30b3d))) (q (q (w 0x2bec2c781e715c2 0x2baa585c5970a1a 0x79c2a6852f03f2 0x1d0c37289091062) (w 0x1f9426a861d0e82 0x20ac2cb857f105a 0x2094585857d0762 0x11d423b837d01a6)) (q (w 0x165c57a862706ea 0x17842e687e5105a 0x176441a85cb089a 0x14342e285dd106e) (w 0xe2c2964aeb95da 0x2bac2c781e70a9a 0x165c57a83751052 0x17742f087e5105a)))) (q (q (q (w 0x2bae576850d0b8a 0x2a3c261806f13cd 0x17142e5844f15d6 0x2bb4286859715ea) (w 0x189e313882d0fca 0x1d5a4f3cb0515fd 0x2a40c882630172 0x2b5c41740a98102)) (q (w 0x67c0a38ad095d7 0x127c079877d0f8a 0x207c23a847d08fe 0x2bd61fd85a295db) (w 0xa940f382ed15c5 0x20b441787e515d6 0xbe405e890695ff 0x20d42ed81e70446))) (q (q (w 0x168c0c8853b04c6 0x20941fd85090b3e 0x1d043a187070e42 0x2bfc2e485cd0c3a) (w 0xf7c2bf87e509aa 0x1624417883107ce 0x189c1bd858b106e 0x2b9a390c82b105a)) (q (w 0x20a4261874189fe 0x20bc1f183d90e42 0x1c86416862706f6 0xd40fc8afb15f9) (w 0x17bc2a8852d0a5e 0x172c2be82c903ce 0x1c8428685970b8a 0x189c1bd83d90b16)))))) (q (q (q (q (q (w 0x79a313c82d0fca 0x2bf6152872185da 0x171c390c5db0e41 0x20b43f2856515fa) (w 0x2bfe4d0850895fb 0x2c2e0a381a5095e 0x18da586c2ef0ef9 0x2b9a575caeb15fa)) (q (w 0x2b8a57ec37b083e 0x2bf2575c82f15d6 0x41c0c44afd8b12 0x2c463908a74961f) (w 0x209c41a881d08c6 0x1f942ff85f30c02 0x2bac4178627105a 0x20bc313882d15fa))) (q (q (w 0x14dc01982dc95d7 0x2c4e2cb863695fb 0x85c2974b1595d6 0x79a58cc551162f) (w 0x8ec2be4b1b8bb6 0x15440fc852e963b 0x176c15285c6963f 0x2c6c55d85c69643)) (q (w 0x143441687e51632 0xdb255dcaeb0b2e 0x18ec30e46cf8d9e 0x18ee30586090b3e) (w 0x2c6e29780350715 0x24fc29b4b238a5a 0x11b44ad493f8a5a 0x2aec49f8627162a)))) (q (q (q (w 0x20b4575850d0b2e 0x2c562a486169577 0x14da58ec3c11639 0x2c74002838b040a) (w 0x15340f382a50552 0x171c2cb850d1646 0xdec211841f0892 0x20b43f28abb0b12)) (q (w 0x189e575850d0c4e 0x2aee19582e91041 0x2b5c575c2af103e 0x1c3438787470c42) (w 0x13542e685cb105e 0x14142e285d7106e 0x20941fd89e708fe 0x175c41b84d51062))) (q (q (w 0x51c3e24b1d8b8a 0x2b5456887c4964b 0x11f456c80f3025e 0x1f941c6801115da) (w 0x279c24f877d08fe 0x2b564178601103a 0x1c3c3628aeb06b9 0x11fc26a85050e1a)) (q (w 0x279c24f877d036a 0x2bb6362835c95d7 0x1c34316870f0646 0x6d4575850b106e) (w 0xb7430982e91042 0x207456a8a6b022e 0x11fc41786270c02 0xfec4f3849f0efa))))) (q (q (q (q (w 0x207a56ac831104a 0x67c5688aeb828e 0x34c06887c50642 0x1c1c6847d01e6) (w 0x11fc24f877d15aa 0x15cc41289e707f6 0x18aa56acb1d1062 0xec42bc4b1d8bae)) (q (w 0x2b5656a8636964f 0x20741748aad1041 0x1df40d4882f0c02 0x1c3c36289e7093e) (w 0xfec23f85050e1a 0x1e8441b882513ce 0x130c26784ed138e 0xdec56a88290776))) (q (q (w 0x1c364158831105a 0xc4256ac6130b91 0xa5457d881f028e 0x1f141c6847915aa) (w 0x2ca611484ff1052 0x29f456a803508f1 0x2aec1874b2b855e 0x2ca4595881f028e)) (q (w 0x207427f88290f8a 0x2aee114882f0c02 0x1c14284819f1619 0x1f1455d86ad0e96) (w 0x13544178601103a 0x1ab627f88291056 0x15e4356846b1621 0x18d4313882d0fca)))) (q (q (q (w 0x20c4415882507f6 0x2aee4178601103a 0x2bcc00882b115a9 0x11fc1be847895ab) (w 0x1c1437285051212 0x1bdc37c874b0e86 0x2cac40f81470962 0xec41de8a9515aa)) (q (w 0x1f143f284d51576 0x20941fd84ff1052 0x180440e88311056 0x24dc18546f7905e) (w 0x15e440f85050452 0xc8c14a82af08fe 0x172453a84cf07ae 0x20dc2eb8b1d0c5a))) (q (q (w 0x20b4300881d0dee 0xfec31a882f0c4e 0x1c34418882b104a 0x20bc573882d06f6) (w 0x176c15285c88def 0x1c360a384b08df3 0x17ba369c6d306d9 0x1d2e2e285cb0592)) (q (w 0x1bde41786f715c5 0x18da49bc40d0b5d 0x2b5637b8abb8b22 0x2b9e2d4855703cd) (w 0x172431683dd058a 0x2bce2c885d7163a 0x2c361f789f10a11 0x2c461fe81a30116)))))))) (q (q (q (q (q (q (q (w 0x164441687e515cd 0x61c11c8aea95cf 0x68c04580f3152a 0x10342bc87570d5a) (w 0x1be457383f507aa 0x13542c88601103a 0xdec37b8af3106e 0x20943f2882d0c4e)) (q (w 0x61e56a87c5105e 0x1402356c2c30b91 0x2b54254882b030e 0x18da0c3c82f15c6) (w 0xdb254ac5910e82 0x2a5441446ef8dde 0x61e41786f7030e 0x279a37bc9f30a15))) (q (q (w 0x1c3c37e4a95892e 0x61c54a8adc8dfb 0x2b560aa84cc952b 0x20b43f28acf030d) (w 0x12a42808a94830f 0x1d044144187830e 0x61e4178a95030e 0x11522b0c5910ac1)) (q (w 0x139c315445581de 0x15d403883c08e83 0x18ac41b4a958aee 0x2b8a567c4cf09aa) (w 0xc720c3c82f030e 0xc4c11d4ae38682 0x2c14069801095cf 0xf044ad84ff08ee)))) (q (q (q (w 0x11342ec80710fca 0x27ac2e585c506ea 0x165c313850d0aea 0xac41024aeb830e) (w 0x14bc01a80111632 0x18c43a586110a5a 0x172c0388ae70b8a 0xdec1eb87e513d6)) (q (w 0x14342ba882d15d6 0x61e0c385970c4e 0x62a575c5490b51 0x1c8440e4af38116) (w 0x1f942f98601106a 0x62a390c82f105a 0x27fe04587e593fe 0xae24b7c21912dd))) (q (q (w 0x72410242b9839a 0x17ae28f85ea840b 0xada2f6c51f0bd9 0x72c11d42b7839a) (w 0x82e0e4820a8477 0xad22f4c51f0bd1 0x147c4b642b5839a 0x17be28f85ee92db)) (q (w 0x157a2aec51b0ab9 0x146c2b1455f8a36 0x163e28e858e8ac7 0x29a24bcc1cd12f1) (w 0xd645324a6989fe 0x81e0e4820694cb 0x2b9a557c51f155d 0x7141174ae7839a))))) (q (q (q (q (w 0x15162898544845f 0xe022eac5170ba9 0xda41dc438186ce 0xede1b483b68773) (w 0x151a118c1c50461 0x145c2e945478a26 0x71e0e382a08ba7 0x106a150c5150b05)) (q (w 0x70c0f7441b86d6 0x160e0868a1c83df 0x2b7a50ec3691549 0x190c0014aa58012) (w 0x191632280028c87 0xa31ec63d0005 0x1904001463f8c7e 0x32e33480ca8007))) (q (q (w 0x76a320c68903b5 0x1a340ed46698d16 0x76e34781da8d13 0xdb2345c6cd06d9) (w 0x1ccc302436d8da2 0x181639a86048d1b 0x19d233cc7430cf1 0x1ce406546758e72)) (q (w 0x198e39286628197 0x199a33dc70f0cf5 0x1b2433b46678d92 0x1a3e39d86d68cef) (w 0x19ba32fc73b0cbd 0x1cec349466f8e76 0x1a5e39d86968d27 0x18f232cc73d0cb1)))) (q (q (q (w 0x1cf4345463d8e7a 0x195639886548d17 0x19a231fc7310c7d 0x1cc436746698e62) (w 0xe38e80028d93 0xdb2344c71d0d11 0x1c0c321436d8e3a 0x1b3638186d28c87)) (q (w 0x197232bc6bb0cad 0x1aec336465d8d76 0x1a5635d86948cdb 0x1aa234dc6bb0d35) (w 0x1aec35546a98d76 0x1ae635d86b88d57 0x42322c6bb0c89 0x77c00841c98392))) (q (q (w 0x73e0e7801083bf 0x420e5c1cb0021 0x1fcc00841cd839a 0x1b3e40380108d77) (w 0x42368c7c30021 0x204c00846d39016 0x1c0e40780108daf 0x42387c79f0021)) (q (w 0x1d54008471d902e 0x2600481e68023 0x79a006c00d03cd 0x1124557400f801e) (w 0x1c960368a2883cf 0x2a92398c1a31581 0xb644bc47338a3a 0x3400481cc8e6b)))))) (q (q (q (q (q (w 0x1cee194835c8e73 0x12ba39ec3e30b5d 0x2a323a1c62112ee 0x11242e54755888e) (w 0x27f40c5479f8b8e 0x18da3f9c3f30f87 0x40432248078b26 0x191a405c18d020a)) (q (w 0x269c25843398672 0xccc26c813d0c46 0x204e2ec8b14901f 0x10ba40bc99d06bd) (w 0x24509497781b6 0x1722546c00d001e 0x2abe14a8aa5882a 0x205a3e1c7c307dd))) (q (q (w 0x16a42d8857f04c6 0x45c50948178a92 0xe2423e4ac1822a 0x2ca64e4862095bf) (w 0xd72595c4191439 0x2a8c2574b2d8d8e 0x2cc6488835c965f 0x11ea599c57f0ae9)) (q (w 0xb40e44b3581e6 0x2ce62c38a94966f 0x2cee15086cd0e35 0x1bc5094247848e) (w 0x2c1426184c701a2 0x4bc0c44b3d88ee 0x2d062f1862a967f 0x2d0e1b086490b49)))) (q (q (q (w 0x2d1609b84d9095d 0x17aa5a3c2d10c61 0x3340784b4985a2 0x11f25a5c18302fe) (w 0x2d243184b4d805e 0x189c5674b498c56 0x2d3e416837b0bba 0x67c41082e70ef9)) (q (w 0x8ec2bb4b51834a 0x2b3c31885bd15d2 0x20b45464ae9899e 0x2d4e0d789b0951b) (w 0x15d2377c6ef0835 0x2b3c57485bd077a 0x7600e8380959f 0xdea574c5f11069))) (q (q (w 0x18c45aac4f109e6 0x1e84410834f16af 0x1f144168199034a 0xa341b0882096b3) (w 0xff42d7875704c6 0x1d5e5ac850907ea 0x12b25accb590a11 0x165c20a85750762)) (q (w 0x2d625adc1870a1a 0x20bc5ad89f50e0e 0x20a41fd86270be6 0x1b1c383875696b3) (w 0x164c5ad86ff13ea 0x20c431385f3105e 0x20d4414882516b2 0x1d5e41b8ae91066))))) (q (q (q (q (w 0x61c567859715b5 0x20cc3138833169e 0x177420f8454959f 0x2ba4567875695b7) (w 0x20dc41488351056 0x2a062258a808eaf 0xd72567c4630c6d 0x11b449f4b4f836a)) (q (w 0x20bc28685970c6e 0x20cc0c385f312b6 0x2d6641a882d0be2 0x11ec23a80d50865) (w 0xa8638c82a096bb 0x164c38cc54b0a59 0x10542574b5f8706 0x2d8e146836496c3))) (q (q (w 0x1f125b2c3830a59 0x1c9c4c9850916a2 0x17dc305881d0b3e 0x1d5a393c3fb0afe) (w 0x143454a47578952 0xdbc1c1847b0c6a 0x20bc40e81130eae 0x12a439385f30bee)) (q (w 0x2ba44198a2b08fe 0x20c441a84930efa 0x1df61b78a948e4f 0x15fc286859716b2) (w 0x1c9c2f9863b105e 0x2ba441984a9106a 0x2d7a31dc83107f6 0xe7c2d447278a1a)))) (q (q (q (w 0xea42d547c58746 0x1c9c31343a98b5e 0x2d66417883316a3 0x284c1c482030a6d) (w 0x2a540c383bd0852 0x164c28687270aea 0xfbc00e83ec9427 0x20745ac8a12803b)) (q (w 0x12a42f985f7105e 0x20d457488331456 0x98c1b0463b8c76 0x24a62cb89289457) (w 0x189c58483830a72 0x2c2641783fb0afe 0x165c286877d16b5 0x20bc4cf8b090952))) (q (q (w 0x14142f9895b0e0a 0x2ba4419883507f6 0xa342d8463b8c76 0x2c26286874a8efb) (w 0x20bc40e8b511425 0x20c42f985f712b6 0x20cc25488350c76 0x14342ba463b95d2)) (q (w 0x17125a8c5971427 0x7e429a4b59883e 0x2d662ee8b5896bf 0x171a5b3c11308f5) (w 0x2dae1528b698bbe 0x14344948553151a 0x189c41788330706 0x135441b8ae91066))))))) (q (q (q (q (q (q (w 0x20744ad85f30c76 0x24a25b6c8350bee 0xe0c1a88a8d0aa6 0x1c425b7c631105e) (w 0x13543ab4b2d965a 0x17cc4ad8b6d16de 0x135426b88370f42 0x2ba4419863b099e)) (q (w 0x1c04272463b906a 0xeec2ba44e58d92 0xf6c05a47018b12 0x1e862c8897e8eaf) (w 0x2cf24bfc11715bd 0x13f2574c4ff084a 0x11d259eca69029e 0x262c2834b6d8706))) (q (q (w 0x141a5b7c6211317 0x2dce1ae8b71932a 0xe0c49483ab08e9 0x20cc2128b75830e) (w 0x13fc2f985f1105e 0x18ec414883512b6 0xdbc1b88b3c8c77 0x256e2128187077e)) (q (w 0x2cf60aa83bf0991 0x2dde0aa83bf0995 0x284c313836f0b1d 0xe8c2974b798b2e) (w 0x161c3184b7b8a6e 0x2d4e1948b5296fb 0x2a525bfc2d10bdd 0x2e062868a1307ae)))) (q (q (q (w 0x11d25c1c38908f5 0x266c0c44b858f8a 0xe9c1d587a0970f 0x16442c38b851713) (w 0x2e2e1df8a68970b 0x177c5c6c2a90b8d 0x2e462de862c971f 0x8e45c9c14d063d)) (q (w 0x2e465c88a94972b 0x2e5e26480d90861 0x131c2e4812f02b9 0xf04005842e9733) (w 0x2cbe59781889737 0xdea31dc63b1055 0x163a274c4ed09d2 0x2e7e2ba8b9d87c6))) (q (q (w 0x205c1fa8b2d0a11 0x2e861c2847a902f 0x8125d1c28d0b5d 0x16343154ba5806a) (w 0x14bc5d2852c974f 0xb7416182b8974b 0xe0c24d847a8573 0x2eae1dd837a9753)) (q (w 0x2eb624d849706f5 0x2c8a5b2c54f16c9 0xdea5d7c52d0742 0x29ca250c4a30942) (w 0x128e2a48b15089e 0x242e22583dd1215 0x2c4a5cbcb970985 0x162c1bd4bb189fe))))) (q (q (q (q (w 0x2bc08f818c9767 0x2ed6195835c823f 0xd7a5dbc7150a8d 0xeec5644bb98656) (w 0x17941a3862e9593 0x18c418b857a9777 0xc5e1dd8a8b0b16 0xc6c18f80d7056d)) (q (w 0x2b2431a8316856f 0x2a2e2cb850e862f 0x2cca5dec3170c6e 0xab416e4b338762) (w 0x2f061fa8ab4977f 0xb8c5e1c2ed1519 0xc725e3c63b178b 0x20725e4c3450546))) (q (q (w 0x2f1e41985fd178e 0x2a325e2cbc51039 0x8742d54bcb85c6 0x2f362c385910aae) (w 0x207a20bc4171655 0xcac4d84b25964a 0x2ebc23281869657 0x24a428685970742)) (q (w 0x2f4630985c6979f 0x207c1748b070615 0x8a45e88295055e 0x207e24d86270af6) (w 0x207c2b98a7f1649 0x12b425783b1025e 0x1c44382864d133e 0x164441883fb0a0a)))) (q (q (q (w 0x180440e847f159e 0x209c24d8187082a 0x18545e7882f0bfe 0x2b3426a8bc70c76) (w 0x17fc413849b030e 0x2f1c30a8bcf105e 0x2a4284481f8c76 0x289c38383ef0b4a)) (q (w 0x27d41ed83d50dce 0xfec1d88a950df6 0x20c45bc862716b6 0x14342cb85490a9e) (w 0x14e441b84d50952 0x20c65488bca8153 0x61e0c383a308e9 0xb8c3908a911519))) (q (q (w 0x207c4178601103a 0x18ec5e380a9106e 0x1c8651986208153 0x165c519cb191749) (w 0x2074300882f0a1a 0x2a430b85db1786 0x20dc40f8bc70c76 0x109427f81868153)) (q (w 0x20bc5608ad6830f 0x13fc4ad8b7508ee 0x172a4adcae9084a 0x2c7c5e54ac18856) (w 0x2074417850d0b2e 0x256c41386030bfe 0x20dc40f80a91052 0x2a65e3882b0c76)))))) (q (q (q (q (q (w 0x2f3c41786011789 0x175c418881f8c2a 0x189c5c08b1c9057 0x2072418c5970a9e) (w 0x20c441786011056 0x175c254881f0c2e 0x20ae4e38b1c903f 0x2b72313c82d0c4e)) (q (w 0xe841d5849b1252 0x61c2a78adc905b 0x20a4313882d0c2e 0x2f1c05485d7103e) (w 0xcac40b40a98c76 0x189e07c8188830f 0x18ee1f183d90985 0x11f240fc4eb1639))) (q (q (w 0x18ec5d6482d81e6 0xc7231dc42509fe 0xaa42e44831855e 0x18ec40f48378bb6) (w 0xd2427b463b975a 0x207e2eb8b1d0c5a 0x256e2e289770b8d 0x25de286859716c9)) (q (w 0x29d2566c185095d 0xdea567c3710bc6 0x202a56bc9c71682 0x168a56ec18b0266) (w 0x13a42644ae9950a 0x2c960a3818e960f 0x13da074c0e901b9 0x9cc3234b4186e2)))) (q (q (q (w 0x2d961b08b5b84e2 0x174a5bac1070319 0x29b25bcc6cd0e5a 0x10f45bc4bc387ae) (w 0x55456c42c18582 0x10a408a8476978b 0x2f2e2ec85c4978f 0xb0430e4bcf883e)) (q (w 0x54c26642c18c46 0x2a041bd4bd38856 0x1c42540c5871712 0x8742d84bd59242) (w 0x2f66159832097af 0x142a5edc2ab0b91 0x142a5eec59f150a 0x11142194bdf890a))) (q (q (w 0x2f8e10a820497c3 0x13ec5f2ca850b49 0x259c18e4be78812 0x268e4d1830e97d3) (w 0x16a2054c0a91049 0x16a2412c37b07c6 0x2fae2c6862b0c1e 0x13ea5f6c44d0bd9)) (q (w 0x171a574c40915d2 0x4f42574bef8a1a 0x24fe286893e97e3 0x2fce01880d50391) (w 0x135c42983490f45 0x13545954bf589aa 0x2fde119831e9657 0x2c0a5fcc1a50f8d))))) (q (q (q (q (w 0x138c4d84b0389c6 0x8d41904bfb8676 0x13544cb8bb897fb 0x3006286857c97ff) (w 0x38a601c3330c45 0x2ee2071c6390cd6 0x1514306466b933a 0x26c11b825c8a8b)) (q (w 0x30162498b72933b 0x26aa48bc917049d 0x50c3224c078916 0xcdc1ae4c09827e) (w 0x99413386409817 0xcac5228bb8981b 0x5040a28642948b 0x2d4e26b8b52981f))) (q (q (w 0x2802608c32506b9 0x99c0ed4a01881a 0xb141904c1384ca 0x343f44c15863e) (w 0xc7a60bc849001e 0x9545f14c1982a2 0x135c5634255805a 0x305e0048c1697c7)) (q (w 0x306e22684450b89 0x1ca60ec09d04bd 0xa142094073846e 0x308611a831e983f) (w 0x18ba611c50d1835 0x3642614c25858a 0x7d42974c278992 0x141c4d084ac9853)))) (q (q (q (w 0x30b6154831a9857 0x15f42bb83d90781 0x30c64f883ee985f 0x211260bc849182d) (w 0x5f2619c7c7033e 0x87c5584c358292 0x305a558c0b50172 0x3ac61a4c378696)) (q (w 0x5fc066818281d7 0x89c1d68024819b 0x86c1054025817a 0x30d61fd883e875b) (w 0xdea509c58f1425 0x165c6118baf0756 0x259c5604c398a1a 0x176c2e34c3b8fd2))) (q (q (w 0x7d412c4c3d8552 0xc7c06b831a987f 0xbc417b8c169883 0x311609b818a9887) (w 0x1e6a623c32306bd 0xc8c1874c49835a 0x11d45f9847a9897 0x31361ea841297e7)) (q (w 0x313e1bd844b098d 0xad2628c0d30399 0x314e2e585c50592 0x11dc62ac3a10719) (w 0x31662138c5788fa 0x172a62dc4250b95 0x317621285c50592 0x109462e82b50b95))))))))) (q (q (q (q (q (q (q (q (w 0x313e54e8c4e98bf 0x31860e581c904c1 0x14b429b821b0409 0x318e0da878a840b) (w 0x6ae19481ab06bd 0xdea632c23b0af9 0xf8c27b4c678706 0x29c2634c62f0c5a)) (q (w 0xe8c23d4a718762 0x16446324c6b8756 0x11dc0178c5498cb 0xbc29b4c5588fa) (w 0xe0c6274c6d805a 0x2ee2627c47d08ee 0x15242974c6f84d2 0x29be0f48a6e98e3))) (q (q (w 0x16a2639c5d71595 0xc4c15a4c758aaa 0x18b41eb82c50af6 0x15ea63bc58b0c56) (w 0x18ac31684b90626 0x29463148a5098f3 0x31ee2be86350991 0x159e2b384bf0c6d)) (q (w 0x2944317831518f5 0x18dc25a862e862b 0x159c18a85690626 0x2eb44ad897918f2) (w 0x171c2e280db18ee 0x207a18acc1b0bae 0x79428e82b518f2 0x36c63b8c1b062a)))) (q (q (q (w 0xc562eb85c70b8a 0x185c161851b0e71 0x36c18a85679522 0xc562eb85c70b8a) (w 0xf662bb83d90af9 0x1d6c3e483ff13fd 0x17fc4784a5190b2 0x25c3a84c779172)) (q (w 0x2243b04c79811a 0x20ea63ccc790f9e 0x229263dc87d0c02 0x234a63ec83f0c02) (w 0xfc263fc8450c02 0xffc2d2437f86fe 0x213430088f09903 0x2f761fd8bdc9907))) (q (q (w 0xfec618cc310a15 0x1f2c0d1875c990b 0x17fc3ed4c8790ee 0x18044204c898fa2) (w 0x180c4254c8b8bfe 0x180441f4c8d916e 0x322e6458c8c991f 0x322a646c19f0fa1)) (q (w 0x1f4a648c5c5084a 0x1f8a649c78b033e 0x324c26a8799033e 0x324e1fd85050a16) (w 0x325616182f90e71 0x325e13581b506c1 0x1c443638c951076 0x2074422877f1926))))) (q (q (q (q (w 0x3266424883f109a 0x1b1c64a8c9710f9 0x23c43c88c930e22 0x2294469882f11be) (w 0x18dc2cc8c990c02 0x32444ad849f08c6 0x171c2e280db062a 0x1eaa417cc1b08fe)) (q (w 0x324642c87cf026a 0x141a649c6031161 0x18545d74c9589c6 0x1714589859708c6) (w 0x3e4508482f905e 0xdec10e8a24975f 0x15d461e851d0e72 0x256c38084bf12f2))) (q (q (w 0x20bc55d859108c6 0x171c2e280db1836 0x210c30188ae905f 0x141c58204992f) (w 0x18043ed4c998782 0x20bc2b34c9b8f8e 0x159e2e385c501b6 0x20be47b860110a5)) (q (w 0x229264ec3fb07dd 0x163c2bb4c9f8bfe 0x25c3e54ca187b2 0x2436b4ca390e2) (w 0x22652c8e7001a 0x9ec39c4ca784f6 0x3400487ec9953 0x72412c47ed90c6)))) (q (q (q (w 0x32ae00680090396 0x22656c7d90019 0x32b43684caf8fb2 0x19c59b4cad995e) (w 0x1fb259bc25d04b2 0x310459b47ed801e 0x32ae0078caa9883 0x32b2620cc41063d)) (q (w 0x1fc2656c7d9001e 0x21ec004800d001e 0x7f408782dc995f 0x171c3cf896c9963) (w 0x32d62ca82589967 0x85c16182d70601 0x32e65bd838a996f 0x14ba65dc50d0a6d))) (q (q (w 0xb2c18d4cbd8a1a 0x87410b8258997f 0x330e223842e9983 0x32fa2f5ca5f0bd5) (w 0x85c12b4a5f8586 0x17ac2f44257843a 0xff420488a68bd3 0x135426b87be8bd7)) (q (w 0x1ef42498776997f 0x2334249878a998b 0x217c26b87a4998f 0x332e2c385aa9993) (w 0xb72666c42918ad 0x16646174ccf83fa 0x334e2cb853499a3 0x32fc3d784e3119d)))))) (q (q (q (q (q (w 0x335e2eb862c99ab 0x97a35ac9c90d69 0x8d46684cd9842e 0x25162cc894499a3) (w 0x2a9266dc2350af9 0x146c5914aa58b9a 0x33545164cdd86e6 0x124c0d98ae8945b)) (q (w 0x11dc582811899bf 0x31b4100825e99c3 0x7ce0f98c1c99c7 0x13da672c1b70fa9) (w 0x113c5aa83dd138e 0xefc0a784c899cf 0xe6c00b804299d3 0x33ae1ba84128737))) (q (q (w 0x32b2676c3fb0a11 0x12c0964cef8516 0x30661a48c1899e3 0x2d1e2c38b471499) (w 0x18c252ec59314b9 0x16aa673c62d19ce 0x16ba679c5490b26 0x16441d44cf58b22)) (q (w 0x2c9e59383ee8753 0x18b267bc06f02ad 0x18b267cc5e5068e 0x32b42f282cb0b0e) (w 0x103c1bd4cfb979a 0x33fe0a884c699fb 0x10cc5ae80070719 0x340e1a8862e9a03)))) (q (q (q (w 0x185411283ab0ac5 0x339667287509a0b 0x24a2683c4d50fa5 0x14ba684c3ab0742) (w 0x2c6324d0b8aa2 0x14bc0fc81f5056a 0x284c57d8cad0a9a 0x2bee28685970afa)) (q (w 0x2742627c4ff189d 0xe244e74c658562 0x31960388c650da2 0x34361c58007085d) (w 0x343e1c484290da1 0x34361bd83bb1a19 0xe1c54a842b0da1 0x1e7c6878d0d06de))) (q (q (w 0x15bc0388c650b96 0x319628685970fb2 0x2e6c21583bf0da1 0xb2410b8cac9737) (w 0x2dec5cd85c50b96 0xf641b88383070e 0xe1e286859718ca 0x35c0698c4f0715)) (q (w 0x1ccc3684b9b800e 0x17142f085dd1736 0x1e7c2bb83bf0846 0x31941ec838706f6) (w 0x1cce28687d90b2e 0x153429781f913a1 0x17142f08cad0b1e 0x141c5841f16b2))))) (q (q (q (q (w 0xe1c1bd87330782 0x1f64632857707b2 0x2bea1c3c50d0b2e 0x107c5ac85c50bc2) (w 0x1cce28683750f3e 0x158c5d282a51965 0x8942974afb83c2 0x171c15a8b9b83f2)) (q (w 0x162c57d85ef195a 0xe2c399837b0b12 0x1400582370472 0xe1c2be8b510fb2) (w 0x1d2a57dc50d0b2e 0xe2468787331766 0xe1c5a8850d0fb2 0x273a1c3cafb139e))) (q (q (w 0x32b21c3c3870706 0x14342cb87339632 0x32b257dc3870bb6 0x171c632c2a5163e) (w 0x14342cb85d7062a 0x165c63283869a1b 0x176c3994c658a1a 0x319457d85668e67)) (q (w 0x171a57dc3870a1a 0x165c1c38afb0e66 0x152c1bd43878a1a 0xdbc50947338b12) (w 0x176c2ef87330ac6 0x32b415285c70f3e 0x1c411b8b51040a 0x14dc10d87d9000a)))) (q (q (q (w 0xe1c494850d0b2e 0x1b44100823a9427 0x17142e380db0552 0xe1c2868537059e) (w 0x18c2509c5971426 0x284c6564afb899e 0x14342cb85370436 0x2742509c3871252)) (q (w 0x32b42ef85c7054a 0x24a429b821b1a1a 0x31962cb850d070e 0x14342cb8a131941) (w 0x1bc0c04d0d98ca 0x326410086d100ca 0x108c3e9880f0f36 0xb1c2e287c9083e))) (q (q (w 0x178415282a9058a 0x1ccc65687550f3e 0x31943f18d0d0a96 0x24a429b821b0fb2) (w 0x15f41d883d9070e 0x143450985770afe 0xaac3cf42c78b2e 0x86c3ec8733195a)) (q (w 0x15dc1c389290a6e 0xb1c2cb850d1426 0x86c1558cac901f 0x165c1c389290a6e) (w 0x163a155c2c70a1a 0xaac2e38cad0bbe 0x284c2bb83d9101e 0xe1c49485370436))))))) (q (q (q (q (q (q (w 0x57a155c5970a1a 0x263431042c780de 0x1214244878c870f 0x1e5c24388d88913) (w 0x124c3c444898912 0x124c3bc480f9162 0x122440788bc9427 0x11d41d189e68913)) (q (w 0x31962cc8636901f 0x32663ca848711ad 0x32b2034c06904b1 0x1a412f4d0d8696) (w 0xbe41798cac80d3 0x344615587de9a1f 0x17cc2f88d138fb6 0x290e0db8a429a2b))) (q (q (w 0x345e110821b04bd 0x185a313c1930c4d 0x147c1bc851b094a 0x8cc6284d1986e6) (w 0x18da68dc31d063e 0x258c6724d1d8b36 0x339604b883e92c7 0x213268fc58b0c61)) (q (w 0xa1c60b4c35986a 0x348e28689609a43 0x26ba692c3fb0a15 0x164438049af89fe) (w 0x27762cc89dc8e03 0x310a575c59315d5 0x258c6434d2785ce 0x83e107839a92c7)))) (q (q (q (w 0x280a1cdc5dd0e81 0xd1407547418b26 0x1ce6007873881d7 0x332a501c59b187d) (w 0x45c6674c3f8b22 0x2b6e24c8ada990f 0x1d2a399c51d0e65 0xdac377474b942a)) (q (w 0x2b3e1bc8ace8ddf 0x2fea28bc51716f1 0x164c40b4b79835e 0x28400280a2902f) (w 0x28e2788ada8143 0x2e0218bc4eb062d 0x6d46024adb8b2e 0x24fe2cb893e9703))) (q (q (w 0x2625dec4eb1779 0x1efa31fc63f0cc2 0x1fb2330c8db0332 0x17bc2e347ed90c6) (w 0xac5a64bfb8f3e 0xae60fe82b8969b 0x3016002800702ad 0x2132504c59b1411)) (q (w 0x143458d4ccb8b0e 0xff43ba4b1b9252 0xff43d54ccf915a 0xb7c6554d298e9e) (w 0xf02696c2e51a57 0x147454a4d2f87aa 0x1464699c3771a63 0xb9416f8a8c9a6b))))) (q (q (q (q (w 0x146c28e85aa9a6f 0x34ee1c6847a9a73 0x2cda69ec2a5195d 0x2dec2b14d3f80da) (w 0x1c411d45638a5e 0x350e2bb85751a83 0x35064f58d4116a1 0x227a6a2c3630c59)) (q (w 0x31826a3c76707fe 0x329c0068d49801e 0x3c38e427b84f6 0x329e4758009001a) (w 0x1fa65cccb90a6d 0x34418e407f87ce 0x35362b685aa9a97 0x18da6a7c2af1965))) (q (q (w 0x16646964d5189fe 0x3c0e74d2d8a32 0x354e28c8009001a 0x7226aac2a30e71) (w 0x35660068d57801e 0x23326adc4490bd9 0x20fa26cc7bd09b2 0x1a2435b4d5d8116)) (q (w 0x1ade2bf89dc8d13 0x310611a85991881 0x2c126afc4250b89 0x4c43224d61884a) (w 0x3dc3224d638266 0x13226b3c6d51acb 0xefc56a4d6982a2 0x1654142825c9ad7)))) (q (q (q (w 0x35be04e82609adb 0x2a2e2bc8a8b0af5 0xc826b8c2af0635 0x2d6c36a4d7381a2) (w 0x35de16785c69aeb 0x11dc23e83a114d9 0x35e61d084a694db 0x2b4a6bdc4bb085d)) (q (w 0xab418d4d7d944e 0x36062cc857c9aff 0x360e4a285991491 0x32e26c2c26d0ea1) (w 0x2a943104d8783f2 0x17cc3ed4aa5895e 0x362e2f887e09b13 0x14d416782171aa5))) (q (q (w 0x11ac2398b150a5a 0x354a235c5490b26 0x2c126c6c2e305da 0x17b65f685ed0892) (w 0x29a25f6c3470639 0xd6a038c06d00e2 0x3c3bd4d8f9366 0x1e3c004878f001a)) (q (w 0x364e230818c9b23 0x3202671c63519c5 0x1a0c4ff8a270a46 0x22c1ff8957028e) (w 0x3c00481ca87ff 0xb74165821713ff 0x36566a98bfa9903 0x22726cbc2e905ca)))))) (q (q (q (q (q (w 0x243fb4d9989fe 0x366e451800f001a 0x255c6cec1350f5d 0x15245d24d9f8316) (w 0x292e2c88a4a9b43 0x36726d1cd530396 0xd0c18d4d9d828e 0xbcc17c8da29b4b)) (q (w 0xc1c11d8a4a9b47 0x92417982f91aa6 0x36a61a1862c9b4f 0x2428f8da710c6) (w 0x161c17c82f31b46 0x146c6a28c3e9b47 0x161c6d1800d0a3e 0x30fa6a2c2f305f2))) (q (q (w 0x3514007851b06c6 0x147c31682f305f2 0xbcc2c38d45001e 0x34e46554d4585f2) (w 0x2a3414185951b47 0x2a3617c82f31a8a 0x1e226a2c60111e5 0x1ffa083c10701f2)) (q (w 0x24387880309ae 0x200a6d3c00d001e 0x36ae006800f0012 0x60c0be806100f9) (w 0x4f40a3879a9b5b 0x36c609b87a49b5f 0x41c3bf80fb1081 0x66c0cf8766820f)))) (q (q (q (w 0x93c4a789569b67 0x4600680109b6b 0x1b4a6d5c8d11b55 0x237c006800f0012) (w 0x32960078ca49b6f 0x36e6127899907dd 0x109454e8a6d098d 0xeac4d74dbb89fe)) (q (w 0xe9c4d743ab8746 0x14a440743a7873e 0xdec5e18755135e 0x131c54e8a690756) (w 0x24ca294c42509fe 0x36fe6768dbd812e 0x1f526e0c09707e5 0x25c44f4dc3832e))) (q (q (w 0x9ac1af4dc58faa 0x37260ce835c9b8f 0x151a6e5c3e70b1d 0x462108c5250422) (w 0x2c00282f505c6 0x2c9604b8b249b9b 0x28426e7caa31689 0x1cba6e8c2690112)) (q (w 0xaf40e385d30d56 0x17f430188ba838f 0x147c28d86168d57 0x299c483887e8e5f) (w 0x299e10e8290920f 0x2e405a821f0521 0x375614083649ba7 0xbd46ebc2fd1b35))))) (q (q (q (q (w 0x376e15785c89bb3 0x2e8a6eec0d308ed 0x62a6efc5910b0e 0x226a6f0c1470112) (w 0x6943e84de387f6 0x379e43988b11bcb 0xce26f4c4db0d99 0x14844aa4339866e)) (q (w 0x137c26d86d49bd7 0x37be21e85169bdb 0x2b926f8c3bf0af9 0x137c6f44ae5891e) (w 0x93c00d81ee9bd3 0x904482401b849a 0x14bc68b85628483 0x37ce24586cc920b))) (q (q (w 0xdea6f5cdeb116d 0x3cc0c44df596f6 0x1c6c120801a9bef 0xf4436a86cd0d2a) (w 0x14242a185410916 0x264c2d285a30a16 0x6e36186c5144e 0x1804355850d116d)) (q (w 0x17c428688ba8483 0x16122a1c8bd12aa 0x31b41c5458587a2 0x285a34acb7b0a6e) (w 0x1354284471b8136 0x37e60d187d0942f 0x2cce5698b331939 0x1eb2197c32f0c8d)))) (q (q (q (w 0x25c0c54dfb89c6 0x187c5728b3a9bfb 0x1afc36289c91326 0x1c843048b728c3f) (w 0x38060a186389bff 0x342a701c6ab1081 0x16642868d0b83ea 0xa8633482a09c0b)) (q (w 0xd7a334c1350f59 0x1fea51fc623147e 0x22dc2b38e050bb6 0x21044ae86010482) (w 0x1e7c2174e059c06 0xe643774e078b96 0x10dc1cc85169c13 0x14242838297078a))) (q (q (w 0xc3402884af0c42 0x1abc4fa89c90e0a 0x14626a867f121e 0xa5e4e489f51549) (w 0x33b2552c08104bd 0x26940c74e0b8e0a 0x102450b4e0d861e 0x383e08186388813)) (q (w 0x103c250881306f5 0x1b2a409cab5081a 0x30400c8e118732 0x18841e780550886) (w 0x62c0c485070a12 0x264c39f816f02da 0x1acc49a867b0c96 0xccc09a84e3061a)))))))) (q (q (q (q (q (q (q (w 0x384e06d89788887 0x38560a384d5170d 0x2bea70bc99706c1 0x264c2d185090afe) (w 0x2bee36186c5144e 0xd4a70cc2250b55 0xb41d64e1b8596 0x3876487818a875b)) (q (w 0x387e48786bd1b91 0x33ca710c4d717e1 0x4d41864e238b0e 0x96e2cc825a9c4b) (w 0x2642541ca830e21 0x175c3174e2780d6 0x38ae17e87fa9c53 0x28ca57ccaf90b5d))) (q (q (w 0x165c12085670c22 0x21043008e03116e 0xdea120ce0512ba 0x18462d78a2507c6) (w 0x383a512c13f1c01 0x1a841294a3381fe 0xc3c70686b105aa 0x380626a86208d63)) (q (w 0xc52701c263049d 0x16341bd4e058a1a 0x383e06d82b49c1b 0x37d2716c58719e9) (w 0x37d62cb850d0bba 0x1842717c1070fa1 0x2246c746118896 0x51c14b4e3184d2)))) (q (q (q (w 0x8a45224e3389aa 0x338c5048a2504c6 0x222465c8c6d0026 0x9040ff885b0ff2) (w 0x2546044a458b36 0x132a71ac189031a 0x282400984cf1c4e 0xc34114812f1812)) (q (w 0xa5415885c312fa 0x291471a80f305ba 0x226c5728ded1396 0x137c26d88af1a3a) (w 0x25546ff81ff09aa 0x1b1448789351326 0x22240d2835d0d7a 0xcac45887f91166))) (q (q (w 0x1f4412088bd10b6 0x841dc83f2915f 0x272c0a18c090dba 0x2b940c5818d1bda) (w 0x137c26d889b012e 0x27bc4c98dff09aa 0xd7435e86c5121e 0x1fe44598889034a)) (q (w 0x22f442d832b1162 0x1f4445f88af104e 0x22be2f888ba8dbb 0x32e236ec8bd0dba) (w 0x37a4609497d8a1a 0x22ec2f888bc948b 0x51c0ae8e329813 0x38d617687fa9c4f))))) (q (q (q (q (w 0xdb43464e3785c6 0x90471b86dc8d1b 0x1a2c37984948dbb 0x33f62068cfc9c73) (w 0x2cea57cc57f15f1 0xf3421e851703b2 0xe644e486230c42 0xd7c5ff8b2b0d7e)) (q (w 0x188a1ccc4d50656 0x1b144e4899315f2 0xfdc6f74af98d7e 0x141c605862107f2) (w 0x3cc48e4def8a12 0x38f671b82409c77 0x18b236ec6dd10e5 0x140271fc2cf0596))) (q (q (w 0xb2c2e4862f096a 0x1fea720c2cf0586 0x39161708e4385d6 0x390645e8e41115d) (w 0x1fec11285431301 0x90431b89551c82 0x150e71e88270dba 0x2972413c50d16d5)) (q (w 0x161c6a04a5d881e 0x22f41248955115e 0x6a6a0c6dd0a86 0x222435e892d1bc6) (w 0x148412082d31166 0x18bc2c58df48037 0xca43d68b550c62 0x2dec00d835f0646)))) (q (q (q (w 0x216c45a87fb03f2 0x209c286826b0c32 0x22bc45c88bd0482 0x21cc4588d4112aa) (w 0x6e45e85430dba 0x150e2a5840f0b61 0x2d5a00dce3d0035 0x379400d46dd94ba)) (q (w 0x255200dc8731162 0x6e00d8e3d0b2e 0x1fea457c09712ad 0x90400d82df05ca) (w 0x35061ae888494bb 0x378e2fa85fb11fd 0x379648184d51199 0x22aa499c9330a15))) (q (q (w 0x8cc5c94df58116 0x38f62fa88aa9727 0xfc2720c5f51105 0xdf429a4e4788b6) (w 0x340e482dc9c93 0x392e6aa800f0012 0xbac726c5f5194d 0xd5c18e4e4f85c2)) (q (w 0x394e04b88aa9ca3 0x72a59fc0f3167d 0x253c1294e558472 0x190c609494f831a) (w 0x39661758daa9caf 0x17442e7805501c5 0xcec390816f02da 0x15655686bf0cf2)))))) (q (q (q (q (q (w 0x38e60b85571099 0x2c022e7c2350151 0x117e563850708be 0x117c22c845d165d) (w 0x27bc6c983f088bf 0x396e38887050d0e 0x142c22e845b1409 0x1a2419e445d9cb6)) (q (w 0x281604489888d13 0x35ba72dc50d07b1 0x170c2b34d6f846a 0x138c3cd45c38b82) (w 0x28161348a049cbb 0x397e42585491099 0x17ac3b083fb0edd 0x39861578de28bd7))) (q (q (w 0x14d254dc1371535 0x5c418e4e638aa2 0x180c60b417782ee 0x13541fe889c9ccb) (w 0x16c2733c5070a16 0x1dfa734c5570516 0x33943e34e6b8c06 0x39260f48e4899cb)) (q (w 0x115c08380fd0ef1 0x39b604b818c81fb 0x7c412f4e6f81f6 0x17c44754e7184fa) (w 0x7c410e825e9ce7 0x27fe00689fe9ceb 0x27a473bca911aa5 0x340ac4e798bae)))) (q (q (q (w 0x1b1c5184e7b801e 0x42431e86709cfb 0x39fe14587388ce3 0x392a740c58711f5) (w 0x18b2741c2eb05c2 0x2a6a742c347059e 0x28544734a9b89ae 0x3a261458e2c9d0f)) (q (w 0x18d42ab828b0b55 0x3a364738ca49d17 0x18d46a989ff0aed 0x3a461fa8e2c9d1f) (w 0x18c40f3856f0995 0xd240a8862f063a 0x252a0f3cc1909de 0x132e13583fb15f6))) (q (q (w 0x2bd22b7c5590b61 0xefc2bc4af584d6 0x273439c831c95f7 0xde427b89b69833) (w 0x27347254e9386ee 0x2bd45428cec9d2b 0x3a5e1358ca2950b 0x2f961fd8be519d9)) (q (w 0x3a663ba84d50ec9 0x28c25f2c26b17c9 0x1f8a4cbc3fd132e 0x133c0c04d079a0e) (w 0x24b416a82509d37 0xcec47e4e9d8d7a 0x4dc4644e9f8f72 0x26544a54ea18f72))))) (q (q (q (q (w 0x1db2752cced1d47 0xc82753c7590c02 0x344a754c73913fe 0x344e3e386010bfa) (w 0x1dca715c2f51c55 0x17dc4214eab8bee 0x214a757c8cd1d5b 0x1b2a758c9030bee)) (q (w 0x4c4099810307ee 0x264c0c5818d0a12 0x1b14245848f121e 0x138c58181318d7a) (w 0x22f43d68097155a 0x226c42088bf0fa2 0x222445987f910e6 0x24c07f80548d97))) (q (q (w 0x1af4487818b0312 0x1fd43d58137155a 0x20fc43888ab110e 0x1566cc88ad0f9e) (w 0x1ebc58181311559 0x233446187fd1116 0x1af43828dee8263 0x17f433f890f1392)) (q (w 0x225c3de833b188a 0x25c09885f7012e 0x1fe619d8dfe8263 0x4c609887a310a2) (w 0xcd619a83f7180d 0x1424283826504ce 0x1c141b08d4115ca 0x1efc622890f0d7a)))) (q (q (q (w 0x23b440c8903119e 0x4c604b81311132 0x1f8c3f087f90f35 0x28b402a89e10262) (w 0x239202ac6cb09fe 0x125437a836d0bfa 0xda41e3843b0726 0x1c441f783f10a16)) (q (w 0x4c61fe8e7d0dd6 0x332a1b6c8c309c9 0x1b2e2bf872915ea 0xc8237ac9470d79) (w 0x2202420c9ff1cf6 0x1bd41b048b38bfa 0x138426e86d48deb 0x251e748850889bb))) (q (q (w 0x301e3d189231889 0x2b9428483350a0d 0x1c14132826706ba 0x135c48786f50d7a) (w 0x203447088fb0316 0x1ee44498ea11192 0x10344a14335812e 0x161c71686310c5a)) (q (w 0x13fc37a82631287 0x132c19a80a9012e 0xcd64e880a909fe 0x18b414585df195d) (w 0x33b443f85871286 0x17c448788810e0a 0x328c43a84d7188a 0xcd444187a70f96))))))) (q (q (q (q (q (q (w 0x2bd219ac0a909fe 0x27bc5138c9d14e2 0x290435e86c30452 0x25c31a826b06be) (w 0x250e598818a8997 0x2cc46224a419d42 0x25c3de88cd14e3 0x210c53887a29997)) (q (w 0x29c604b8ccb0bee 0x1f744c98cef128d 0x135c1ae8ea50d8a 0x251e53887d30f36) (w 0x142443f83f51d11 0x135c487870519da 0x328c43a8caf188a 0xd1c4a387a70f96))) (q (q (w 0x2a427f83350646 0x251e2678508866b 0x25c538c3230de9 0x35062868cb29997) (w 0x8a46f7c1e904a5 0xabc6b88a7d0c9e 0x17c446b4e898226 0x3ad60898e829d67)) (q (w 0x62c440812f1061 0x3ade38886870be2 0x387275cc6871889 0x240270ec6bd025e) (w 0x3a4c7414ebb8be2 0x117e0a3845e9d7b 0x3afe19481351285 0x24bc28383f909b9)))) (q (q (q (w 0x1376325899315ba 0x3b0644e813d0f55 0x20e2147c221051d 0x1af45184ec385de) (w 0x1d844ac8a31921e 0x132a762cc791b32 0x3b1e46788c90656 0xcac50282d51c61)) (q (w 0x22ba502c843119e 0x28165028a319462 0x2a44718c7391cf1 0x265c0988e798bae) (w 0x2c9a098c72f0c0e 0x1a1c11486e70d96 0x210c4578db50d06 0xff450282f50262))) (q (q (w 0x4c608e863504d2 0x1dd2028c32b00a1 0x1db43b880511c0a 0x51c45786010bfa) (w 0x4c43ac87650ebe 0x31e427f84571d8a 0x2a4177849f0c0e 0x4c6245836c80a3)) (q (w 0xfbc572892f078e 0x265c73e86eb0e22 0xdb61fe88cd1116 0x1dc10786550cb5) (w 0x2b4128850907a6 0x198c3508705015e 0x1a0c487822d0456 0x51c4578db50e62))))) (q (q (q (q (w 0xff4502861906da 0x3aac3ac420f84d2 0x31e427f8ec5041e 0x187c304892e841f) (w 0x8ac26d84df1326 0x290c2ce8dff0d8a 0x233c763832b18de 0x8ae44588c307fa)) (q (w 0x142449783d30261 0x1c14098c0ad15ca 0xff4341890f0cc6 0x264c098422d9116) (w 0x4c644583fd0cca 0x1a8c1af8309049d 0x8b40c581310d8a 0x9a4466822b0c32))) (q (q (w 0x389a115ca310263 0x235a116c6af0656 0x21921b6ce050bfa 0x28ac716461f8c02) (w 0xfd44338aa710da 0x1af4382850919da 0x25c6648c45121e 0x195642c885d0f4a)) (q (w 0x1acc1af824b061d 0xf3c708424b8d8a 0x1424283843f0182 0x264c0b6816f123a) (w 0x135c125867b0c96 0x366476087ab0652 0x23c44387f51142 0x23e27f8093012e)))) (q (q (q (w 0x3241e785bb1c11 0xc342848507086e 0xca426b8e2102de 0x22846cc8ec10f56) (w 0x1eba049c4ff08ae 0x367c48786bd0e76 0x24a060c4ff011e 0x19fc4fa86af0cf2)) (q (w 0x23c6cf890f0e0a 0x17dc3de408f89fe 0x98c74840938f46 0x132c1af85091482) (w 0x154049832909ae 0x367c48787050d7a 0x141c1d98df280ab 0x5b6572870d0193))) (q (q (w 0x5b426984d10d99 0x3044609416d95ca 0x1ecc3ce87bd02da 0xca459843cf8f52) (w 0x196e68a87e0887f 0x199632d82ef1a25 0x38f233cc22904a5 0x69460346b385de)) (q (w 0x18841e682468d97 0x27fc18d42478c3a 0x265e4e68739079b 0x3a3a502c2f51aa5) (w 0xbd44cb4a318b0e 0x1af44a5499785fa 0x20fa521c90f1483 0xd82553c89b0c06)))))) (q (q (q (q (q (w 0x35545f64b279826 0x1ce44204bed801a 0x2a9c359889a9083 0xbf473287fa8d67) (w 0x14044ae8151146e 0x5445e48e4c954f 0x31be2f88772980f 0x37b2603c2eb180d)) (q (w 0x301c7214cc98672 0x2a9c17781511792 0x3c0084aa78a02 0xd1c75440118012) (w 0xbd417e8e64980f 0x1ce26dace2b1a2b 0x36d44ae4df38592 0x240a704c2ef1b6b))) (q (q (w 0x1af42fa87bd155a 0x694097818b121e 0x3a5416c83cc9c23 0xb841ae8323079b) (w 0x1af470889b705d6 0x4bc25b818b121e 0x12de0548097034a 0x12dc1708e611ca1)) (q (w 0x14045538db51c12 0x13743624e118d66 0x201444787b5090a 0x301c653835d0a22) (w 0xbac1708c190646 0x69470484b71c22 0x1acc28080a9012e 0x36d47228db5154e)))) (q (q (q (w 0x14003815e896f 0x346d086d289bb 0x18d4004800f1aa6 0x20160a388388d67) (w 0x6a447c07b02f5 0x16a2553c4b71a2a 0xa3e31a85af051e 0x117a553c2ef154d)) (q (w 0xb846534c1989aa 0x393c4ae4d1585d6 0x12de25b801b154e 0x28421dbc05d076d) (w 0x36861b08aa79d3a 0x29c26dac097034a 0xfca538c097034a 0x50421e83f9143a))) (q (q (w 0x1884284852703da 0x264c425818b04a2 0x243c49689ef1392 0x1af435f86c5102e) (w 0x132c1af89b1109a 0x1f9c42184d514e2 0x25c0d28db5108e 0xd2437a41ed8152)) (q (w 0x36d442188530d96 0x7b404b84ff034a 0x232a0f6c0a909fe 0x18042fe88c71026) (w 0x23243b286cb8e5e 0x12dc24f84ff1086 0x23744488e568deb 0xfe415082c0943b))))) (q (q (q (q (w 0x1c14283850907ee 0x135433f890f1392 0x62c0a28a328543 0x3034519c2a1031a) (w 0x694470880d1126 0x99c132826b012e 0x22441604a71866e 0x16bc55a857f11ba)) (q (w 0x14241fa83f707f2 0x243c4e487050a0e 0x2872704c6350cfe 0x14241fa8ab51012) (w 0x8a412986a31326 0x40c0978145063e 0x6340c582d501fe 0x18042fe8a711c12))) (q (q (w 0x25c26a8263034a 0x212a07fc3370646 0x1c142fc85091782 0x211c26a890f0542) (w 0x40e426883d0fce 0xfc41fa80e30b61 0x8a412986a30dd2 0xc7c17a801f0042)) (q (w 0x6340c5812f181e 0x20f44268c130206 0xcdc07f88470fce 0x98c0d286350646) (w 0x25c133826504d6 0xbd439c832081c7 0x24b412982291522 0xd7439086bd0b9a)))) (q (q (q (w 0x6340c582d5025e 0x25c39781a51662 0x40e57c835c81ff 0x135407180ff109a) (w 0x98c24f81a50c6a 0x301c40d40e384d6 0xa864cb88fc81ff 0xfd42d88e2d13f1)) (q (w 0x243c38286350a12 0x1ace17e86b285ab 0x265e24f872f05ea 0x305a150c6010542) (w 0x17e44cb49f99522 0xbd44fc85d7109e 0x127c1508853109a 0x62c09780fe8543))) (q (q (w 0xbf41ae86bd121e 0x38c150832305ea 0x127c39781a50dea 0x9a41358263012e) (w 0x2a425b8dd903da 0x17f451940e385de 0x225c0d28337181a 0x22ac04b881511d2)) (q (w 0x40c133826504d6 0x98c0d2863509aa 0xdea07fc26b11f6 0x1b7447f858d0146) (w 0x18d44b085fd0a86 0xd24081c85111d6 0x9a44818773066a 0x98c13588fb01fe)))))))))) (q (q (q (q (w 0x13fc46681a51b6a 0x214405484b71156 0x23ac74141ed81c6 0x10f430e42a18226) (w 0xfe42d786d50afe 0x142428383f507ee 0x19fc48789c90e0a 0xbac006443d8c6a)) (q (w 0x12dc15081ec8deb 0x7c33840e381c6 0xa862fc88f483db 0x19c608988a31d05) (w 0x20fa4cbc5f11151 0x1b72338c5f70ce2 0x1b7631a85431c1a 0x38c4fcc4ff1d59))) (q (q (w 0x332c0544a1d896e 0xe246694a33834a 0x2ad62fb80e294e3 0x264c1f98ae50191) (w 0x94c35180c98dd2 0x7c18f80210452 0x62c0c6812f181e 0xcdc19c843d1826)) (q (w 0xc8c04b81a509aa 0x1b72374c26704c6 0x17c44278af98146 0x214c19a895f92be) (w 0xc8c30381a50dd2 0x1f9c423884904c6 0x1d64135884d107a 0x28745198269156a)))) (q (q (q (w 0x2a407184b70ce2 0x5140a081ec8dd3 0x243c496818b04a2 0x28ce1af89890d7a) (w 0x257a55ac4d51bfd 0x2ad442983350692 0x132c42688490c0e 0x28cc134875904c6)) (q (w 0x69404b87e7107a 0x287437485f7023a 0x12dc22b80e30ce2 0x239c74143358152) (w 0xc8c0d28e890be2 0x1ba605480970226 0x13fc4628eb50669 0x70c129495f896e))) (q (q (w 0x27347414a1d838a 0x44c04b8e891d76 0x6943748ab50152 0x44c4778e829783) (w 0x23bc1a48ebc91df 0x13fc0d28ab51782 0x19c419a86e90226 0x38e4af84b701c6)) (q (w 0x98c13586cb1191 0x69405480511b6a 0x127c27f8d9910ba 0x233417784ff1086) (w 0x33589fe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,125356406538375),(6,125356406538379),(7,125356406538387),(8,1026919682362441744),(13,117660630597718),(14,827042477460455760500823244872),(18,70427603630808318149271692),(38,954875282531164297),(40,338958294044786128304984455545866600841247),(42,102032482239890504170422748745022597925652987361756824418686009358),(52,1071953480082833547),(56,1094495120404078731),(57,7453272820385374634123),(63,130302598029450),(71,37056591486835926652483912903571013663),(73,136351656935452),(80,11678122127),(81,9335146994218279608473),(84,1425454),(96,37056591486835927095205770672600252447),(100,4784061122625832501565616253937743593889595406),(101,127242468005662085500534803),(102,8117414157133615882380),(113,552179292860487098827079688223),(116,64383048328715367900954771),(117,8117409665079062012051),(126,819738700904062999),(127,337597162751551795671320824293889843519519),(129,2821381867769626281093272144475286437014675576),(131,963870386016215063),(143,47525417885100442990887960881211252750),(152,185596004011712299554874219616586366172921014656311310),(173,119859250954395),(174,1414228693312036890),(182,4516380077766641104394520402734461919988809759),(187,995398333932773533),(195,41377110018849265374749839898748346400),(213,11806208973588706598929),(227,36272091640008663909163026),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(237,14905419600110310195234),(238,92918531571846),(239,99515601338502),(243,1139547059864952989),(246,1744450650321166890626576512335882),(247,10847144912192706764806),(249,8781442908838773792903),(258,71939609680754869359984774),(259,126456052433063),(260,1035923583082487942),(261,1035927981128999046),(263,22655762204391709806455744494983912145850095337496),(264,1621361843598065703),(277,22655762208460973843615937111690443756593798586382),(278,1032515439619671655611617468447),(279,1342097980676988938),(280,1342104577746755594),(285,102266259726474),(288,14362787926),(291,63140865388219903148654454255768895554),(293,1059696320886729280101571313679),(298,100067437764751),(299,96218677321870),(301,792729753094504590),(317,71939498851661743459262606),(327,72846488499401277683646608),(331,1032515441575152628765896966170),(336,136354877866099),(341,16309346334),(346,837769598330101906),(347,8929070911221921120426),(348,73146875099735434166681735),(352,517249969341432039186687935647780430217282),(355,981896331680506002),(362,390685534335219050497383392133517226508320),(385,74960522106096258303393944),(394,1139547611231699126),(395,1139534965237194939),(407,67964488909674795449303759492183556130),(410,37056591561135603598893640938676559903),(412,123617277192009961460531234),(438,9335174024610055979063),(447,12322888959833724805134),(448,12027736550504451858438),(451,37783211944482009084559392),(460,1393959929388056814236432653625227009948254240),(461,1139544312226996437),(467,1094495120404390089),(468,132506990485680),(469,1094502817254269129),(470,1049465169229701263),(475,1486230763086635035),(476,1486237360156401674),(486,76472970652702453420949672),(487,2158012658710026208057310088755749180731469163049177571356),(492,130857051988138),(511,2292167328366708793777896890294289),(516,106390084321065885076029457),(523,2332724719933924086383570313297926),(525,12470512451469814947858),(542,4549742704704989144384223925503853759912493088),(543,1292568831142920221),(545,20771215915279992755492794126762762269),(554,73752592536779443454320793),(558,29319661219454985995280398),(559,29319845736439718850330655),(565,9187564043226113040535),(580,136353804386393),(592,1121521666105114777),(593,623997044361412295409798979800),(603,552185942136962420024636088351),(613,4523257145382567004467732116930591),(620,9150566931049000927325),(622,119859250946183),(626,2515266406971510306941989988876316),(628,1026942225773822109),(636,138553297944732),(637,12987016787981636993041),(647,16242229475),(651,297140974714950986839901093940),(660,8966167083895043580058),(673,8892402627246401388689),(674,7627077364375599745628966268502056),(675,13282196222757367775272),(685,1121530462063894697),(686,1117024664621465768),(687,1080992019110232232),(688,74962293209726508034818248),(689,74962256325246109491724454),(691,1121530463943147702),(695,8892402614602017669289),(705,999917329071677587),(706,307042076661126502511570075692),(711,138554573168844),(737,1121529912039489715),(743,12550758446),(745,13724918087124272185396),(746,13724936101522781667380),(756,9150688575525389566132),(757,131951059804241),(758,76171366630310925731004551),(759,1135043461982617780),(770,15053083658781287170102),(776,72846562308902719162286256),(783,126456319918135),(787,10551785325185745502233),(796,14351864145614343323654),(797,76473745663674071132086487),(798,14499438098204019736582),(799,1582191371073917348503010435743750),(800,14315123789751604543522),(801,14942159955973048975366),(802,15089733908562725388294),(803,15089887040847405711394),(804,3023169),(805,3514655),(806,3547451),(807,91583030719768197303885838),(810,4422025854442364239969465491783711),(811,3350793),(812,3219725),(813,2031646),(814,3350797),(815,3186959),(816,1134992876326101023),(817,3481873),(818,1253406),(819,3547409),(820,7895909072372517560347),(821,309517654212968340240143351840),(822,3350805),(823,3186967),(826,3449113),(827,3547417),(828,1360181098864492558),(829,3514653),(830,3023135),(834,16644751456),(835,3547423),(836,2515266397298923014271456770277404),(837,14499591248083033849922),(838,19940732384038548716911702532657004598),(839,3187015),(840,133606032556210),(841,3186983),(842,8781690634858845749391),(843,3186987),(845,3350827),(846,10551974489564368805902),(848,3481903),(850,3547439),(852,3350833),(853,16242098231),(854,134156727763125),(855,3416379),(856,148570638399438489150583685134),(857,5050916747325201274500204272492646),(858,1878131345130750012),(859,111063225196653),(860,3350845),(861,80273610948675),(867,3547457),(868,14647165200672710262850),(870,14942313105852063088706),(871,80273610948709),(872,80273610948638),(873,1035908187906162790),(874,15052993570294320398402),(875,1089951383434608754),(878,42041723999409659682921513796647493777),(881,1508768004824694864),(883,3481935),(887,282280555275775397087943393298),(890,1026921332435263627),(891,29319698112943135964528654),(892,1121529911972389045),(894,3514715),(896,132506319544525),(897,1080944184179867760),(902,12765561280205473407007),(903,702641815480746012),(908,8892402627248079315142),(909,8781492448984833335435),(910,1116972981198831736),(912,4612208486566060326944),(913,1589814654229102662),(914,130857722667147),(915,1094507216106086601),(919,16711983320),(920,3579064710499651502097),(921,1085497817962438868),(922,102266595106962),(923,3449209),(924,125356406628520),(925,1441187618846146589),(926,8892402621749313249456),(928,1085494517078286505),(929,7708172360418669915138071471022162),(933,9298276039463033012434),(938,133605831188693),(939,62871706699349633019265160),(957,684627416971264024),(958,8892402627796627103889),(975,133605831123122),(976,139104396050640),(993,24181431311140196295327758),(994,1085498367919333575),(1010,24181431293125797785845774),(1012,819735405792378934),(1014,102266662355002),(1016,864771402066083904),(1017,23879015370781403396653070),(1019,80273610948686),(1020,37783396411922745173213213),(1021,117659825143894),(1023,981864992377716826),(1025,80273610948704),(1026,6863008500583537827867),(1027,16175128798),(1029,8296213655892576140887563882840074),(1031,8597218688323234226386),(1033,5050921703014662684863250532868241),(1035,5050916748228279694518374927663136),(1037,138550546071676),(1039,626472924476854018960980017339),(1042,596759038582136555363808968904),(1043,1139544311891157173),(1045,76473745663678469782593736),(1046,999917328870719511),(1047,138553901629564),(1048,1094478076094898330),(1051,1121529911972421813),(1056,8412697185146740474012),(1095,66498483964537087903039633),(1111,86441553765684210439553055),(1113,133053792387127),(1154,614090803816416128956676489358),(1155,8855301942176215605295),(1156,12322934001327489499206),(1157,125359158403281),(1158,11142049619144025038865),(1159,3383583),(1160,2629919),(1161,1445673074652561430),(1162,1117019161626460249),(1163,1445681871819456526),(1164,1292568831210160160),(1165,1117024659184681049),(1166,10551947470165694996502),(1167,708176663915671775896394014742),(1168,238048629882912),(1169,157784281055264),(1170,103366643826715),(1171,837722313356206107),(1172,133606233923782),(1173,1026940026482163865),(1174,3383599),(1175,12986944725439260139551),(1176,2892063),(1177,29319698112917294823948302),(1178,3383611),(1179,8892402629995448893585),(1180,8855473062466563088465),(1181,100617260703894),(1182,166580374077472),(1183,74962367014717751138255046),(1184,1026940026280878283),(1185,2398346963154150572046),(1186,102816082608270),(1187,1585388571379499040),(1188,103366643761179),(1189,1441214007527989280),(1190,8855419025868775497821),(1191,14206428078128464511811598),(1192,68916963040788673358667911),(1193,15436791929),(1194,16644882646),(1195,10551947470165694996494),(1196,86441775180659589822799886),(1197,9003105606939157643476),(1198,16644751542),(1200,16644882614),(1201,12886081569),(1202,226503757791264),(1203,1094477525801844870),(1204,124809200476250),(1205,1441220604597854256),(1206,138555110105300),(1207,109962371203209),(1208,999917328803635350),(1209,126457864577158),(1210,1364608281359892494),(1211,1121529913381937353),(1212,102266796662930),(1213,2629947),(1214,8966189603542111928454),(1215,8523395679382683443335),(1216,8781695141208057634991),(1217,9187564043226314105007),(1218,1139547611231568050),(1219,1139543212849643722),(1220,19647258394216945615552526),(1221,1715924790516842528),(1222,1715924790516776992),(1223,1121530463808848073),(1224,963850593868234838),(1225,3514721),(1226,2892097),(1227,16241336398),(1228,2744623),(1229,1292586425543950368),(1230,1071953480082661515),(1231,3383643),(1232,2892123),(1233,1562782060006162458),(1234,2580767),(1235,3121499),(1236,1134987379708313724),(1237,2028448957264014187371642338213922),(1238,8781690611216795689130),(1239,1094495120471548102),(1240,29319845722916825407553568),(1241,1445681871819423758),(1242,1139536612692541596),(1243,16980418780),(1244,138555109851260),(1245,12214804558),(1246,16644489294),(1247,117660630564928),(1248,14362787870),(1249,138550679928919),(1250,1040432131183337622),(1251,1139536064883155144),(1252,3416445),(1253,14315123807345938333762),(1254,16980418748),(1255,16644751390),(1256,16644489246),(1257,16309330098),(1258,846779546229497995),(1259,103366643826827),(1260,824241204979908742),(1261,1071959527463968934),(1262,129755929600175),(1263,136355683762240),(1264,136352328237120),(1265,16644489312),(1266,133055269830720),(1267,8486502191785355919560),(1268,1139547611231699122),(1269,133606502359210),(1270,19647258394225192422604814),(1271,3383631),(1272,2892111),(1273,1589814654229069838),(1274,3416411),(1275,133606166642866),(1276,1004420926618411098),(1277,1139547611231748312),(1278,2744607),(1279,125356406562984),(1280,9335137999662871871633),(1281,1040428282691272873),(1282,136904432746649),(1283,1044962120432017583),(1284,1040432130981970062),(1285,1134992872366907451),(1286,8486340029205837258813),(1287,8929061886975671803965),(1288,2398292919958622093326),(1289,684613670324084766),(1290,16309330130),(1291,12987070831177367158816),(1292,72846562326922064265871494),(1293,8191327264458348347539),(1294,166029410197518),(1295,614091106047893552814687125672),(1296,16242098279),(1297,1035930179346415643),(1298,117570471193471488694116358),(1299,3481969),(1300,1071986465096032395),(1301,175933739245600),(1302,138553096110173),(1303,138554573168849),(1304,9335137994166521725096),(1305,8313249584208393225750338569944852313174033235982),(1306,7969930299079226892424),(1307,12550840474),(1308,2398346977998832664602),(1309,9298280542513307254996),(1310,2028404384168011861222355525255174),(1311,63144820767615710193695396619493015584),(1312,1855545173246074912),(1313,1292595219824762912),(1314,170157800778040553344717729201773397532706),(1315,130857051578507),(1316,130857051480203),(1317,139104396001450),(1318,139104597450972),(1319,76472970805842434749710536),(1320,56220363783318729667117082),(1321,8191345281055680061587),(1322,139104060407989),(1323,1139544860908855477),(1324,11585073225236054728730),(1325,139102985756733),(1326,14362820694),(1327,12550840490),(1328,1139544860908855483),(1329,71939646493174924548374592),(1330,1080959577744744497),(1331,131954281685166),(1332,1094495120404332698),(1333,999917328870465671),(1334,68916963067816319242567830),(1335,100615380688935),(1336,1044962121572728967),(1337,76171514204269013838266580),(1338,75264635363109006095352008),(1339,126455515504774),(1340,8486326530506415587462),(1341,106115020226720),(1342,1094477526070509718),(1343,1094477526070542490),(1344,1139543212178481356),(1345,1589803657770450970),(1346,279807093454708262015361998880),(1347,29319698112943136233275424),(1348,8966117539351138853014),(1349,133056746307754),(1350,139104932995265),(1351,8966135555399117086874),(1352,136905573990569),(1353,999917328870744214),(1354,1071986468854644940),(1355,226503757889568),(1356,1292586425544015904),(1357,29319808829410534100279318),(1358,999919527894032538),(1359,10551929440923711389721),(1360,1094498968359362743),(1361,2842911),(1362,1071953480082833423),(1363,794777152295140920940162179086),(1364,134156727935186),(1365,1292566082363932698),(1366,1441220604597633053),(1367,134156726722611),(1368,62871485144761566481203340),(1369,9187564047074940551344),(1370,37783396411922195417628704),(1371,9297978704020017471542),(1372,27808651491856696322809878),(1373,1974494),(1374,1292586425275514912),(1375,29319698112917294823981070),(1376,1094498968963268755),(1377,10551803340134145040406),(1378,68916704768357243251392650),(1379,29319845736440270149648410),(1380,1139541562776838349),(1381,1099011914909311159),(1382,104575478007447634317598735),(1383,9335174029561080512725),(1384,29319698112917294823981078),(1385,13577312604388730871887),(1386,8191340772507713495179),(1387,76473745632148873740386504),(1388,1094477526070411403),(1389,1094504467327066330),(1390,8296213655892576140887563882962958),(1391,8523395679382683172999),(1392,8892402627248079167657),(1393,869297544366366874),(1394,12987052816778052313120),(1395,851278747542053002),(1396,34156139337730741036646417),(1397,1121528814205984976),(1398,235299850911776),(1399,1873550777474809888),(1400,69521204589670402100478086),(1401,10551893412126692425745),(1402,111225344855148633803726895),(1403,37782916796576828725092377),(1404,2821375062122450153797852430227207038304460945),(1405,1071986468384489611),(1406,71939609680746622754275463),(1407,1562802403186180128),(1408,1589788262728417302),(1409,4612122915974116802589),(1410,999917878962176135),(1411,68916963058801972490772634),(1412,76171477315283916290687186),(1413,240188176272891670370858786847),(1414,29319845686895725909377038),(1415,10551929453568162258970),(1416,3579082724901046706193),(1417,1892574),(1418,1121530463808970968),(1419,1071984270166999209),(1420,1121527164602957993),(1421,8966189604093008986312),(1422,1139547611231781084),(1423,9187550532427431993513),(1424,1121529913046130869),(1425,8781695141208057888968),(1426,86441553765684210439544854),(1427,1000352269497798009760614989856),(1428,1878069771875614780),(1429,309514329630174497402702397472),(1430,194068164870176),(1431,27808651527870649867649046),(1432,157784281153568),(1433,7464753750029482054391912708300814),(1434,999917878962077719),(1435,8781442908838840983698),(1436,9335137999664281501900),(1437,277331515718236839119298248748),(1438,999920078253678731),(1439,1288114715712815135),(1440,995415378108162204),(1441,4169432579004432777248),(1442,12765709898993713274909),(1443,139104395952309),(1444,9335169527061367455956),(1445,544757697290793403921059741836),(1446,999917328870269063),(1447,1441205211435073561),(1448,133606502359242),(1449,29319808829428677921341469),(1450,1139536064882999453),(1451,9335115476166841434269),(1452,1139544311555875029),(1453,123616834470152191827386402),(1454,73148203422957272563351750),(1455,8781695141206178586793),(1456,1558361475721682970),(1457,1085473625686147217),(1458,1012731670370424791560173666336),(1459,8191327264457341984921),(1460,1139544311555596466),(1461,1139544311555612853),(1462,8523395679932775022793),(1463,37783211944482009621430304),(1464,1445708812874612768),(1465,3579082729848245288992),(1466,10551929453568162258958),(1467,990912328639144075),(1468,4612122915974116933661),(1469,1071983720075436198),(1470,139104395952316),(1471,1135043461982617789),(1472,4464548965583463874585),(1473,8523395679932774531207),(1474,9335137990867450216649),(1475,29319845686869884500394006),(1476,139104395927753),(1477,1094495120403939467),(1478,1099011914909311157),(1479,1139544311555645621),(1480,626471110903657156280055333052),(1481,846779546028187787),(1482,103366643654795),(1483,73148203431966121018425546),(1484,6369280803736230665563365718851643),(1485,1071983720075288745),(1486,138554573168861),(1487,9298240007917235052746),(1488,8191327264457543041159),(1489,8892402629995650359441),(1490,71939646596776408078729384),(1491,1139544862318362829),(1492,9187519002281500024982),(1493,1026941125792456904),(1494,1121521666105204940),(1495,19647073926776208520060942),(1496,15503941847),(1497,1139541013155184840),(1498,1441220604597854240),(1499,14905509701243808317480),(1500,11806479192865622065184),(1501,1139547609687875765),(1502,9335142494467345981627),(1503,842273746773524627),(1505,1026942225639629000),(1506,1094495118525128843),(1507,8966117537701804040339),(1508,842273747780214938),(1509,1121529913046376658),(1510,139104932995241),(1511,1121529913046393045),(1512,1121529913046409394),(1513,8966117539350199099539),(1514,194068164771872),(1515,1085498367650955433),(1516,1094477525197996179),(1517,1099011913835520147),(1518,34156139369260888915304480),(1519,12987052816778589241376),(1520,1089990971155439762),(1521,29319808829438021958082586),(1522,279805884528888647386187292704),(1523,34155991763778151360233489),(1524,8965964399367460831366),(1525,626472924403076050965243756749),(1526,76472970648196653763477643),(1527,134156727935154),(1528,12765561280206010277917),(1529,8191327264457341853834),(1530,57128644878783260614418486),(1531,846779546028163211),(1532,819708462857895969),(1533,9298276039463032750258),(1534,102816284008602),(1535,309514329630138468605683433504),(1536,1094505566838538410),(1537,14020088505352482938909),(1538,102265051635847),(1539,9335079425928473149594),(1540,136355683942486),(1541,1441220604597805088),(1542,117269494144196338226946082),(1543,122407096840658888262115334),(1544,1441187618846318624),(1545,122105197422654854925770786),(1546,102816485294234),(1547,100067639099446),(1548,37782510941182860168790047),(1549,133605831155925),(1550,8781442908838572466311),(1551,8892272008013733568687),(1552,103366643802266),(1553,133606166700245),(1554,1139544860908757171),(1555,999920078253801619),(1556,8781695141208057569449),(1557,29319845736440270149992480),(1558,1094478076094881962),(1559,1071980970759241866),(1560,29319698112943136232964110),(1561,100059182276633),(1562,1080963972637270070),(1563,7121294492848293650486),(1564,8966158076695654613196),(1565,601707171482019217629267410998),(1566,1121529913046163637),(1567,139104396050608),(1568,103366643810479),(1569,106115087147062),(1570,10551947455322220896270),(1571,1441255788969852960),(1572,702614870398582801),(1573,1414234190802927642),(1574,114912589840528),(1575,69823878784448976383066262),(1576,98416425255046),(1577,8966135548799832473746),(1578,8486502191235264069775),(1579,8486502191235264069766),(1580,69521425968616430548181126),(1581,1094498968963571890),(1582,1094498968963571893),(1583,73450582456316567458594962),(1584,8781438389294415822982),(1585,8043465016613079097377),(1586,1818799),(1587,8523422700980582056135),(1588,9335151499467107565724),(1589,1049460773398061206),(1590,1071983720074961031),(1591,136349106462736),(1592,9187564047074940698790),(1593,9335174031210079281335),(1594,9187564047075276095689),(1595,131956832125040),(1596,9664061455),(1597,126456723587136),(1598,15436529742),(1599,15436529760),(1600,68915745411550324989280394),(1601,131956831862896),(1602,34155733468823776722681870),(1603,968374537145409671),(1604,15436791838),(1605,15436791990),(1606,963823652342865945),(1607,12214657102),(1608,102265051004955),(1609,14362083383),(1610,12987070831177165439005),(1611,119861130215514),(1612,1089954680358510679),(1613,15436529694),(1614,12322934001327489499150),(1615,15435751502),(1616,1135039063466459306),(1617,105557411618831),(1618,1089996466230198386),(1619,136351522816120),(1620,68915892971992665942253714),(1621,8781677098768646135976),(1622,12080971806),(1623,105565197238336),(1624,824256600088977543),(1625,1135043461848514738),(1626,1085464278964977830),(1627,136352328212647),(1628,8781690634858845749382),(1629,1094505566838505638),(1630,1094505566905884838),(1631,1134992874514653275),(1632,130853629149353),(1633,995415378779332754),(1634,9150287705671201398812),(1635,9150566928848098377817),(1636,20771215915288153484462613428554760226),(1638,73450730043779953600913542),(1639,1134986279256858705),(1640,1017933375103950986),(1641,127558852591782),(1642,1135026963334570077),(1643,1139547611231781052),(1644,1071953480082858126),(1645,1071980969685639343),(1646,1071983720276967638),(1647,36574175493945280184918033),(1648,67103352950441142543122578),(1649,8523413698176957669511),(1650,100059182391311),(1651,9335115476167445512380),(1652,999920078253432971),(1653,117112015749264),(1654,12987016787981905813536),(1655,1085466478122246174),(1656,65289410570967669760229521),(1657,1121528814205984944),(1658,132506990543024),(1659,914332989407846546),(1660,1139547610761617589),(1661,139104932995102),(1662,1085492868750647441),(1663,8191345281055680061597),(1664,4908912643605202259445476209877192),(1665,1139544860908757149),(1666,16108036313),(1667,1135026959375114270),(1668,133606166700233),(1669,9187550532427431927977),(1670,869298643206905886),(1671,16711688222),(1672,15503081502),(1673,1490974),(1674,136351724019832),(1675,1071984816164249742),(1676,136904567341208),(1677,6936818041062713122950),(1678,15503966383),(1679,139102986543292),(1680,7121262966551994310710),(1681,136355751157942),(1682,12987016787981637378080),(1683,12953264182),(1684,702640713217220636),(1685,71939498851663392659595432),(1686,1022423230567547055),(1687,119860794843274),(1688,1071982620563947724),(1689,130857253486810),(1690,15973785818),(1691,106115154427950),(1692,132507124932784),(1693,69521425955105635021537414),(1694,8965982411568625025088),(1695,8781442908837834277003),(1696,1135043461848555698),(1697,1071986468854382766),(1698,133056342933559),(1699,79172421288017),(1700,589328374113175133553677123718),(1701,846779546229465235),(1702,8892402627797902033067),(1703,9298276039463032807607),(1704,15973703895),(1705,15235186856),(1706,1026923531660058792),(1707,8412526037914667270278),(1708,1026919682362630278),(1709,1135041812513841332),(1710,819684821075894287),(1711,1099011914909573335),(1712,8966117539351138852999),(1713,123615100178952994481725446),(1714,1012654900665982928595003260938),(1715,136126905203972540193729921790144319471626),(1716,8191345281055143190685),(1717,999919527893885067),(1718,1085463728873414798),(1719,8781492448434473541767),(1720,1094478076094898346),(1721,842270998262898835),(1722,18777373889419200718953653516160606242),(1723,133605830860978),(1724,1117012018828206232),(1725,8154424767462272884882),(1726,15680241428791619756111),(1727,846779546565165203),(1728,124258371362986),(1729,1017916331868340363),(1730,648580472037040158),(1731,71939609680763665520074886),(1732,15436029982),(1733,16643940382),(1734,16711966903),(1735,2398346971951317434382),(1736,98967322034200),(1737,10551929462364255281166),(1738,9298276039459945726120),(1739,9298253493974219522226),(1740,122609975640142),(1741,12080971854),(1742,981870484633411611),(1743,86446239585456102966550542),(1744,19647073926784454924427278),(1745,8892402599207177150632),(1746,1139516821147631786),(1747,8412697181297644372061),(1748,1139544861982597307),(1749,12080971872),(1750,66498447197151379519078544),(1751,85768014356507),(1752,6862891406993494630427),(1753,79167052046361),(1754,29319366003982619166236703),(1755,126455918166118),(1756,24181431311148993462222862),(1757,8966144560948835467414),(1758,13023757126250176700438),(1759,279803768724178316658479456278),(1760,12322780866295170981919),(1761,52780920479773),(1762,6442835983),(1763,11806425149670160719904),(1764,1441187618913247257),(1765,138554573168781),(1766,136901345599627),(1767,10588994098295986184221),(1768,2398288416358994722833),(1769,594274090083935931278956806284),(1770,869298093920878737),(1771,136901278507086),(1772,16711360590),(1773,1099011913835569335),(1774,8191327264458147258515),(1775,1139543210836107409),(1776,86441553675605619815735313),(1777,16644980823),(1778,9298276025712023183453),(1779,117660629778465),(1780,122408351372412926619615298),(1781,136354878636118),(1782,123315045737123898500644930),(1783,1360178899841269774),(1784,1071980970826350731),(1785,134705476690088),(1786,1116958680366063631),(1787,1288112508703596570),(1788,963823652342865937),(1789,7895909093815544946774),(1790,10551893420373096783898),(1791,37783396411922745173442592),(1792,14020088509750865256508),(1793,1360184397399408654),(1794,1139547611231740086),(1795,8966135553199758000274),(1797,15200626076827052007456),(1799,950361788171845811),(1801,116010960470195),(1802,309514329630138465305336471574),(1803,3579082725450198679584),(1804,1085498367919128745),(1805,105565801365660),(1806,1445740694684819470),(1807,1292568831210020889),(1808,12765583798204147130397),(1809,1139547611097522352),(1810,11584825526706189361181),(1811,8458542304514273450104985848602655),(1812,1139547611231649980),(1814,139104395854000),(1815,963870386016665623),(1816,76473745663674070930456744),(1817,8458366497383650357368226083987487),(1818,1121513967241822294),(1819,136903560454230),(1820,2434136767347830231678982132613144),(1821,10552217703737335218207),(1822,16643711054),(1823,16980476085),(1824,136352327458880),(1827,12322825909438941618190),(1828,1071984270165729319),(1829,8412557571359268733078),(1830,136351522816087),(1833,1116958681439920143),(1834,102815814008966),(1836,100617394790496),(1837,1094505566838562986),(1838,702630267856855070),(1839,9187527987483609186358),(1841,9187550532425552830630),(1843,106393515469506790379749393),(1844,9187564047073396727953),(1845,100065759387672),(1846,10551893420373096783894),(1847,86441406191725022686732313),(1848,8781474434036165386382),(1849,16644874355),(1850,1071957328373555342),(1851,1121530462869323956),(1852,9335174031210213736628),(1853,8412697181297644372123),(1855,8892357563211104788625),(1856,1139547061072363632),(1857,1026923531659845782),(1858,139104060137653),(1859,15369650290),(1861,9187564045974891733137),(1862,133052987932786),(1863,1062974871351754920),(1865,139103590629532),(1867,864753254150823951),(1868,9298140877039728304144),(1869,6936682921528617173085),(1871,9298239962829606625341),(1872,8855419025868774957083),(1873,1589832795231215648),(1874,34155733486838174628306976),(1875,126456052187152),(1879,136354073067610),(1880,138555109589116),(1881,16241336416),(1883,58656080002175292818025153402232889358),(1884,15975290212992829071374),(1887,2398342459554523226126),(1889,1121498572064768054),(1890,37056591457125365709634786305992032287)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569983,get4 s2569983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6a338cdd91155 0x219a028c1a500a2 0x1cbc43288691026 0x23dc40989008d97) (w 0x144365832b11fa 0x17f4131826b04d2 0x1cbc0548db50c02 0x2adc41c46e9893e)) (q (w 0x381447846e98dd2 0x186471484cf05aa 0xb5435988f885ab 0x9a402886cb115e) (w 0x18042fe826304d6 0xc8c0d280a91b6a 0x127c37482f50e5e 0xbd417e8c1680a3))) (q (q (w 0xcd4338805105ab 0x23ea028c4b701c6 0x83c48182630206 0xca41958db51486) (w 0x21ac4288055115e 0x69408e832300a2 0x19c404b84ff08ae 0x2a425b80e3066a)) (q (w 0x40e365875a80a3 0x40c107cb31115d 0x18042fe826304d2 0x40e0d280a91b6a) (w 0x40a359c20f1071 0x69405484cb093e 0x8a472d837a8207 0x1ac42a189030146)))) (q (q (q (w 0x23fc3b98055028e 0x23ac47d896101fe 0x98c134810310d6 0x132c3598db50bfa) (w 0x69408e863500a2 0x19c404b84ff08ae 0x2a425b80e3066a 0x1441778d1480a3)) (q (w 0x1562fb883880a3 0x1f9c41e816d164d 0x1af438285f7108e 0xc9433f890f13ea) (w 0x6944dd8055115e 0x17dc359405593f2 0x6944fc80551376 0x24f412740558152))) (q (q (w 0x25c491818b0612 0x1b7446440ff834a 0x28c07f826304d6 0x17cc2f888c71196) (w 0x4c43d788cf0eca 0x69419183290656 0x25c27f88c50c0e 0x1ce416e40ff9b32)) (q (w 0x23141758d8f03d2 0x2cec1974103812e 0x37fc26f84db1bda 0x6941ae86bf1392) (w 0x28c500837a8263 0x264c5728131119e 0x3042a1835d0d8a 0x99413482670eca))))) (q (q (q (q (w 0x232c170810304c6 0x23242f985f1118e 0x1ff444580ff0996 0x21744628d991186) (w 0x44c27f81a50c6a 0x24b40f682508183 0x5140a083610d7a 0x474491818b031a)) (q (w 0x3041698457034a 0x216404b88570fd6 0x1a8c118825281ff 0x514010801f0192) (w 0x62c0c68697181e 0xce421e8c0d1826 0x25c0d284d5066e 0x326133826504c6))) (q (q (w 0x21a40648af910d9 0x1d6c2f985f110ca 0x98c135826910ce 0x218442c865501fe) (w 0x69443187eb10ae 0x2a402a80c109fe 0x29bc18840c98646 0x1bd41e040ff849a)) (q (w 0x8a42868c0107b2 0x1af4496893501fe 0x229445482e106c2 0x13fc31a85f30be2) (w 0x69408981471146 0x229457c88a881ff 0x9ac45385f30be2 0x22b476280ff04c6)))) (q (q (q (w 0xc8c0d288a3011e 0x23e19580a90182 0x226407fc16d1825 0x19fc4fa881911da) (w 0x694457890f0e0a 0x19fc4fa80fe8207 0x694457890f0e0a 0x239457c88dc81ff)) (q (w 0x4c6288876911c2 0x5b61b383690fe5 0x4c40b68a1d01fd 0x9ac1e785f30206) (w 0x1af438285f104c6 0x243c49189f50d42 0x22bc115867f0d06 0xc94195808f012e))) (q (q (w 0xc8c06481470652 0x30430384ff034a 0x12dc071805100aa 0x18d4500408f8152) (w 0x21a42a180a306f6 0x1d6c2f985f110ca 0x219c436826304d2 0x25c2658ab51466)) (q (w 0x1fac42b88590caa 0x69408e863510c6 0x30416984ff08ae 0x366a051c0a900aa) (w 0x28c10782eb05c2 0x69405480c1011e 0x12dc071805100aa 0x156177884480a3)))))) (q (q (q (q (q (w 0x22c4028808f8c06 0x304a051c05111b2 0x17d405140c18576 0x2d2051c0511162) (w 0x204c3b340c980f2 0x98c135826911aa 0x14346c340e391a2 0x30f46d540ff8c6a)) (q (w 0xbf42fe88d70a1a 0x234c42285f711b2 0x40e02888450c02 0x236446980e311ad) (w 0x38e2fb86010bfa 0x40e028810310bd 0x44c02888d11d05 0x144081885f0146))) (q (q (w 0x18d41128b168207 0xbf41678daa8263 0x17f446b850d0ace 0x211430088d313c6) (w 0x1af44b5416d80a2 0x3502107c93503db 0x17c418688d7052a 0x23642f988d3041e)) (q (w 0x51c46d832b05de 0x28c0b684ff1182 0x36aa081c10300a2 0x38c42282eb05c2) (w 0x144054810301c7 0x234c1b689e28207 0x234a0b6c8450c02 0x8ae46c820f8be6)))) (q (q (q (w 0x36ac1bd81f916f5 0xcbe46886350b16 0x2d641978adb0c61 0x13fc170822b0a1a) (w 0x3962197c8d91d66 0x28cc0cb87b106a2 0xb4c177832f0646 0x2234400811d02da)) (q (w 0x2a444f809708ae 0x14405184ff1182 0x2a402880e30206 0x28e676884c80a3) (w 0x30ba071c6350d29 0x378c60441038c6a 0x12c420b84ae82db 0x1460288664865f))) (q (q (w 0xcd631a8589126d 0x22fa1b6c4d511ed 0x3c38743c19386 0x1fa1e7c00d0012) (w 0x16bc05e80bb00be 0x22dc2fd88f280bf 0x36243f0407f9442 0x240078702882f)) (q (w 0x6bc3d5443d801a 0x132e26886d4896f 0x171a26dc6351a85 0x171a288c5c51c26) (w 0x21f232ac5c51c1e 0x14463d46658c02 0x159c2ed8cae8ce3 0xbf441d85fd1102))))) (q (q (q (q (w 0x1434459469580a2 0x144338883b0d2a 0x21d2338c05113c2 0x21f234ac87309fe) (w 0x1ace44186b18be6 0x2baa365c1990f4d 0x19bc4e546dd8b1a 0xb841758cae8cdf)) (q (w 0x27fa028c0510ce2 0x17f436b46718442 0x305c004800d001e 0x1bd62fe87c68dd3) (w 0x17e4425470f8fbe 0x351442748018bfa 0x4d40c548139002 0x1ce40078e069167))) (q (q (w 0x1f3c6f08760916f 0x25c0cc8d9e9187 0x217444e87d30f5e 0x23be1a68d5291db) (w 0xbdc69385f7194d 0xbc46a9493785e2 0x266c622493d85ee 0x68c3a7495f89ae)) (q (w 0x36143ee496b8332 0x1a9434382510316 0x270e39c8e069377 0xb4616282d10b8d) (w 0x1f8a4fccc4511d9 0x255c3f146618cc2 0x1ce46ca4a0190da 0x28ce27f87fa9443)))) (q (q (q (w 0x31243a84a439082 0x25c3e4496b92d6 0x13fc4634a6f90b2 0x2b9628e89fe956f) (w 0x2b0a57cc3fb12bd 0x1ad42d74b178332 0x27e64fc87a48d6b 0x8a46254b279b3e)) (q (w 0x2f0628e8d429677 0x21aa49bc2fb126d 0x142604c8390bee 0x34e44204051926e) (w 0x40c69989fe981f 0x1fea617cd530c6a 0x6543d84c498c06 0x19a6334885a832b))) (q (q (w 0x56618e89d702b1 0x216e3c981b510fd 0x275e0d2819f0f05 0x312e0d281b50ef1) (w 0x1e2c3c088af0ef1 0x17dc47d4ccb8f0e 0x18043c84d15909a 0xb7c6534d338efe)) (q (w 0x6f41b282871a83 0x3c6a989c29a8b 0x3400487fe9387 0x67c6c847ff801e) (w 0x67c0cc87769b0b 0x1de40d4879a9b0f 0x238c21e4d879b0e 0x39bc1fd8abc887b))))))) (q (q (q (q (q (q (w 0x363e2fa88fa957b 0xf32334c6691bf9 0xb9472643cd939a 0xb943fd82df05d2) (w 0x124c4554d9585be 0x3a4c4204db58f0e 0xb9416f8d9509fe 0x1c146d385069bc3)) (q (w 0x366c04b8b27121e 0x1d326fec4ff1d26 0x246c65384931bbe 0x257c67683f507fa) (w 0x243c3828cc709ae 0x33146da8097164e 0x9240288de11bfa 0xb9416f8d9509fe))) (q (q (w 0x2be604b8af8964f 0x196a593c2e9164d 0x361c5938d9585d2 0x23ea593c24900a2) (w 0x12243cb88bd157a 0x364455e843c9bbf 0x924028848914ba 0x79c31885871b36)) (q (w 0x79e1a7850109de 0xb9416f834f0799 0x1ffe46287fe879b 0x142c3888687115e) (w 0x13fc3f6843d07f6 0x2df26f0c1e71b36 0x243c3828507099e 0x37843f687ff12ae)))) (q (q (q (w 0x13fc1a78d9b012e 0x124c43541e783ce 0x36d466588af16fb 0x124c6534ccb998e) (w 0xb941e681e71b22 0x92402882df05d2 0x124c3a641e7964e 0x14246da83fd0ee6)) (q (w 0xb946c243cd8a0e 0x92402881e705be 0x14ec5f341e79b2a 0x1a1c333811e964f) (w 0x3cc53e8854823f 0x17c40c689571102 0x298a6f0c7110d0e 0x298e31a83f507f6))) (q (q (w 0x39bc6fec4ff10e5 0x1c446f0868710ea 0x220c2498a630a16 0xbb410e8217044a) (w 0x92402889d70f06 0x38264ab88549bc3 0x21d43888eb70d0e 0x133c27784930a0e)) (q (w 0xb3c171862f1106 0x21c46f08caf0596 0x1f2c4eb8ca30f06 0x3836124805103ce) (w 0x13fc5e48e0910e9 0x39bc0c58873025e 0x133c5a3887e9c13 0x3846285850707f6))))) (q (q (q (q (w 0x142c43a84871bf9 0x39bc62286949bfb 0x243c3828e109c27 0x275c70687a71c26) (w 0x92402887831946 0x38460f387cb10e2 0x38ae24982e31105 0x1440f387831c22)) (q (w 0x89c02f4e118492 0x21fc3ae828b14c6 0x18d41fa83fb07fa 0x17c4af8dfc80bf) (w 0x243c3828e11195e 0x38343d381bf1c26 0x21c43c18ca313ae 0x92402881e70f96))) (q (q (w 0x35544ff8da480bf 0x463b5801083cf 0x1a1c32d88af0fd9 0x135440d42278e22) (w 0x298e113876b8a0e 0x366a6fec4d51159 0x124c4814a6394c6 0x124c6c84e0d8f32)) (q (w 0x384617482df1a8a 0x135470882270799 0x1445318db51c1a 0x89e17482df0492) (w 0x1c4434388af0cb5 0x1f2453789f894c7 0x27e45318d9a93f3 0x141c38886870952)))) (q (q (q (w 0x27e2709c4a9145a 0x12a43888a630d0e 0x1a1c665865a93f3 0x12a419986230e92) (w 0x2df43c0465b998a 0xfd45d1891a8f03 0xf342848ced0afe 0x36d431a89f90cb6)) (q (w 0x383412480510f02 0x12a4516824900a2 0xb7c113865b9c26 0x28cc3ff422785d2) (w 0x27e66cc889a8f03 0x17d44e78e6f0f2d 0x28ce388868708ae 0x35143b94a639b36))) (q (q (w 0x298c28583fd0bea 0xb7c17482270f02 0xb7c6cd824900a2 0x122427f8cc694c7) (w 0x13fc33487d096fb 0x22fa334c9f911da 0x2e8e51684ff1bf6 0x141c38886870cd1)) (q (w 0x324454f46699746 0x1a1c51987cf0f0e 0x1445be86690e22 0x138c3de4a338492) (w 0x115c2fa89b91997 0x1eac27188ac9a8b 0x384e6a285069bf7 0x2df453186691466)))))) (q (q (q (q (q (w 0xba41248051044e 0x298e6c28cac844f 0x92402882df044e 0x141c26a8cce844f) (w 0x13fc3b14e438a16 0x27e64fc83fd0eca 0x3832113c2e5044d 0x27e2722c3cd09aa)) (q (w 0x142c17482df1c9a 0x3936146843c93f3 0x1e041b28d9b157a 0x1440de8d91195a) (w 0x332c48147818492 0x1e046a28ba2957b 0x1445be850713f2 0x1e0617482df0492))) (q (q (w 0x303a4fcce451c85 0x32fc676891b1c9a 0x27e43b58e111b6a 0x14431a87810952) (w 0xba416f82270492 0x17c44738e4a8ed7 0x329c0c68d4f01e6 0x22aa3c0ccad1aa6)) (q (w 0x25c3c04997932e 0xb7c3438cad1b36 0x89c3b5871105d2 0xb94531422785ca) (w 0x924028822705be 0x2df47098668844f 0x196c12480511466 0x19a62fa87fa8cb7)))) (q (q (q (w 0x22ba3b5c7ff09fe 0x124c3b584d51532 0x36443f68ca71b36 0x9240288d0d1036) (w 0x17c4746465b8cb6 0x196c6a98ca71a9e 0x196e11382df05d2 0x361c1a58d851a19)) (q (w 0x89c12480510cb6 0x196e1fd891a844f 0x1dae28385091b6a 0x6ce0d181b30ef1) (w 0x6cc3a8819f0e99 0x89e17282268367 0x23da3c0ce3d1135 0x329245fc8bf0bfe))) (q (q (w 0x363c45c491b9442 0x22ac2f988a494c7 0x17d426a86949747 0x382448787050a0e) (w 0x275c44288711946 0x89c3c184930f96 0x220c124805100be 0x1a5602f822705c6)) (q (w 0x22043838e331465 0x220c24985f10a0e 0x138c221829505c6 0x221434a87a70666) (w 0x21e443787ef0f06 0x89c3e589d710aa 0x32bc124805100be 0x2f2234ac05f044e))))) (q (q (q (q (w 0x138c43a87a702a2 0x2a64737487989aa 0x13fc4398871090e 0x1443e589d70f06) (w 0x31143d34a338492 0x38ac2834a999c12 0x328c54c890f0e0a 0x21e4519887510e2)) (q (w 0x1f2c4eb8783110a 0x924028805f044e 0x1a5402f8227195e 0x5fc22880f08d2b) (w 0x328c6f0445182f2 0x89c3e5869510e2 0x201c6ef405f80be 0x115c2fa87e112aa))) (q (q (w 0x89e08e82e91c7a 0x67c22b82e9139d 0xaac3ed4227844e 0x21e60de8b628d2b) (w 0x89e1ac805f044d 0x2a82519c73913d1 0x17c5894a998ae6 0xac53e4b6386b2)) (q (w 0xd6402f8aba981f 0x624498876a994b 0x1334261812f099e 0x332e16f8d96997f) (w 0x329c686c5f311bd 0xb7c6658d458e72 0xd6402f82e91626 0x233c6638e669b0b)))) (q (q (q (w 0x27e61e689f91d32 0x21aa500ca01119d 0x3612663c8650be6 0x51c4674d8585ca) (w 0x17cc47d4d8f90da 0x365e28584fb1272 0x129a6efc3dd09e9 0x45c0e74de186ea)) (q (w 0x17cc4794e09822a 0x17cc3b948f38be2 0x142c6cb89391c23 0x1dc249cc90f0e0a) (w 0x22726cbc8a907fa 0x1ef2461c8591186 0x205447489030886 0x23fa709c86b112e))) (q (q (w 0x24ca150c8f30542 0x226c499c09707f6 0x17c447d489b9172 0x38ce2fc88f09c57) (w 0x38f645285f91151 0x2d8c721c2e90541 0x8e42be4d859b0a 0x1ce40048a789c8b)) (q (w 0x340048d569c9b 0x29bc0a3889c9aaf 0x393e0c68189012e 0x231a6d3c34f1b4d) (w 0x32fa728c7b71536 0x15c62128c5b0ae2 0x159647785650c61 0xdec2c58da70c61)))))))) (q (q (q (q (q (q (q (w 0x1e7c2338471075e 0xfd44db85650b96 0x141c2858039099e 0x243c33a8705024a) (w 0x226c2b88e4f0d02 0x1574079819f023a 0xb7c17482e505b2 0x17c31b8ca5044e)) (q (w 0xe65b18d8506b2 0x23ec4668af90f79 0x35e423e44679156 0x2854726455d88ee) (w 0x129c1b98e4c8acb 0x29e4002803517e6 0x9241ac805f05ba 0xe408e841f1a8a))) (q (q (w 0xba46f582e505be 0x9242b2822716c6 0xb9416f803916c6 0xba41728ca68073) (w 0x390c01c849305be 0xb944ff403996c6 0x35c44e6857316d6 0x79a113c6370686)) (q (w 0xd0c4e682df05ca 0x15961728e4c83cf 0xe66c281e70071 0x79e2d2852307e1) (w 0x1a5201cc0391b29 0xc322b8c7e10be6 0x4dc42e489b9b5e 0x1e5a652c7a515f3)))) (q (q (q (w 0x149c1f84cbf8be2 0x1c7c35289ef04a2 0x17cc3c8471f8e52 0x35e608989549a8b) (w 0x8226c2ce110ed9 0x31e41274209806a 0x1e5c5b18d449b2b 0xe601c82e705d2)) (q (w 0xdf445e847f135d 0x1c141f8837f0a16 0x62c341890f0dce 0x22ac233809707f6) (w 0x66447d8b1311ea 0x9b45f344678f7a 0x2b0c48e87ae96c7 0x25d64ba824e97cf))) (q (q (w 0x34a21e7c7b5079d 0x22e23dacccf09c6 0x23326a2c793090e 0x35826d3c8c70be6) (w 0x9244834d6189fe 0x14a628d8528920f 0x3002570c59315c1 0xb4c07e4c018b2e)) (q (w 0x26062cd898081fb 0x39d22a1c5930a85 0x165c58d4deb8c6a 0x352e0698d4a9637) (w 0x161250fcd39143d 0x6846e845858a2a 0x110e0cc84429ba3 0x35ba08fc19b023d))))) (q (q (q (q (w 0x34e43084d6f8b32 0x2a6e0cc8a9a8c23 0x257a581c1af1605 0x164c0c3495f8332) (w 0x390e1fe83ee830f 0x2f8a675c37119d5 0x19a46534be3827a 0xd0c4e685648cd3)) (q (w 0x3c0e48cb88acb 0x276a72bc009001a 0x158a4edc1f10b32 0x1f5272cc1ff0b36) (w 0x6564b58767032a 0x368a4b5c5990aed 0x2a4141859514f6 0x31940544da385ca))) (q (q (w 0x39860c987b09cb7 0x26aa59ac37d1669 0x236229ec53f0a7a 0xe472d453f9c26) (w 0x2a401c820e9357 0xcc41174e1398ca 0x2abc5f843318622 0x2fc649a899f061a)) (q (w 0x23c2732c08112ad 0xe446c4e678be6 0x384c31b85990152 0x10942614e139626) (w 0x39f61998e249ceb 0x38ea5b6cb6d06f5 0x2246224e3b8d0e 0x3a2642e87a50eb6)))) (q (q (q (w 0x354c28e87390b8d 0x8a41854e918c5a 0x1f5459387509d2b 0xb946554b278fc2) (w 0x36bc6ce87d29d3b 0x3a2674487c89d53 0x346e08d80d11a35 0x1a2755c14f1715)) (q (w 0x72c6504ead83e2 0x1724226855c9d67 0x10a45e382b1022a 0x3ade2f986d29d6b) (w 0x312e4eb8c4b0f95 0x3a5e1268e9704a5 0x29e253bca7714f9 0x105a75dc2ad022a))) (q (q (w 0x141c38886870312 0x4bc0aa814d19aa 0x245266aceb715b2 0x3cc66a8ebd8be6) (w 0x312c2cc8eb514f2 0x384c1508637055e 0x264c6924cd592aa 0x2d3c36288a51d83)) (q (w 0x21f447887910656 0x384c66385f311ee 0x3af47098c4b19aa 0x36260d28d8899ab) (w 0x353a75ec11313b1 0x35e453b4ec5839e 0x335415086370b32 0x13544c58e009af3)))))) (q (q (q (q (q (w 0x231c2128c569317 0x17cc08988f71656 0x1ac41358953198e 0x384c3588d891c26) (w 0x33546bc82a10152 0x1c82595ce6718ca 0x182419588c709aa 0x23da304ccc70be6)) (q (w 0x36243048ec78be6 0x44c23b84250d62 0x2cac23f84850036 0x384c66a8d790542) (w 0x2cae1fd88708c13 0x55403382571cf5 0x8cc6b88321068e 0x37c74d4257855e))) (q (q (w 0x18ce2bf863299ab 0x25526bcc3fb1149 0xab40e54e7b9d76 0x252a74dc31f063a) (w 0x10142654ec98d8e 0x3d428585070c8a 0x3a8c28544cb8926 0x3b360548d791d97)) (q (w 0x182c2d286491295 0x3b346bc8ecf84d6 0x2a470986b10be6 0x36266c486b09d9b) (w 0x3a766ce131d9a 0x12c5aa817d06a2 0x1f2a768c0e70092 0x11dc00d46cb8d96)))) (q (q (q (w 0x229a769c47f090a 0x3b347334ed5812e 0x7c428e8bec9d9b 0x8cc2cc8d830aee) (w 0x8cc19082af0a1e 0x3b5e32f89ca9b07 0x48c283832319a9 0x1af4382807906ba)) (q (w 0x1a0448789390cea 0x44c72881890f22 0x4742ae4cd581e6 0x19cc20d8109086a) (w 0x31c32280030de2 0x1a1c48e89570032 0x141c5638711082a 0x30445b2441b828e))) (q (q (w 0x243c20286bd0daa 0x1832378c18915a2 0x1cdc2a08c110baa 0x1c2439589cb0d8e) (w 0x3dc26586390e22 0x132e0a386f101ea 0x2d42a0c0490019 0xfd404d80790372)) (q (w 0x17560c48ad11272 0x1e40dc85410165 0x237c13182750eda 0x101476b80988a83) (w 0x264c28584fb07f6 0x642a083610d8a 0x224402982490102 0x13ee17085f311ba))))) (q (q (q (q (w 0x1af404d854106c1 0x13ec4ab890f1272 0x132c3c882e10baa 0x134c26b84d10f6e) (w 0x231c0a38cd50836 0x254c029861905a6 0x224440485f50be2 0x106e2f988df11ba)) (q (w 0x13bc3c88a0d1701 0x36ec2638113099e 0x1902265c8df084a 0xc9400c80990cbe) (w 0x33b413a827304e2 0xd841ae891d12ae 0x267c36386870e0a 0x2660a384af0dfe))) (q (q (w 0x9d42a0809b0ed9 0x140c26b87b71686 0xb8476984150132 0x106c30589150226) (w 0x202446e84cb118e 0x23cc66385f3082e 0x92470986b112a6 0x37c204ccd8300a6)) (q (w 0x182220dc599046e 0xa8204ccecd0132 0x5342f988df04ae 0x98c2cc8b368997) (w 0x142c38886c706c2 0xe344b880b889f7 0x98c13a876d0372 0x182c2128b4302b6)))) (q (q (q (w 0x44c23b847b11e6 0x11fc24289150036 0x1ac42f98d7909f6 0x3b343048e130996) (w 0x1b403380610016 0x107c2e4401b8132 0x132e08a8bbe8133 0x37227dcebd0ef5)) (q (w 0x10a45e38eb50256 0x255408a88f30562 0x150600d85f30da6 0x7740ef811d0609) (w 0x315c4aa44fb89f6 0x3adc2eac0d901a2 0x1e6a00dc5410036 0x6be36581af034a))) (q (q (w 0x1f3a2a0c1a50da1 0x131a304c871034a 0x6943ed460b89de 0x15043f8464190fa) (w 0x6c7098d888a83 0x2b64150401b9cce 0x197c73d871c8cbf 0x289c37381e68cbf)) (q (w 0xfec45780970d06 0x21ac13587e11156 0x197c46688f5106a 0x6c47d8e131106) (w 0x79e4aa82a11716 0x2d4c3de80e71d69 0x36ec23f80dd119a 0x4545e382b10852))))))) (q (q (q (q (q (q (w 0x79c38e89550542 0x20d4135865f10d6 0x6c44188fb11d6 0x29fc15041e79c26) (w 0x1ac60f382330cbf 0x29f451b81f1001d 0x1c744aa82a1022a 0x79c00d88eb0d62)) (q (w 0xc9c192853c8d63 0xc9e513835f0b4a 0x142c388870b0d8e 0x267c5b08c568a7b) (w 0x33b45c3870501e6 0xec403946cb87f6 0x315c03c84150966 0x1c140798773133e))) (q (q (w 0x22ac2858ad10e62 0x1af4193868280e7 0x30446ba4327921e 0x25cc05c46f18922) (w 0x1e5c08981b908f6 0x9d43b980790de2 0x243c35e832704c6 0x23d44748897102a)) (q (w 0x1bc623f88ab07f6 0x1bcc32280f50929 0xe341c7868b0daa 0x255c079809508f6) (w 0x1cc23f86f1123e 0x220c4748897102a 0x23d42ff80531c26 0x1ef426884d307f6)))) (q (q (q (w 0x22ac0a386cb09ae 0x21ac4aa81e70fc2 0x6c46688fb0d62 0x1dcc13a832680e7) (w 0x1cc040809b12ae 0x51c36584d309a2 0x205446688ab07f6 0x23d447d88e9112e)) (q (w 0x1ac44358e131106 0x6c0f389550fc2 0x1ce4aa82a11716 0xc1224ac2b11581) (w 0x3740f882cd0256 0xac42148bc705ba 0x1c744aa82a1022a 0x6c70981e700e6))) (q (q (w 0x4ae2cc899c80e7 0x25540f3c6cb1155 0x1f843de88cd09ae 0x6c47d814d02aa) (w 0x1f82358c073025e 0x1cc4aa812f03ce 0x79e00d88cd11f6 0x21ac48f86f115a1)) (q (w 0x1bc645583fb0fc2 0x22ac1fd8327115d 0x23a444b881504d6 0xc9e3f088cd10d6) (w 0x14f424880f51acd 0x1bc417083fb0f2e 0x98c0f88d531156 0x16646c0825d04c2))))) (q (q (q (q (w 0x1ef43f08327106a 0x79c26884d709a6 0x23a444b8815119a 0x1bc029812f11ea) (w 0x2554435806d00ce 0x384c44180730d62 0xa820f3c01b11f6 0x319441a432788ce)) (q (w 0x79c0a787e1064e 0x79e039812f0036 0x1cc0f385d50e39 0x6943f040738036) (w 0x6c441807303cf 0x111469d401b9c26 0x231a039c43306e2 0x3aec27d43278be6))) (q (q (w 0x1ce0398c5688cf 0x135429ec32b1bfd 0x1ac613f8eac8bab 0x962378cabb0035) (w 0x1bce2ca827f03e2 0x2912395cbf71d35 0xb2461248359816 0x21f429e88f68593)) (q (w 0xeba29eccc70be6 0x36b2026c559009a 0xdb4463491f8382 0x172a49cc5f30a7a) (w 0x279a4b8c0d701b2 0x6d43a649738896 0x1d5427a41b7836e 0x1f640d2887a8e9b)))) (q (q (q (w 0x29161d887f2933b 0x94411485270af2 0x36ea560c097049e 0x8744ff4b37822a) (w 0x2d9612f826116a7 0xc825c5c03508f5 0x177404c4bbf8466 0xac421485ca8133)) (q (w 0x2fde08a8c588bbb 0x26ce4a5826b1365 0x2b7a529c42714a5 0x3f47174adf81e6) (w 0x30960e78eb281fb 0x16c41d7821f009d 0x87e63389ae809f 0x2c5458c85e705fd))) (q (q (w 0xe7c23a4c598b26 0x34ee471837a99ab 0x3ac26b3c0cf01e1 0x11ea6bcc0930666) (w 0x1d3a6c0c02f0056 0x51c2574d838116 0x38be04587749be3 0x2474728caa31be1)) (q (w 0x33ae6758dde9cf7 0x6cc3c68db30fa9 0x1826304889e8367 0x1e326d9c1a510e9) (w 0x2bb26efc877033a 0x36cc3e94e9b8dfa 0x2e614080b89b67 0x1e9c3c181930f95)))))) (q (q (q (q (q (w 0x1dde0ce87768327 0x3ab669981b518f5 0x942631cc6310e9 0x22c34e4e499c92) (w 0x372407c89129d67 0x34c628c8d309227 0x13d275bc15d052d 0x2c5275ec36f06e2)) (q (w 0x6c43b34ecd8bb6 0x28fa0d8c1b70f1a 0x1c4438386c71392 0x1d9419583fd0a12) (w 0x6de6cc88c110ea 0x17563ea85d50fc1 0x28fe04e82b10395 0x1d326cccdb31181))) (q (q (w 0x1d3656d850d07c6 0x142413186b50e0d 0x1f3c3a883fd17fe 0x172235ac32b0faa) (w 0x111c227864d02ba 0xf8c31184f50e92 0x3ada0aec4cf0afe 0x3ade35e86bf126a)) (q (w 0x5742d782631772 0x133c67586b5028e 0x2a4439c46b58656 0x13d4223844f0b92) (w 0xb8c1428abb066a 0x16c42ab8cac9da7 0x1b1c5da4ed78b22 0xfd42848ed98e22)))) (q (q (q (w 0x344c1718cef1dae 0x1ad426787d50baa 0x243c45745d58b22 0xa145dc80a90d7a) (w 0x89450f4cef84c6 0x287e5d18cef0b56 0x227c45088870731 0xe662ce826319de)) (q (w 0xa54186897b1769 0x13d4223844f0b92 0x181c1cc85af07ba 0x17540a3815d143e) (w 0x1d342c885b50d6a 0x14431b415d8656 0x1f647698d128733 0x1f5462584170732))) (q (q (w 0x5744b1874d0b22 0x180402a88d88733 0x674469878d0be6 0x1d340ae8399034a) (w 0xff44cd8af280ab 0x10544fa8df082bb 0x17c45789e70cfe 0x220c41d8ed30152)) (q (w 0x5743ae85f30c02 0x21c443d8ebd099e 0x51c3a6887d10ee 0x20ea1ccc0550f96) (w 0x17cc441860105de 0x21dc43e83991896 0x2aea02ac74d00aa 0x16442678ceb036e))))) (q (q (q (q (w 0x6de02a88c11b66 0x1cf21ccc28b0ffd 0x36343aa45d587ba 0xb8c1cc85d509ea) (w 0x23340db86011086 0x231c6d9832b1bfe 0x133c02a88c110ea 0x37c202ac74d0b22)) (q (w 0x1d620dbc1471346 0x368a1cccc3710f2 0x394445746b58072 0x1d7653d8daa8e7b) (w 0x21e61ee83e30ac1 0x154687874d082d 0x13d4696875492f7 0xe405482830baa))) (q (q (w 0x15411589610b22 0x180442249a38e9a 0x30de46982e9143f 0x33ae4d1874d00aa) (w 0x323e45282e9191d 0x1db430082e90eb1 0xa3453d4cef837a 0xe64300876d1b6e)) (q (w 0x33bc1ccc2f90d6a 0x1ad60a384cf02ba 0x1ad40c881a30731 0x25ec4d18ceb191e) (w 0xe663a6805509f2 0x1ad600380d315e1 0x6f42d982fb0049 0xf941f183dd051a)))) (q (q (q (w 0x25ee30088428b67 0x25ea53dc74d1b4d 0x231c4d18c8f85d2 0x15602a83990e9a) (w 0xe6617182ed1035 0x17cc300890310a6 0x15602a874d11ee 0x3b1a4bcc6b512f1)) (q (w 0x25e24d1c9030e9a 0x111c22785c905d2 0x2db650a8b6c92f3 0x17cc46986411271) (w 0x1c1c6764939860e 0x220c3f0822d034a 0x24e446c88ab11f6 0x24e602a84cf0e9a))) (q (q (w 0x1daa15ac4290569 0x227c3e78787033e 0x6f40ae876c99d7 0xb946db4cef8322) (w 0xb945104d2d85be 0x34b42f988eb05be 0x24e649c874d12c2 0x17cc4638b9d15b5)) (q (w 0x24e453d4a21919a 0x1cd606987349273 0x29ee0a38eb71769 0x21c43e786090656) (w 0x14942d24da3899e 0xfec0548e9704d6 0x1f743ea85990452 0x37c45cf857b0fb6))))))))) (q (q (q (q (q (q (q (q (w 0x394626784150b7a 0x3a5e67682ef1895 0x51c68987dd0faa 0x18d42bc8229061e) (w 0x289c4c98e5113ce 0xf5c352864d133e 0x1cfc3a2874707c6 0x113c31084f50e92)) (q (w 0x1d346d18ebd0b9a 0xc3e26780551272 0xc3c3a2c72f14e9 0x15475e874d1272) (w 0x1d1c4c98e96861f 0x1d1426785cd0c42 0x21f443b86011076 0x1d3449c830f10fe))) (q (q (w 0xc3e02a8da31d7a 0x1c1417789d719d9 0x133c20a8df1133e 0xe3470484788e8f) (w 0x2a42df8c87046e 0x18d402f85790aea 0xf8c1eb874713ce 0x21fc75e844f09ea)) (q (w 0x20ec3a2887700aa 0xcac3e5887d0c02 0x1d3475e8da3061e 0x389a187c93900aa) (w 0x275e33f87478d5e 0x29d60cf80f91b7d 0x17142e382f30569 0xe463e42b585d2)))) (q (q (q (w 0xe43e34da3913e 0x1cf43ed87d50c02 0x344a39ecda30322 0xd92713c7d50072) (w 0x1bfc19186a51c06 0x389c6f881b7012e 0x16640548da30e7a 0x16f42bd85750452)) (q (w 0x1cf63a289e7082a 0x33bc0ae86010eb1 0x6f40c8814718fe 0x1cf417c8e8e99df) (w 0xdec2ed83e307ae 0x1d3475e874512f2 0x1cbc02a8307099e 0xe1a187c939061e))) (q (q (w 0xfec3a28db30b9a 0xcac3a68ebd1182 0x227449c84cf10ea 0xe1e02a830f1192) (w 0x1d341878c8f118d 0x1c32187c939070e 0x1f8a1c3c1a515fe 0x279c1fd84151616)) (q (w 0x233c2678ebd11b6 0xc3c47e8885115a 0x2bc239ec74d00aa 0x16fc0548415190e) (w 0x2e7c4578df10e8a 0x1a1c4cf890310a6 0x1c142f9860101e6 0x14245c383b10e22))))) (q (q (q (q (w 0xfec0a381a5070e 0x18d475e88db0fc6 0x22143a688f70e7a 0x15447e88cf099e) (w 0x206a02ac30f115a 0xe1e42982f905c6 0x23dc2f986011206 0x15618780550e9a)) (q (w 0x2bba187c1970eed 0x23643f0822d034a 0x6d45ff473d9106 0x18241168aee8eef) (w 0x15e2116c8710f9e 0xc1c29e49398476 0x14f639e820f1b12 0x1546d3847f099e))) (q (q (w 0x8b444e473d8e9a 0x1644308422d913e 0x2bbe76c850692f3 0x25e446a826b1cb5) (w 0x67475b8bb904c6 0x1f543c6832b028e 0xf7426788c110ee 0x2bc624f844b09ea)) (q (w 0x2bbe267847f15dd 0x21d43e588af1cb5 0x141c388868715de 0x127c1168af11896) (w 0x15423f84cf0e7a 0x1cf670989e2845b 0x232232cc6590e25 0x2582578c89d07f6)))) (q (q (q (w 0x1d3461b8aff9c26 0x2ac43ac4b0b845a 0x2d3407980f908fa 0x2b1c3658e15082a) (w 0x33bc1fd819f0e62 0x344c6418d33028e 0x31f41f283dd1576 0x1b2e267847f093e)) (q (w 0x1b2c4bdc97b118d 0x1d3457f8b0b1356 0x15422584f909ea 0x14f4510422d845a) (w 0x1d2c49e874d10f2 0x285423f84cf094e 0x8b427a8ebd08c6 0x29ea29ec0550896))) (q (q (w 0x1e343ea832b033a 0x20ea365c8c110ee 0x2bbc43e86011b1a 0x127c26786cb1896) (w 0x2f0c2ba874d0a7a 0x18d475e8463142a 0x112c11684f507c6 0x22bc3ea46cb80aa)) (q (w 0x230c283893d9182 0x93c351864b1326 0x98c14180a918f2 0x133c2d989790366) (w 0x1d622d9c47f060e 0x3e405480810172 0x385445789570e62 0x1a1c0cf8cef028e)))))) (q (q (q (q (q (w 0xfec4bd85050e22 0x31f46418d131a66 0x1b2c2d982e918fe 0x127c3a685790452) (w 0x2f0c1f183e50a7a 0x13e475e84f51216 0x8b431a8463142a 0x154225847f099e)) (q (w 0x206a116c9a30173 0x10542cc86f91ce2 0x37c404087750152 0x28040a38af3115e) (w 0x1c4434388cf0fc6 0x6d42838705133e 0xc1c456860110a6 0x11fc267849f0f32))) (q (q (w 0x2214116874d11ee 0x15605c805511b6 0x1d3447b8601070d 0x15605c8055045a) (w 0x283419485f30f79 0x8b61838aed0173 0xe1e44e8e7b0f9d 0x14f625786fd0459)) (q (w 0x1ec22d9c38512a1 0x1a8e0d788771b86 0x3962365c28504bd 0x14417082eb1aa6) (w 0x254614285429187 0x10543888e3b08f1 0x25e60a38ac70a0e 0x144461854b140d)))) (q (q (q (w 0x2d541c189791b6a 0x228c3e78ba3137a 0x14b22a5c4cf113e 0x146428d8a1508da) (w 0x399c47d48c38c6a 0x39c086812c9347 0x11ec0798e7a9357 0xaac5b68383082a)) (q (w 0x14741f18b5906f6 0x1542678adb0a1a 0x2e618380b8941b 0x83a1d4c5870751) (w 0x13da506c8d9141a 0x2b6c28683e316b2 0x29ee02a820f1443 0x86c6d58b6b13c5))) (q (q (w 0x14341c18b7b1252 0x2d541078aef80aa 0x18d446888d914f6 0x28364608055141a) (w 0x1aca53dc36f1681 0x10546d38daf0a7a 0x133c5108a7b13ce 0xfec3ee453d80aa)) (q (w 0x34344754b0b8f9e 0x2db608b8ba09683 0x25845a08b550de2 0x283402a853d1626) (w 0xc8c14a8a828a7b 0xfd467380990a12 0x161c43c856109ee 0x8b204cca7b099e))))) (q (q (q (q (w 0x23c4116cced1326 0x8b447d4a838be6 0x105c6ce80991506 0x3a4c51086b31746) (w 0x171a04cc055099e 0x18945bd822d996e 0x13c41bd8adb0a1a 0x26427986351a62)) (q (w 0x2a0e02a8a0d0a7a 0x15e456082370151 0x245434183b10d42 0x44c704891d1572) (w 0x2ae60a3896101e6 0x2e446f883231d35 0x25e455c8479082a 0xea43e28a9504c6))) (q (q (w 0x196c4bc4ab98b0e 0x3cc2398113170e 0x177c6a9465b828e 0x2b0654a862d12f3) (w 0x17142e482a51aa5 0x37ac560cac10c4a 0xc8c0548081082a 0x2bb445789591be2)) (q (w 0x1c144c98687133e 0x2ae44d18ced0e22 0x152c4b086b3082e 0x34c4278837b099e) (w 0x14f404c84f30c6a 0x369c5418055141a 0x2884115453d9506 0x165c577454b80aa)))) (q (q (q (w 0x234446c8b55041e 0x152e02a854b141b 0x6be2a581af0a79 0x8b24cec99d16a9) (w 0x14341c185370c4a 0x105a116cadb0b2e 0x267411686b3034a 0x15429e854b035e)) (q (w 0xc1c70d8c68835f 0x1f5229ec4470bae 0x396a4cec8c11cf6 0x1f2c3ee8a839d4a) (w 0xe1e0798e7b070e 0x227443a8a831191 0xe1e079899d070e 0x6743c682ef143d))) (q (q (w 0x267643b88d30faa 0xbd41778d530629 0x31ac1c3899d1896 0x105429e8b550aaa) (w 0x1cbc2678b13101e 0x6bc2eb86171522 0x1cd44c2438780aa 0x38fc747453d88de)) (q (w 0x29ec51087450b0e 0x287e2eb8a910e5e 0x2114541c2e31b55 0x382a55cc8d30c02) (w 0x37c463e8ba1933e 0x2e4261bcc831a26 0xd7456983230afe 0x1c4438586c7144e))))))) (q (q (q (q (q (q (w 0x227443a88c919da 0x14e45488ab9186e 0x2ae620a85d70c2e 0xb8c55c8c4b1339) (w 0xe8c23c8e3105ea 0x13cc5aa85550a9e 0xe1c31a853d143e 0x175c39786171522)) (q (w 0x15418384cf035e 0xe1e07c894e835f 0x2dec23d80310409 0xe8e2cb850d0706) (w 0x14f602a8a2112c1 0x7940f1851f1d21 0xdec1d18960929f 0x13cc278834f129e))) (q (q (w 0x1540d78c650a7a 0x6ca4cec1af1c26 0x25e250fc1911baa 0xea454a862d0512) (w 0x189428843a98b0e 0xc1c4b08adb0a1a 0xb94477451180aa 0x161c2b08a9519ce)) (q (w 0x3a4c31a8a2110f2 0x32a22b0ca7b00aa 0xd4643825f054a 0x105423c838d000e) (w 0x267c6cf84af0102 0x196c38887050d0e 0x361c3b58ba3082e 0x18d426782e70456)))) (q (q (q (w 0x15845108a7b1d26 0x36bc02a81af0a22 0x17c1154561933a 0x28841ac85610152) (w 0x1544ce81af0a22 0x158602a8a211b4e 0x13cc69883a916a9 0x6bc02a83a9869e)) (q (w 0x18962b0899d0c6a 0x34b232dc1bd1ba9 0x23be46c8aef0be6 0x1542798d3116aa) (w 0x14341728e5892f3 0x34b40ae8e109573 0x2ae45d18417028e 0x133c50f865b12f2))) (q (q (w 0x25e602a834f05ce 0x25e4054805f11dd 0x18d41ac8d3116aa 0x154288856109e6) (w 0x23be4ce8625035e 0x18f436c85f30701 0xfc40a1813f01ee 0x1d940458af3031a)) (q (w 0x1c1432d868713de 0x67c1c780a90e22 0x2d5401c83fb0a0a 0x23243e98b7d0f16) (w 0x231444e88cd1182 0x1894477888b0ffa 0x14442b0834f05ce 0x6bc2678457133a))))) (q (q (q (q (w 0xbcc6a9413f80aa 0x175c54882b50ac3 0x15418381af027e 0x6be25b8870827f) (w 0x13dc53d8a2110f1 0x4fc2258307136a 0x34c454042b580aa 0xad427984b78b22)) (q (w 0x1ce215ac13f00aa 0x189665882e105d6 0x1894054826b06b5 0xfec28287110d8e) (w 0x268c5d180b90036 0x288411589610d66 0x129c15a847f099e 0x15427b837714f6))) (q (q (w 0x83a05cc13f0896 0x283405c46259a12 0x37c420b47fd80aa 0x29b43828415133e) (w 0x6c1fd81170a0a 0x34244b089a31746 0x11fc26784a706e6 0x2b6c5a048ef8896)) (q (w 0x1ff4477892b0a3a 0x2e427982b5027e 0x342446342b580aa 0x23be5aa87fd8be6) (w 0x2e415a88c5119a 0x8aa05cc13f00aa 0x1a8c02a8a210132 0xad631288d88133)))) (q (q (q (w 0x2a46f583231581 0x2564457808115da 0x1acc5d1841712c2 0x1c444c986871a12) (w 0x133c15a8c4b0a0e 0x24ac5aa863508fe 0x285402a809909e6 0xad609f80b908c6)) (q (w 0x2d5415a87fd1199 0x2e42318a150132 0x14f204cc13f00aa 0x112c53d84a705ce) (w 0x2a205cc099027e 0x18d4288805f12f2 0x253c5aa8d0915fe 0x2e4279834f096e))) (q (q (w 0xd6409f80550a96 0x288419340998132 0x26446288cd11de 0x216a04cc13f00aa) (w 0x141c28281af07f6 0x226c55784ae8173 0x267c388864d1b5e 0x23b405441af8e0a)) (q (w 0xf7418386110b2a 0x1a1c4d8826309ee 0x1ebc0d485070e22 0xc8c46084cf08fe) (w 0x1542eb844b18d2 0x4fc04c849f0f16 0x2fc454b42b590ea 0x1ec443b813d034e)))))) (q (q (q (q (q (w 0xc8c24f85d70f1a 0x10540db8cfa8a23 0x354c11482c50b92 0x16442ab85750af2) (w 0x6de19185d70f42 0x14f613581b51361 0x14440db81af0171 0xc8c24f85d708fe)) (q (w 0x144617c8daa836f 0x14446c381af0a0d 0x175c23f81b7069a 0x2d3a0dbc323093e) (w 0xad405c87110d8e 0x1e2c191847f10ea 0xf5c0db88c1093e 0x31a427b83dd07c6))) (q (q (w 0x133c02a85d70896 0x1ffa15ac13f0132 0x6dc15a834d05f2 0x31a41ee83e307ae) (w 0x175c22584cf09ee 0x6de09f809900aa 0xd3c054853d10f5 0x273469d85990646)) (q (w 0x12dc4688d310f1e 0x126c0db84f316aa 0x11fc2258099093e 0x1562678055027e) (w 0x1e6a04cc96d1595 0x64c1878779034e 0x29f45c58a76827f 0x1f246e78e888327)))) (q (q (q (w 0x69e42e886d0f4a 0x2fa20dbcddd19c1 0x80460e42b59726 0x12de14587ec861f) (w 0x80c288c11714f9 0x1b40a481ca8a7b 0x1f222a5cd711062 0x189642a885f034a)) (q (w 0x398a3fec149039d 0x14da44dc59b03ea 0x23b62cd83890402 0x259c0a481cb0635) (w 0x342a15acb93056a 0x2dc44a548ef8b36 0x21c44538787036a 0x5343fe494f913e))) (q (q (w 0x25e629e854a8ffb 0x1e341358097175d 0x21dc42288d50faa 0x26d607c8e6c933b) (w 0x283642687dd0f26 0x1f543c6819d1339 0xabc5e8499d90ee 0x2a5e4c98cec9503)) (q (w 0x2abe4f385c10e89 0x2b0602a874d198d 0x2b6e1f183d713b9 0x2582577c1a519d9) (w 0x13d4223844f1bb6 0x2bfe560874d15b6 0x25824b9c44712e5 0x15cc5fd4b718e9a))))) (q (q (q (q (w 0x2e2e18e8321068a 0x21344228aef0f8d 0xde427a4aef907e 0xb846a94b9186ee) (w 0x64c53e84a703ee 0x15e411c84671c12 0x15cc0ba8d7088cf 0xf8c1eb84671716)) (q (w 0x13e44b984f50132 0x266157874d1d7a 0x119e223844f1bb5 0x25d4388876b0fa9) (w 0x258c4838c791376 0xb44188dd3025e 0x29dc53e8c8103d2 0x15e423782290472))) (q (q (w 0x1440bb80a910f2 0x13e426780990c6a 0xf8c1ee8b911d7a 0x376c27a83d707ca) (w 0xabc3a6846712da 0x2dc41578ccb0133 0x20e20bbcac115fe 0x15443cc8650c02)) (q (w 0x27243a149bb8e9a 0x1904752474393ea 0x2bbc641860111a6 0x31f441787430e0e) (w 0x2abc20a85cd18f6 0x20ea3a1c9e70e8a 0x344c6998a751d4a 0x26764ce8c4b1906)))) (q (q (q (w 0x1d0c23f849f129e 0x1d123a1c0a9099e 0x1d0a4a7c9e70b7a 0x26ec56d81771576) (w 0x3af43a6897309ea 0x72c17c80088e87 0x2abc21485db0636 0x2e5455d89e70e8a)) (q (w 0x19e418f4aaf8682 0x62c1f8812f0a4e 0x212c352868713de 0x29d40cf87110e0a) (w 0x344c6998505012e 0x31f46418c7f07f6 0x2abc23f86798682 0x26ec17d8abb0152))) (q (q (w 0x13e4267874318ca 0x2e443a68ebd02ee 0x1d5441b8e768e87 0x2eb4557c447089e) (w 0x2b065c88adb09ea 0x113c41b8a9105fd 0xaa44924aff888e 0x25c6a98975068a)) (q (w 0xf742d48d130aae 0x15d42bc82630452 0x13d41f183d70baa 0x31f463f8c4b15fe) (w 0x15e474589fe924b 0x118c1f18837051e 0x18d45e18bad1216 0x2b0402880a9124a)))))))) (q (q (q (q (q (q (w 0x21e45c88ebd09f2 0x5dc3a687430c6a 0x113c3a2428f80aa 0x2e4475e84f5175a) (w 0x2a44ce8c7c924b 0xa3c4928adb00a2 0x5dc02a84cf10f2 0x1582147c7430e9a)) (q (w 0xf5c2ea85750512 0x2abc27a456187c6 0xa2474745618ac2 0x118c30883e3106e) (w 0x2e442b08bad1216 0xbe46a942898c6a 0x19e423f87450bb6 0xf5c56d85750152))) (q (q (w 0xbec144892507c6 0x1d0c31a828f1376 0x3af40bb84f9099e 0xbb43f642898e9a) (w 0x5dc147c05505c6 0x36342ba45618512 0x1752308c6350bab 0x19e61eb83e30b22)) (q (w 0x2f1c08b8e550af5 0x29fa2bdc193129e 0x2a042b98d7102ea 0x3af427c86370af6) (w 0x19e456d83d707c6 0x1d34144846709ea 0xf8c1eb861102ee 0x5dc2b0846709ea)))) (q (q (q (w 0x180446341758512 0x5de0ba88430e9a 0x318c75286791191 0x133c43a809905de) (w 0x2b6c414889d1182 0x21740bb846709ea 0x20a401c817500aa 0x119c46084f515b6)) (q (w 0x1540ba885d02ee 0x218c1168b548133 0xe8a0bac09900aa 0x15460441779a12) (w 0xa261798e90845b 0x20e41168e050c3d 0x2842116c09900aa 0x2621d1c08b04ea))) (q (q (w 0x15ee4b085619442 0x2d54632817712c1 0x15ec1168349139a 0x79c46c41778132) (w 0x18465fc884483cf 0x24a45c78553185d 0x2e544b083830a1a 0xd240bb89cd16aa)) (q (w 0x5de04c857b045a 0x13dc1eb83e30ae9 0x15b471f455396b2 0x354c519457b971e) (w 0x7ac0d889ec8c3f 0x241c422887711a6 0x16442ab85a88363 0x1e9c75c87ca8cf3))))) (q (q (q (q (w 0x2e44d8871110ea 0x2f44838c790362 0x6fc33c821d0446 0x2a4423f849f0d46) (w 0xd1c1ee83e51aa6 0x31a427b83230c52 0x31940548a7b12e6 0x15842eb822d099e)) (q (w 0x2e604c8177062a 0xc4c54884631309 0xd1c1eb85791486 0x115c63484f70c52) (w 0x21020d8c6350bae 0x111c22588371522 0xc5428c80b90362 0x2640bb85d7045a))) (q (q (w 0x2eb454882888173 0xd0c6d489cd07c6 0x5dc2eb822d0172 0x297c6a940b98132) (w 0x156c18a856d0363 0xd244e68b550bae 0x2e427984f1103e 0x2e604c822d02ee)) (q (w 0x21c44538ea319d5 0x20c40368d7082ef 0x2645108cc68447 0x5d4663422d80aa) (w 0x371a0bac055045a 0x1f3c45381891222 0xc8c4c4428990e2 0x1f54111826b012e)))) (q (q (q (w 0x6c27d887711aa 0x5dc0c980f3022e 0x5de0548eb5094e 0xb84175800914ed) (w 0x2b6c35181770226 0x29ec51084f706ee 0x26455d8467099e 0x1f720bbc0b902ea)) (q (w 0x241c4ba87db164e 0x11fc059896318f2 0x64c5338027005a 0x45c11480a914fa) (w 0x35c4097817102e6 0x31944bc88310a96 0x5d455d81770692 0x29da013c0990172))) (q (q (w 0x290c7048a7d03ee 0x2b6c2bc8e850472 0x288427b83e307ae 0x119c22b8e930aa6) (w 0x5c631a80990172 0x3a0c0fb857b0609 0x152c6b8811714fa 0x5c427983491a62)) (q (w 0x2640ba80270c6a 0x2ae466340278172 0x17c054822d0752 0x154709863510be) (w 0x2e4013809906b2 0xb7c08b856480ab 0x89c0b889790a96 0xabc1a18da5046a)))))) (q (q (q (q (q (w 0x2e404c802700aa 0x15617187ec804f 0x9c1478d8d18e5 0x3402013c0990172) (w 0x26601389e712e6 0x2e62fb85fd11fd 0x213c0b8c5f110a1 0x4540e541738172)) (q (w 0x1f820bac2dd190e 0xa5451c41778a7e 0x392a0c9c1ff05ba 0x1a1c0c4422794be) (w 0xa3e10e8e8c845b 0x1f1a189c25d0151 0x22da07ec10701fa 0x2a42083c95b0bb6))) (q (q (w 0xccc43243478bb2 0xbcc65543a98f6e 0x32d41d6825c88cf 0x62448e8db0875b) (w 0x13de045818c89e3 0x25c1358aa71295 0x239c17a86e889f7 0x14fe05c82d305fa)) (q (w 0x356a2a9cb3507e1 0x5ea2b0cb15059e 0x3324480456580f2 0x24bc58a85e30922) (w 0xfd45d6837b0a12 0x33cc2d88dc907be 0x99c35e87050a86 0x243c2c9854904c6)))) (q (q (q (w 0x39b447c8a110ee2 0x239c27d80971ba2 0x2e4408889511ca 0x22a416988130d56) (w 0x14fc3ca819d01f2 0x15b4660457b91ae 0x31642f382ff0c53 0xf7c5d6837b162a)) (q (w 0x25441428cf30b62 0x1aac05c88e70a92 0x2a42cd853f06b2 0xb4c409870f0af6) (w 0x58c0c087ba8cf3 0x3724091832301be 0x4bc38886c70cee 0x242c568850b07c2))) (q (q (w 0x2e4473847f175a 0x1e540ce80f90d56 0x38409040df8a7e 0x195c5ad86450082) (w 0x25424684910daa 0x264c34e892f0122 0x1b04362890f0cea 0xfec0ce80f90d7a)) (q (w 0x124436a416384e6 0x30c51e4743891a 0x48c0488095057e 0x1c4434386770d3a) (w 0x1d3607c8ad10a16 0xc944348235056d 0x1d0c5ad82b78576 0x58c6e483230e9a))))) (w 0x2254472827104e6 0x14fc3ca819d1022 0xfec169857b0152 0xc961e188a911ae)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,125356406538375),(6,125356406538379),(7,125356406538387),(8,98967321968656),(13,74962256289212361784475745),(14,827042477460455760500823244872),(18,70427603630808318149271692),(19,133605495619799),(28,106115153797167),(38,4888595568657767060404891605606545),(39,40047821160975727666214591715507044486),(40,14966702233),(42,1121498574078935098),(47,1004403328727646255),(52,1071953480082833547),(56,1094495120404078731),(57,599232500440088165882096926854),(63,16242229462),(71,136899466100823),(73,136351656935452),(76,69521425977625283500105928),(80,11678122127),(81,871582329921136333856434470944),(84,1425454),(92,16644980791),(96,122108185952827929656680482),(100,62870046285209169762017416),(101,127242468005662085500534803),(102,8117414157133615882380),(111,4908880453231334467040869869871135),(113,8523413698179507732623),(116,64383048328715367900954771),(117,8117409665079062012051),(126,117659959230487),(127,73450766941771153106346118),(129,1017936125963354250),(131,616567590220394196610598994088),(143,1072082975572320985181528924174),(149,96768768483467),(152,127008761438377),(159,105563586494497),(172,8043627195683594010770),(173,119859250954395),(174,29319845682366284873023505),(177,240211040069091508527036389284981340054211652401438736),(182,16644980950),(184,136351656599606),(185,16644980918),(186,64986515114354248252702858),(187,76171477058537498595442720),(195,5050916748228279694518374927654944),(201,4685689757393953241241532473016346),(202,10470162465),(211,5111707018198156017429247556968480),(213,11806208973588706598929),(215,874059421176295198406792937531),(216,124807120502952),(217,10201727009),(219,67103352950441142543343768),(227,36272091640008663909163026),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(237,14905419600110310195234),(238,92918531571846),(239,99515601338502),(243,136347495440417),(246,1855551770315939888),(247,10847144912192706764806),(249,8781442908838773792903),(258,71939609680754869359984774),(259,126456052433063),(260,1035937327380496551),(261,1035927981128999046),(263,15436030048),(264,1621361843598065703),(271,601708682971479263127449272524),(273,1094478076094898315),(275,8412557571358597644438),(277,16644882528),(278,1950076232918056982),(279,1342097980676988938),(280,1342104577746755594),(285,102266259726474),(288,14362787926),(291,63140865388219903148654454255768895554),(293,1059696320886729280101571313679),(298,100067437764751),(299,626471110534501579180253347979),(301,792729753094504590),(317,71939498851661743459262606),(324,594269250174286351468968755222),(327,133052988006514),(331,1032515441575152628765896966170),(336,16644980966),(341,16309346334),(346,8965964399368870273158),(347,599219805243048976063979298869),(348,73146875099735434166681735),(352,517249969341432039186687935647780430217282),(355,981896331680506002),(356,139102986346675),(360,133605830926517),(362,136901412724790),(385,74960522106096258303393944),(391,8781690607368437637255),(393,1071953479747092526),(394,1139547611231699126),(395,1139534965237194939),(402,4908850713958366364449748927373328),(403,126458467917914),(407,57491443542417847953778846112267059206),(408,6369414446248334289892341505540106),(410,1085490119501545617),(412,123617277192009961460531234),(419,1121529912375287977),(438,9298194897145512566875),(447,12322888959833724805134),(448,12027736550504451858438),(451,136187610749469958703415500814),(460,138555176706172),(461,1139544312226996437),(465,34155069282428490340286481),(467,1094495120404390089),(468,8486340029207381065789),(469,1094502817254269129),(470,596759038619039029267589882026),(475,1486230763086635035),(476,1486237360156401674),(480,138552827887740),(486,106394622395774242019573792),(487,98967322066972),(492,130857051988138),(511,2292167328366708793777896890294289),(516,106390084321065885076029457),(523,16644882462),(525,124259512213643),(542,131953476305008),(543,1292568831142920221),(545,2535548817783202240660741470543901),(552,465519862336850895076083253388),(554,73752592536779443454320793),(558,29319661219454985995280398),(559,29319845736439718850330655),(563,75264413948116581597175976),(565,9187564043226113040535),(580,136353804386393),(586,1094498968963309715),(592,1121521666105114777),(593,623997044361412295409798979800),(603,8892168412026620747834),(613,968376736504135827),(620,9150566931049000927325),(621,1062973771840176302),(622,119859250946183),(626,2515266406971510306941989988876316),(628,1026942225773822109),(632,86445058993852977741291542),(635,10551893412126692392977),(636,138553297944732),(637,34155069282441135797829663),(647,16242229475),(648,8966085996559346221191),(651,297140974714950986839901093940),(660,1094502817254269082),(670,8966158069546815512711),(671,133051175551031),(672,7084207325725359611937),(673,1085494517279621265),(674,7627077364375599745628966268502056),(675,13282196222757367775272),(677,8965964399369407144070),(681,827011049595584393299989028878),(685,1121530462063894697),(686,74961592138866218084008086),(687,1080992019110232232),(688,76171514204273961841918163),(689,74962256325246109491724454),(690,66496823744058005491163275),(691,1121530463943147702),(695,8892402614602017669289),(696,16644988958),(701,8928737577770762493983),(705,999917329071677587),(706,37480722217142522764345388),(711,138554573168844),(729,68916963040788673559994503),(737,1121529912039489715),(743,12550758446),(745,13724918087124272185396),(746,1121527164938305719),(750,1094498968694874259),(756,9150688575525389566132),(757,131951059804241),(758,76171366630310925731004551),(759,1135043461982617780),(770,15053083658781287170102),(772,12885540897),(773,9335052420824926757018),(776,100059920646177),(783,9335174031210213441704),(786,105565598990369),(787,10551785325185745502233),(788,1071987018677215401),(793,1139544860908814445),(796,14351864145614343323654),(797,76473745663674071132086487),(798,14499438098204019736582),(799,1582191371073917348503010435743750),(800,1035933474257379361),(801,14942159955973048975366),(802,15089733908562725388294),(803,15089887040847405711394),(804,3023169),(805,3514655),(806,3547451),(807,91583030719768197303885838),(810,9003105606937009897652),(811,3350793),(812,2957581),(813,869298093920854161),(814,3350797),(815,9150620991290852327578),(816,138548935098401),(817,3481873),(818,126456722620471),(819,3547409),(820,136353804615848),(821,309517654212968340240143351840),(822,3350805),(823,10293733599277256081474),(824,1049464069583937707),(826,3449113),(827,3547417),(828,8929309578907863228471),(829,3514653),(830,3023135),(834,16644751456),(835,3547423),(836,2515266397298923014271456770277404),(837,14499591248083033849922),(838,19940732384038548716911702532657004598),(839,3187015),(840,133606032556210),(841,3186983),(842,16308289566),(843,3186987),(845,3350827),(846,10551974489564368805902),(848,3481903),(849,12886179873),(850,3547439),(852,3350833),(853,16242098231),(854,134156727763125),(855,3416379),(856,8892402600856377434251),(857,136354878455872),(858,69521204589670402100715667),(859,111063225196653),(860,3350845),(861,80273610948675),(867,3547457),(868,14647165200672710262850),(869,8892402596457726746766),(870,14942313105852063088706),(871,80273610948709),(872,80273610948638),(873,1035908187906162790),(874,15052993570294320398402),(875,1089951383434608754),(878,9335174030110903369933),(881,1508768004824694864),(883,3481935),(884,1089996466364514472),(887,282280555275775397087943393298),(888,9150621010532305518689),(889,1085468127255675049),(890,12214755358),(891,29319698112943135964528654),(892,1121529911972389045),(894,3514715),(896,132506319544525),(897,1080944184179867760),(902,12765561280205473407007),(903,16241836062),(908,8892402627248079315142),(909,8781492448984833335435),(910,1116972981198831736),(911,111527207249060129654824974),(912,4612208486566060326944),(913,1589814654229102662),(914,130857722667147),(915,1094507216106086601),(917,6936818045462168944774),(919,16711983320),(920,3579064710499651502097),(921,1085497817962438868),(922,12483715223),(923,3449209),(924,125356406628520),(925,1441187618846146589),(926,136354341593184),(928,1085494517078286505),(929,123314123386405014953541657),(930,9187577558973267247304),(931,1032515439619671655611281924127),(933,9298276039463033012434),(934,74837745166360240231197640265446318445907575461634073),(938,133605831188693),(939,62871706699349633019265160),(942,869291496381349984),(949,106394622792095407274688544),(955,309514329630138468605683433497),(957,684627416971264024),(958,8892402627796627103889),(960,16644751438),(975,133605831123122),(976,139104396050640),(986,9297861653862831333457),(993,24181431311140196295327758),(994,1085498367919333575),(1010,24181431293125797785845774),(1012,819735405792378934),(1014,102266662355002),(1016,864771402066083904),(1017,23879015370781403396653070),(1019,80273610948686),(1020,37783396411922745173213213),(1021,117659825143894),(1022,1022419930287661190),(1023,119858848399450),(1024,15436529779),(1025,80273610948704),(1026,6863008500583537827867),(1027,16175128798),(1029,8296213655892576140887563882840074),(1031,8597218688323234226386),(1033,16242229430),(1035,5050916748228279694518374927663136),(1037,138550546071676),(1042,596759038582136555363808968904),(1043,1139544311891157173),(1045,76473745663678469782593736),(1046,999917328870719511),(1047,138553901629564),(1048,1094478076094898330),(1050,3568289389565677743199059641352937964952633376),(1051,1121529911972421813),(1069,8855301930079440609313),(1084,126456320933946),(1095,66498483964537087903039633),(1101,1121523314097250473),(1111,86441553765684210439553055),(1113,10551803340134145040398),(1115,73450656274819710834868392),(1119,138553901891708),(1121,1094501718413795543),(1142,1040455773166362759),(1143,1121523315976298665),(1145,16242229369),(1154,614090803816416128956676489358),(1155,1080969473349263407),(1156,12322934001327489499206),(1157,125359158403281),(1158,11142049619144025038865),(1159,3383583),(1160,2629919),(1161,19647258425742143007178777),(1162,1117019161626460249),(1163,1445681871819456526),(1164,1292568831210160160),(1165,9298276031213608435826),(1166,10551947470165694996502),(1167,544755279586764154399802687632),(1168,238048629882912),(1169,157784281055264),(1171,837722313356206107),(1172,133606233923782),(1173,1026940026482163865),(1174,3383599),(1175,12986944725439260139551),(1176,2892063),(1177,279803768576604364068803043350),(1178,3383611),(1179,1581209),(1180,8781713139660964085898),(1181,100617260703894),(1182,86446239315251122252668960),(1183,74962367014717751138255046),(1184,1026940026280878283),(1185,2398346963154150572046),(1186,102816082608270),(1187,1585388571379499040),(1188,103366643761179),(1189,1441214007527989280),(1190,8855419025868775497821),(1193,15436791929),(1194,16644882646),(1195,10551947470165694996494),(1196,86441775180659589822799886),(1197,9003105606939157643476),(1198,16644751542),(1199,3579078221848289452046),(1200,16644882614),(1201,12886081569),(1202,226503757791264),(1203,1094477525801844870),(1204,124809200476250),(1205,129757540114602),(1206,138555110105300),(1207,109962371203209),(1208,133605830647955),(1210,14508844018487257410519054),(1211,1121529913381937353),(1213,126458468417626),(1214,8966189603542111928454),(1215,8523395679382683443335),(1216,1044962122311065775),(1217,9187564043226314105007),(1218,1139547611231568050),(1219,1139543212849643722),(1220,19647258394216945615552526),(1221,37783211944481459865616416),(1222,1715924790516776992),(1223,1121530463808848073),(1224,963850593868234838),(1225,3514721),(1226,2892097),(1227,16644980814),(1228,2744623),(1229,1292586425543950368),(1231,3383643),(1232,2892123),(1233,136355549855856),(1234,2580767),(1235,3121499),(1236,1134987379708313724),(1237,65289927079803932852248712),(1238,8781690611216795689130),(1239,1094495120471548102),(1240,29319845722916825407553568),(1241,4169256920475211399182),(1242,86441110935733452277014553),(1243,16980418780),(1244,138555109851260),(1246,16644489294),(1247,117660630564928),(1248,14362787870),(1249,8966144560399012757672),(1250,1040432131183337622),(1251,1139536064883155144),(1252,3416445),(1253,14315123807345938333762),(1254,16980418748),(1255,16644751390),(1256,16644489246),(1257,16309330098),(1258,846779546229497995),(1259,710651029405472784137509625887),(1260,824241204979908742),(1261,842273747444818089),(1262,129755929600175),(1263,136355683762240),(1264,136352328237120),(1265,16644489312),(1266,133055269830720),(1267,8486502191785355919560),(1268,1139547611231699122),(1269,133606502359210),(1271,3383631),(1272,2892111),(1273,1589814654229069838),(1274,3416411),(1275,133606166642866),(1276,871585959134110364018242494496),(1277,1139547611231748312),(1278,2744607),(1279,125356406562984),(1280,86447494243346117275418638),(1281,1040428282691272873),(1282,136904432746649),(1283,1044962120432017583),(1284,1040432130981970062),(1285,1134992872366907451),(1286,708174244735713846544371671072),(1287,8929061886975671803965),(1288,2398292919958622093326),(1289,684613670324084766),(1290,16309330130),(1291,12987070831177367158816),(1292,72846562326922064265871494),(1293,8191327264458348347539),(1294,166029410197518),(1295,869298093920813089),(1297,1035930179346415643),(1298,117570471193471488694116358),(1299,3481969),(1300,1071986465096032395),(1301,175933739245600),(1302,138553096110173),(1303,138554573168849),(1304,9335137994166521725096),(1305,76473745663674071601545384),(1306,7969930299079226892424),(1307,12550840474),(1309,9298280542513307254996),(1310,2028404384168011861222355525255174),(1311,601694174053664785226502627466),(1312,1855545173246074912),(1314,61355900246275644908060686),(1315,130857051578507),(1316,130857051480203),(1317,139104396001450),(1318,139104597450972),(1319,76472970805842434749710536),(1320,56220363783318729667117082),(1321,8191345281056015605907),(1322,139104060407989),(1323,1139544860908855477),(1324,11585073225236054728730),(1325,139102985756733),(1326,14362820694),(1328,1139544860908855483),(1329,136355549724784),(1330,1080959577744744497),(1332,1094495120404332698),(1333,999917328870465671),(1334,68916963067816319242567830),(1335,102258474082319),(1336,1044962121572728967),(1337,76171514204269013838266580),(1338,279803768724178321057532600345),(1339,73450729886136376067539078),(1340,8486326530506415587462),(1342,1094477526070509718),(1343,1094477526070542490),(1345,136901479956576),(1346,279807093454708262015361998880),(1347,29319698112943136233275424),(1348,8966117539351138853014),(1349,133056746307754),(1350,139104932995265),(1351,8966135555399117086874),(1352,136905573990569),(1353,999917328870744214),(1354,1071986468854644940),(1355,15827815375333176762400),(1356,8966194095595055407275),(1357,3579078226246335963158),(1358,999919527894032538),(1359,10551929440923711389721),(1360,1094498968359362743),(1361,2842911),(1362,1071953480082833423),(1364,134156727935186),(1365,1292566082363932698),(1366,1441220604597633053),(1368,62871485144761566481203340),(1369,9187564047074940551344),(1370,37783396411922195417628704),(1371,1035950524270952538),(1373,1974494),(1374,9298275991627162722397),(1375,29319698112917294823981070),(1377,10551803340134145040406),(1378,68916704768357243251392650),(1379,29319845736440270149648410),(1380,1139541562776838349),(1381,1099011914909311159),(1382,104575478007447634317598735),(1383,9335174029561080512725),(1384,29319698112917294823981078),(1385,13577312604388730871887),(1386,8191340772507713495179),(1387,76473745632148873740386504),(1388,1094477526070411403),(1389,121509793718447),(1390,8296213655892576140887563882962958),(1391,8523395679382683050007),(1392,1085494518957400233),(1393,869297544366366874),(1394,130304208887976),(1395,851278747542053002),(1396,34156139337730741036646417),(1397,1121528814205984976),(1398,235299850911776),(1399,12987588791863825932342),(1400,1080983763846643793),(1401,10551893412126692425745),(1402,111225344855148633803726895),(1403,37782916796576828725092377),(1404,8043618117555973234715),(1405,1071986468384489611),(1406,71939609680746622754275463),(1408,1589788262728417302),(1409,563003285641371677),(1410,999917878962176135),(1411,68916963058801972490772634),(1412,76171477315283916290687186),(1413,131947905556510),(1414,29319845686895725909377038),(1415,10551929453568162258970),(1416,3579082724901046706193),(1417,1892574),(1418,1121530463808970968),(1419,10551974491763392094230),(1420,1121527164602957993),(1421,1094502268303753416),(1422,1139547611231781084),(1423,9187550532427431993513),(1424,1121529913046130869),(1425,8781695141208057888968),(1426,86441553765684210439544854),(1428,1878069771875614780),(1429,864753257372328000),(1430,194068164870176),(1431,27808651527870649867649046),(1432,157784281153568),(1433,7464753750029482054391912708300814),(1435,73450656243292862095245459),(1436,9335137999664281501900),(1437,1414234198319259674),(1438,999920078253678731),(1439,1288114715712815135),(1440,16644882661),(1441,4169432579004432777248),(1442,12765709898993713274909),(1443,139104395952309),(1444,9335169527061367455956),(1445,544757697290793403921059741836),(1446,999917328870269063),(1447,1441205211435073561),(1448,133606502359242),(1449,125356406612139),(1450,1139536064882999453),(1451,9335115476166841434269),(1452,1139544311555875029),(1453,123616834470152191827386402),(1454,73148203422957272563351750),(1455,8781695141206178586793),(1456,1558361475721682970),(1457,34155991763778151293124625),(1458,8781677098768578953358),(1459,8191327264457341984921),(1460,1139544311555596466),(1461,1139544311555612853),(1462,8191327264457543311495),(1463,37783211944482009621430304),(1465,3579082729848245288992),(1466,10551929453568162258958),(1467,990912328639144075),(1468,4612122915974116933661),(1469,1071983720075436198),(1470,9150589446846235230297),(1471,1135043461982617789),(1472,4464548965583463874585),(1473,8523395679932774531207),(1474,9335137990867450216649),(1475,29319845686869884500394006),(1476,139104395927753),(1478,1099011914909311157),(1479,1139544311555645621),(1481,846779546028187787),(1483,73148203431966121018425546),(1484,6369280803736230665563365718851643),(1485,1071983720075288745),(1486,138554573168861),(1487,9298240007917235052746),(1488,12802549347244810297376),(1489,16644882510),(1490,71939646596776408078729384),(1491,1139544862318362829),(1492,9187519002281500024982),(1493,1026941125792456904),(1494,1121521666105204940),(1495,19647073926776208520060942),(1496,15503941847),(1497,1139541013155184840),(1498,1441220604597854240),(1499,14905509701243808317480),(1500,11806479192865622065184),(1501,1139547609687875765),(1502,9335142494467345981627),(1503,842270998598467723),(1504,1071982620563685550),(1505,1026942225639629000),(1506,1094495118525128843),(1507,8966117537701804040339),(1508,842273747780214938),(1509,1121529913046376658),(1510,139104932995241),(1511,1121529913046393045),(1513,8966117539350199099539),(1514,194068164771872),(1515,1085498367650955433),(1516,1094477525197996179),(1517,1099011913835520147),(1518,34156139369260888915304480),(1519,12987052816778589241376),(1520,1089990971155439762),(1521,29319808829438023770046493),(1522,279805884528888647386187292704),(1523,86446239585456102966550550),(1525,626472924403076050965243756749),(1526,76472970648196653763477643),(1527,134156727935154),(1529,8191327264457341853834),(1530,57128644878783260614418486),(1531,69521425968616432762773638),(1533,9298276039463032750258),(1534,102816284008602),(1535,309514329630138468605683433504),(1536,133606166577322),(1537,14020088505352482938909),(1538,102265051635847),(1539,9335079425928473149594),(1540,136351925583930),(1541,1441220604597805088),(1542,117269494144196338226946082),(1543,8965959893569615552647),(1544,1441187618846318624),(1545,122105197422654854925770786),(1546,102816485294234),(1547,100067639099446),(1548,37782510941182860168790047),(1549,133605831155925),(1551,8892272008013733568687),(1552,103366643802266),(1553,133606166700245),(1554,9298240007911865663622),(1555,999920078253801619),(1556,8781695141208057569449),(1557,29319845736440270149992480),(1558,1094478076094881962),(1559,1004422575752020106),(1560,29319698112943136232964110),(1561,100059182276633),(1562,1080963972637270070),(1564,8966158076695654613196),(1565,601707171482019217629267410998),(1566,1121529913046163637),(1567,139104396050608),(1568,103366643810479),(1569,106115087147062),(1570,10551947455322220896270),(1571,1441255788969852960),(1572,117659825143863),(1573,105563317608481),(1574,114912589840528),(1575,69823878784448976383066262),(1576,98416425255046),(1577,8966135548799832473746),(1578,8486502191235264069775),(1579,8486502191235264069766),(1581,1094498968963571890),(1582,1094498968963571893),(1583,73450582456316567458594962),(1584,8781438389294415822982),(1586,1818799),(1587,8523422700980582056135),(1589,1049460773398061206),(1590,1071983720074961031),(1591,136349106462736),(1592,9187564047074940698790),(1594,9187564047075276095689),(1595,131956832125040),(1596,9664061455),(1597,126456723587136),(1598,15436529742),(1599,15436529760),(1601,131956831862896),(1602,34155733468823776722681870),(1603,968374537145409671),(1604,15436791838),(1605,15436791990),(1606,963823652342865945),(1608,102265051004955),(1609,14362083383),(1610,12987070831177165439005),(1611,119861130215514),(1612,1089954680358510679),(1613,15436529694),(1614,12322934001327489499150),(1615,15435751502),(1616,1135039063466459306),(1617,105557411618831),(1618,8043618171433854951451),(1619,136351522816120),(1620,68915892971992665942253714),(1621,8781677098768646135976),(1622,12080971806),(1623,105565197238336),(1624,824256600088977543),(1625,1135043461848514738),(1628,8781690634858845749382),(1629,1094505566838505638),(1630,1094505566905884838),(1631,136349643333656),(1632,130853629149353),(1633,995415378779332754),(1634,9150287705671201398812),(1635,136354878406714),(1638,73450730043779953600913542),(1639,1134986279256858705),(1640,1017933375103950986),(1641,127558852591782),(1642,8191327264458147504329),(1643,1139547611231781052),(1644,1071953480082858126),(1645,1071980969685639343),(1646,1071983720276967638),(1647,36574175493945280184918033),(1649,8523413698176957669511),(1650,100059182391311),(1652,999920078253432971),(1654,12987016787981905813536),(1656,65289410570967669760229521),(1657,1121528814205984944),(1658,132506990543024),(1659,914332989407846546),(1660,1139547610761617589),(1661,139104932995102),(1662,1085492868750647441),(1663,8191345281055680061597),(1664,4908912643605202259445476209877192),(1665,1139544860908757149),(1666,16108036313),(1667,1135026959375114270),(1668,133606166700233),(1671,16711688222),(1672,15503081502),(1673,1490974),(1674,136355549462640),(1675,1071984816164249742),(1676,136904567341208),(1677,64684468167423723425685638),(1678,15503966383),(1679,139102986543292),(1680,7121262966551994310710),(1681,136355751157942),(1682,12987016787981637378080),(1683,12953264182),(1684,702640713217220636),(1685,71939498851663392659595432),(1687,119860794843274),(1689,126456052252696),(1690,15973785818),(1691,106115154427950),(1692,132507124932784),(1694,8965982411568625025088),(1695,8781442908837834277003),(1696,1116998822742261880),(1697,1071986468854382766),(1698,8855401009271242760281),(1699,79172421288017),(1700,589328374113175133553677123718),(1701,103366643605651),(1702,8892402627797902033067),(1703,9298276039463032807607),(1704,15973703895),(1705,15235186856),(1706,1026923531660058792),(1707,125356406538407),(1708,1026919682362630278),(1710,819684821075894287),(1711,1099011914909573335),(1712,1094495120471548039),(1713,123615100178952994481725446),(1714,1012654900665982928595003260938),(1715,954879131560116373),(1716,8191345281055143190685),(1717,999919527893885067),(1718,1085463728873414798),(1719,842269348726972551),(1720,1094478076094898346),(1721,842270998262898835),(1722,18777373889419200718953653516160606242),(1723,133605830860978),(1724,9298276005923229507643),(1725,8154424767462272884882),(1726,15680241428791619756111),(1727,846779546565165203),(1728,999917878961627271),(1729,5756032712776511356943),(1730,136354878062608),(1731,85772108308513),(1733,16643940382),(1734,16711966903),(1735,9298140900131283918875),(1736,98967322034200),(1737,10551929462364255281166),(1738,1360166255524700202),(1739,1089950282312065105),(1740,119859653066785),(1741,12080971854),(1742,981870484633411611),(1743,86446239585456102966550542),(1744,19647073926784454924427278),(1747,136354878668890),(1749,12080971872),(1750,66498447197151379519078544),(1755,126455918166118),(1756,24181431311148993462222862),(1757,8966144560948835467414),(1758,13023757126250176700438),(1759,279803768724178316658479456278),(1760,12322780866295170981919),(1762,6442835983),(1763,11806425149670160719904),(1764,1441187618913247257),(1765,138554573168781),(1766,136901345599627),(1767,10588994098295986184221),(1768,292759816382890001),(1769,594274090083935931278956806284),(1771,136901278507086),(1772,16711360590),(1775,864774697781567519),(1776,1117012018358452376),(1777,16644980823),(1778,9298276025712023183453),(1779,117660629778465),(1780,122408351372412926619615298),(1781,1004403333962997902),(1782,123315045737123898500644930),(1783,1360178899841269774),(1784,12765561280206010277919),(1785,134705476690088),(1786,1116958680366063631),(1787,1288112508703596570),(1788,963823652342865937),(1789,1134992874514653262),(1790,1134960438653182030),(1791,37783396411922745173442592),(1792,14020088509750865256508),(1794,1139547611231740086),(1795,8966135553199758000274),(1796,1022435325195247754),(1798,9298275989428407902297),(1799,950361788171845811),(1801,136354341593271),(1802,309514329630138465305336471574),(1803,3579082725450198679584),(1804,1085498367919128745),(1806,1445740694684819470),(1807,1292568831210020889),(1808,12765583798204147130397),(1809,1139547611097522352),(1810,11584825526706189361181),(1812,1139547611231649980),(1813,136355548913776),(1814,139104395854000),(1815,9297807599670978142223),(1817,131956831314032),(1818,1121513967241822294),(1819,136903560454230),(1820,2434136767347830231678982132613144),(1822,16242229326),(1823,16980476085),(1824,136352327458880),(1825,12322861933837510909966),(1826,1071980969685639307),(1827,12322825909438941618190),(1828,747787723374966377226004979726),(1829,8412557571359268733078),(1830,69521647167396488634761366),(1831,86446239720557494717898774),(1833,1116958681439920143),(1835,71939609689777463925047464),(1838,702630267856855070),(1839,9187527987483609186358),(1840,702614320642777113),(1842,10552181674940316254239),(1844,9187564047073396727953),(1845,100065759387672),(1846,10551893420373096783894),(1847,86441406191725022686732313),(1848,8781474434036165386382),(1849,16644874355),(1850,8966117539901095993546),(1852,9335174031210213736628),(1854,11585118260681968443421),(1855,8892357563211104788625),(1856,1139547061072363632),(1859,15369650290),(1862,133052987932786),(1863,1062974871351754920),(1865,139103590629532),(1866,1414224295265525810),(1868,9298140877039728304144),(1870,71939498851663392928039087),(1871,9298239962829606625341),(1872,8855419025868774957083),(1874,34155733486838174628306976),(1875,126456052187152),(1876,119857236893723),(1877,1094495120403964043),(1878,8486367065100608348193),(1879,136354073067610),(1880,138555109589116),(1881,86441775126610894857117713),(1885,69521167570066619963170950),(1887,2398342459554523226126),(1888,15827815375332908326944),(1889,1121498572064768054),(1890,623996742166607659126263726214),(1892,1950120765420855328),(1893,34155733468824325874638880),(1894,9187573055923462799541),(1895,36574175408367542557073440),(1896,5132014178744612506526785484234889),(1898,1080925486374445071)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191430c814109c9 0x12443a18a731ac6 0x33b4497847f091a 0x14e448789930312) (w 0x24404a86bd0d8a 0xc9450883611686 0x239447383750786 0x3e405c8811112a)) (q (w 0xfec29f8795033a 0x2eda192c8a911ae 0x124417f86cd041a 0x24bc16783d1091a) (w 0x264c30b85a319da 0x1b0c3628539144e 0x6741ac83611686 0xc8c15b47bb87f6))) (q (q (w 0x58c3a18dc916b6 0x1eec2bd80a91022 0x1aac4738325175a 0x22a429f879511ae) (w 0xb4c30080b90bee 0x21a20b1c8e5112a 0x178c4808c41176a 0x226c548838306f6)) (q (w 0x239c5d682d31026 0x2b4a15bc6ab0172 0x27bc513801d0792 0xf261fd87050e16) (w 0xf1c1e886e30039 0x1c5c2a383c919da 0x1ba200ec3fb0db6 0x2a46e48323056e)))) (q (q (q (w 0x2d6c15d82630af6 0x180c0ce8273003a 0x239c5d687bb1022 0x1e5446b88f90d56) (w 0x2e42fb88a90a7e 0x239444a82d30c02 0x1040618120856f 0x62404880950c8a)) (q (w 0x1b0448786750d3a 0x7432b82b70d7a 0x180c408849102c6 0x1eec139819d01f2) (w 0x1aac4738325175a 0x22a429f879511ae 0xb4c30080b90bee 0x7647c88e5112a))) (q (q (w 0x1d3438886c71b91 0x9c4139801d0a16 0xfec1928bad0f76 0x239c052867911f2) (w 0x1804408889511ca 0x22a42fb86ab0172 0x235c29f8795033a 0xbfa00ec2d30e1e)) (q (w 0x2c5444d8163859e 0x16c41f880df06fa 0x1a0c13185490dce 0xe8c27b8a1111f2) (w 0x743b88d970116 0x235c2bd80a90b36 0x204c05c8359033a 0xb4c38780f91152))))) (q (q (q (q (w 0x1ba200ec53f0f2a 0x2e447382f905e6 0x7600e888105a6 0x276a05cc9111769) (w 0xb746aa80df843a 0x26641f842b783fe 0xe8e2a9818c864b 0x22a21e4c90f13de)) (q (w 0x38b448043d1812e 0x154e08a8a1a8a7f 0x213c01c826b1101 0x32622bdc8d7003a) (w 0x378c00e884f05de 0x7c06281088caf 0x19e60c682510316 0x19ba355c3fb1151))) (q (q (w 0xfcc33c83c9078a 0x27bc1be88a9012e 0x1af423d890f125a 0x1e541b0811300a2) (w 0x225447288ff0926 0x92432b88bb08fe 0x213c01c8881034a 0x19be46b87df003a)) (q (w 0x3a3233cc09707e1 0x1c3e17686e385c6 0x19be00e884f0cde 0x1c5e1fb84d30a11) (w 0x220417282df1d19 0x1b5a3a6c01d109e 0x27f464e46d7822a 0x1b5e08b86d68f77)))) (q (q (q (w 0x157a409cd970a15 0x3d4322455f98d6 0x20a627f8bf6903f 0x210600e870f109d) (w 0x44c3ef8c4b1421 0x235c00e884f01e6 0x3a32440c74d06b2 0x220416e821d0586)) (q (w 0x282412c808104c6 0xa840ff859b02da 0x244600e884f1082 0xfd41fd85ad11f1) (w 0x124c2b6850b1152 0xbac5cd82250f2a 0x235c36289931d1a 0xb0c147859b11fe))) (q (q (w 0x210415081ff05ba 0xa3e488801d109e 0xe0c5da8b571201 0x281c4348a0f0ada) (w 0x239c5cd8225056e 0xc8c2cd891102da 0x2104150828f06ba 0x3a343a6801d109e)) (q (w 0xa840ff82dd0586 0xa3e00e884f1082 0xa3c15bc1a50fbd 0x1b5a147c74d11ae) (w 0x5b4488828f046e 0xa3e00e884f1082 0x1f7c14783d11065 0x14005811a87a3)))))) (q (q (q (q (q (w 0x1d3415b88d68b5b 0x22a46de850a8daf 0x20cc46b85b107ea 0x1f7c36b80f3051e) (w 0x210414586e29083 0x7442785930a92 0x22ec32b816d00fe 0x195c49988a88dc7)) (q (w 0x20cc07986d70fbe 0x1b8c47c88d7051e 0x123433746e39176 0xa3c41988d70922) (w 0x1a36246868c9083 0x14241e384930922 0x1a32434c3ef0a16 0xafc609468d8926))) (q (q (w 0x2d3c44089118246 0xa3c419874d1022 0x1a3435e86810cea 0x1c1443483f907ee) (w 0x63434186e7121e 0x1b5c1e887df01e6 0x44c3ca85211152 0x235c3718457109e)) (q (w 0x24964728895003a 0x1b34220c4410245 0xfdc3468507124a 0x1484454886907f2) (w 0x115c46b889511ca 0x213c37181130f2a 0x1b9c3408675003a 0x63448787050d06)))) (q (q (q (w 0x1f7c36b80f307a2 0x44c22087948d1b 0x19d400e884f0dc6 0x243c38285070d02) (w 0x1f7c07983d1031a 0xd72220c6d711ae 0x204447288811222 0x1e5414788330e9a)) (q (w 0x7442786e30226 0x243c35e86810cea 0x1b5c07983d1031a 0xfe445448698fbe) (w 0xf2c22088690d9a 0x2254472850b0a0e 0x634487870511ae 0x1f7c36b80f307a2))) (q (q (w 0x235c1fb88a88797 0xf1c1f788a88883 0x1b9c46b84410a12 0x63448787050d06) (w 0x1f7c36b80f307a2 0x191c15d8e8c87a3 0x99417683d10e86 0xa841e5884104ce)) (q (w 0x1b8c08987950d1a 0x213c408889511ca 0x20cc3a688d7003a 0x210440943cb851e) (w 0x7442781130f2a 0x1c143a6826911ae 0x1dc4044818d121e 0x3cc14788330796))))) (q (q (q (q (w 0x204a1e8c7df0dae 0x235c1e888bb0cae 0x2240c6890f0e0a 0x1f7c1e587710dae) (w 0xf2e147883301e6 0x1b1c1e8c3610e99 0x110646b850b0e22 0xafc09383970081)) (q (w 0x3034339810906ba 0x17431c80030ca2 0x62c0628d930042 0x25c736867907de) (w 0x110413482671152 0x1b1c343867713de 0x239428587110e0a 0x235c00e8811112a))) (q (q (w 0xe14788330e9a 0xc1fa83370a7d 0xfca010c74d04c6 0x37b4293850713e2) (w 0x174129868903de 0x2894321805b0266 0x39b406286a5012e 0x10634986470d0e)) (q (w 0x7c12983090461 0x303434b80410002 0x23941ae80211826 0x25c00e8811112a) (w 0x99c46b800307f2 0x39b4352874d04ca 0x22a414788330d0e 0x1062c98ab28043)))) (q (q (q (w 0xb8c14788e71c99 0xbb41e5801d109e 0x17600e884f0082 0x1b34060410984c6) (w 0xdec2a684351d1a 0x16bc2a185b10b1a 0x164c41a89010183 0x1c4428381090542)) (q (w 0x225447288e70042 0xa3c419874d1022 0xfdc1fc8d9707ea 0x98c46b80031152) (w 0x239447380c08043 0x20cc3a68811112a 0x3062c98263051e 0x191c38a85d10a89))) (q (q (w 0x3044808ded1bd2 0x239415088ff0a42 0x167446b8811112a 0xa3c419826504ce) (w 0x141c02e80c18e9a 0x1b0436287371326 0xfe46cb83f50042 0x235c00188a907ee)) (q (w 0xce41ae402184c6 0x141c38780c080bb 0x1a0448787370e0a 0x7442780210316) (w 0x20cc04b8d9707ea 0x22a41fb83f9051e 0x1912010c8d70006 0x93c062801f00b6))))))) (q (q (q (q (q (q (w 0x24b4736818b04a2 0x259400fc097121e 0x23942c389011bda 0x20cc3a68811112a) (w 0xc45483f9051e 0x143a02dc02111ae 0x24045a48a4b15d6 0x1b546f68229086a)) (q (w 0x1af4496801f049e 0x2394267805b07a2 0x25c1fa8811112a 0xfdc1fc828f1066) (w 0x8446b80031152 0xc5ea85068007 0xe3a688d70042 0x1f7a010c58715d5))) (q (q (w 0x1c3c15040038006 0x158202dc01d109e 0x122c33740218042 0x11dc01088ff091e) (w 0x235c420879500a2 0x11fc1e5828f1066 0x3a32010c6571176 0xbac00e884f05c2)) (q (w 0x10447f84930f2a 0xc010826311ae 0x8600e884f00b6 0x1e5402883c912c9) (w 0x22ec23f874d1082 0xa3c41980970cae 0x285c46540c18fbe 0x11dc1e4841d0e0a)))) (q (q (q (w 0x20cc04b83cb11ae 0xce440b4109851e 0x124c26a88ff0c0a 0x14427f87951196) (w 0x7440888e50212 0x22ec23f87df11ae 0x1dc467e82670cae 0x22a41fa80c104d2)) (q (w 0x1d3414788330006 0x42629088e70042 0x1b32093c5e31629 0xaec4658c130e2e) (w 0xf24746841d0e0a 0x1e5402882eb08ee 0x49c47f8493091e 0x225447281091202))) (q (q (w 0x235c00e884f1022 0x195c45d847f0796 0x33f421a87df012e 0xfd406082690ee2) (w 0xa3c41980031152 0x16c47380210e9a 0x767678eca8007 0xc47c857b0881)) (q (w 0x235c355828f1066 0x302010c00311f2 0x23e42bd88d707f6 0x8414788330006) (w 0x30c0c440039152 0xa010c0f50246 0xe46b874d056e 0x16e096890b0179))))) (q (q (q (q (w 0x34fa060c3df1515 0x25c3f940c38016 0x49e1fd86f68213 0xd7c57a83230c65) (w 0x1c4438586c7144e 0x4ce1fd826b0a16 0x141a0f7c4b9173d 0x9b4486428f8926)) (q (w 0xc2626a84ac856f 0x14da19bc2ad1ae5 0x17c43b43978b36 0xf260a9850080bf) (w 0xf2e31a820315f9 0x17941e8c2cb0c5d 0x340048d48883b 0x11064078616886b))) (q (q (w 0x3404216448b962a 0x312c0ce8876885b 0x17945e68d9a891f 0x13c442e44b9962a) (w 0xf5454a44f197ce 0xb8c6cd45278aea 0x31f42a1c2ed0a7f 0x67448944b98972)) (q (w 0x2c8c1cf852c8a8b 0x38c68b852e8af7 0x20fa071c6350ac6 0x9ec12f45d1853a) (w 0x67454f427b8c6a 0x18ce09b86268c0b 0xbdc3c481a91161 0x323445846518f5a)))) (q (q (q (w 0x194232bc2f10f12 0x1fec14383650682 0x379c0c88a5d0cae 0x1d8c6fc88b08ca3) (w 0x135428346518ca2 0x91612286228caf 0x19be2a685930b61 0x3682339c0e702f5)) (q (w 0x7841484689812e 0xe2e017838a8523 0x245a0b1c1630c2d 0x1a36135894b012e) (w 0x1e7c06c84c1085d 0xaa4168831d0b96 0x1aae26a8cec8d27 0xe2a360c4d70961))) (q (q (w 0x19bc12f8531073e 0xe2e2ca854d03ea 0xc742e589711af5 0x12ec06c842e8a63) (w 0x120c36a442f888e 0x4f436044bb8902 0x90c15f8a3c8d83 0x840918213002a)) (q (w 0x560c6812506c2 0x131a010c50d0205 0x1cea092c4c319ee 0xb2c21e4197832e) (w 0x7f439546d583e2 0x53438146d78daa 0x8d46bf46e38292 0x238c6aa89d50e06)))))) (q (q (q (q (q (w 0x7f436b86d503e2 0xb2c660843c8dab 0x1bde11985990daf 0x166413080670e55) (w 0x1b5411986f7000a 0x384c31a8e9c8def 0x238c15182ad1952 0x2524579470f85d2)) (q (w 0x98c1b086bd121e 0x68445382590dae 0x2d9404e876f0fba 0x1c0c47182a30daa) (w 0x1c3c43f86f7055a 0x1b5416e8599046a 0xb84175843c855b 0x5600a835c8dab))) (q (q (w 0x346a36bc0df0879 0x1bde156802b0996 0x77c11980670631 0xb6416d802b0dee) (w 0x1b5c4a282cb055a 0xae36a82ad05b6 0x8ce08a81170e05 0x1e6c3d7870d0f49)) (q (w 0x23240a38866855b 0x936135824c85b7 0x39f218ccdcf0c65 0x9fc5014633934a) (w 0x1bde31a8d2a8daf 0x2c1a387c5f90005 0x192457a47158776 0x1cae1ea87568c93)))) (q (q (q (w 0x8b2324c6491b8d 0x6e4678422d81f2 0x1d3652684108e77 0x1d5e71682210f41) (w 0x25123b1c2291b71 0x8d42cc825d042a 0x1dc60358d2e84bb 0x1e5613a891915e5)) (q (w 0x234a3d6cbdd0fa9 0x1bcc39c47af8e1e 0x166466d47df8546 0x20464838d948ff7) (w 0x204e31a8a2f0a4d 0x1f6c469819f0f21 0x1e3424787d48f23 0xa419cc4b091f))) (q (q (w 0x191425d48358bf6 0x3061ea80c09083 0x46a427c59318e1 0x2352434cbad0942) (w 0x112421948819a8a 0x1eb63d687dc8893 0x1f3c3ea8be50f95 0x22563ea8d070fba)) (q (w 0x1c3c35e8dc710f9 0x1f52454ce6d121e 0x27f46e048b19a0e 0x5342b248bb9cda) (w 0x232e0c886a312c6 0x17ae2f58d4711a9 0x235e0aa814d1459 0x239631a82391941))))) (q (q (q (q (w 0x146c297870f1b6d 0xb5c39c86350a32 0xb5e15782a305da 0x25aa387c2ef1a31) (w 0xe469b88f9846a 0x23fe6a98dab0a3a 0x240615182e50e72 0x23fe17282df11fd)) (q (w 0x1bdc4ff83630635 0x34da37bc2e505be 0xb9416f8dab0072 0x240447f86f7121b) (w 0x18d46a880268def 0x3cc0c689ce91ff 0x14e429785bf138a 0x1cdc13d860d0102))) (q (q (w 0x1c4438481ff0d0e 0x173431a850712a6 0xb9c47f8489143e 0x18c42678e3f0bd2) (w 0x32aa13dc9cd0c5a 0x19a21b1c63506c6 0xd8c74984ff069a 0x9ec1a7834d05ca)) (q (w 0x4466f8d9084f7 0xa0c14082e7087a 0xb7c31a8cab04c6 0x9ec172857f0a3a) (w 0x2f74291812684f7 0xd361728d408507 0x67c656427b84f6 0xd8c1738d9086c7)))) (q (q (q (w 0x366a1b1c2e505be 0x44656814702ba 0x28540ff88f28b7f 0x20420a8cab04be) (w 0x16fc4ab8df10502 0x1c443438635195a 0x124c2838705133e 0x206c26a82e71b22)) (q (w 0xd8c16f82e50fda 0x1bdc054827b069a 0x17cc55b895284f7 0x22b41fd88fc85cf) (w 0x22cc3f1434d8a12 0x36aa1b1c86d0f7e 0x1ffa2dfc2e505be 0x13fc174827b05ca))) (q (q (w 0x9ee16f85bf0492 0x9ec16f82e50cd1 0xb7e486827b85d2 0x2a2172c50d12e1) (w 0x2c8445b41098212 0x115c2cb850d163e 0x17d444184a9106a 0x21f443d86031076)) (q (w 0x1b7c1db45bf8bfe 0x116436484ad095e 0x33b420084050902 0x1bfc38885090a0e) (w 0x13543018847107a 0x30f447788b6876f 0x214425488350a1a 0x212422b8c8b0bea)))))))) (q (q (q (q (q (q (q (w 0x143441a44018c06 0x2112202c4571916 0x180c1358921076e 0x21342c98b18876f) (w 0x101461e89c3076e 0x20d425484010152 0x115c64585f510a2 0x41a1dbc6031092)) (q (w 0x1e7c28f896d05da 0x23d2083c2af1596 0x17d42ff8d8d0a1a 0x115c41a8619020e) (w 0x85c51b89fe820f 0x12a408383b68803 0x143443241078b7e 0xede41a81070bfe))) (q (q (w 0x217a02acae100a9 0x216449087110d56 0x219c4c080a904d6 0x21ac2ff886500aa) (w 0x15630188390bea 0x2c8402a85510fd9 0x20e4432886b076e 0x17fc41a8603020e)) (q (w 0x167a02ac5bf0bea 0x2b0a083c391072a 0xe444f43918c66 0xe5663280398152) (w 0x12c41568333119d 0x19fc35789f5061a 0xe21dbcd9d1b3e 0x1afa01cc39504f6)))) (q (q (q (w 0xcc53e427b852e 0xb46074395806a 0x10046a98690805b 0xb2c10b82af14fe) (w 0x35c46a581ca8803 0xcdc06a8a98880b 0xb742008830866f 0x14ac53b4401855e)) (q (w 0xb7420089710b32 0xcde1578007066e 0x85c31b85730361 0x220d8c2af05ba) (w 0xb3c28f82dd042e 0x85c6ac82af0b8e 0x171c167851f05ba 0x1fda0d8c2af0362))) (q (q (w 0xbac6a94459866e 0x46c22c81551c0e 0x18dc16581b1066e 0xa240544459855e) (w 0xe40a6813f0b32 0x18dc55d832301e6 0x6c422c8113025e 0xa2631b83370fee)) (q (w 0xa2453f8ad90395 0x1e02144c637066e 0x45c1658d9b05da 0x18c2144c1b10512) (w 0x2fec2b4879f0a62 0xabc0f082ed0ae6 0x15cc6bb44599ae2 0x45c22c853f060a))))) (q (q (q (q (w 0x88c6b88405021e 0xabc31b81b10512 0x8045bd40398072 0x16542d841b18b36) (w 0x2eb45b642898aae 0x193c129445986f6 0x14c62a789c68a57 0x1ac229fc60b0d45)) (q (w 0x13fc73a45698b2a 0x167e2eb85c48ae7 0x294a2dfc5971979 0x1c75d45e989fe) (w 0x18b600388288c1b 0x1012187c59b061d 0x166c61442238446 0x16ce1b785b2880b))) (q (q (w 0x28c2319c19d175d 0x68c0ae464f8eae 0xeb62ca83ac82bb 0x13206dc0db0d69) (w 0x164421a404d86e2 0xe2e13f838a8cd3 0x16ca348c6070de1 0x164459c45b386e6)) (q (w 0x136207804c8d63 0x22413489190315 0x103e24f8d608113 0xbde17b82f10011) (w 0x172235ac0970151 0xd0c18e8a61085e 0x1b260aa8bbe885f 0x2a9236fc7bb0319)))) (q (q (q (w 0x24ac09646f184c6 0xb7c70946f780f6 0x239c013862a85bf 0x32384c51f0a3a) (w 0x1cde31a8c2f1a6a 0x1f8a3abcd9d15f1 0xe443ed47bb9c5e 0xb7a1c8c7b711ee)) (q (w 0x138c0ae42df85d2 0x288c3ed876d0f6e 0x1cd42e442e991ee 0x361c730878c8e6b) (w 0x1f5414787e08f7f 0xa3c67d87dc851f 0x1f2a147c7d519da 0x6bc3e48a61169e))) (q (q (w 0x135c2eb8e290646 0x6be38886c70f36 0x1f3c3d6853b0d29 0x1f1a3d6c7dd0fc2) (w 0x17dc3e587ed85be 0x20a63188323169e 0x20a42bf85870f59 0x1b1c0d787e10926)) (q (w 0x135c3e7828f0e22 0x6be3e987d50f36 0x274416f87f90f95 0x32b2147c4d70fc2) (w 0xa3c3d6c2e305da 0x361c47f81af0fc6 0x13fc3e987d50f36 0x9720d7cd130ef2)))))) (q (q (q (q (q (w 0xb2439c425d9492 0x8dc4f587331942 0x24a41cb81cd03ea 0x11b420f85c711da) (w 0x23fc554850d0852 0xa3e31a84ff1a6a 0x101212ec25d19a1 0x16aa1cbc7370a9a)) (q (w 0x2a8c0c546298c52 0x9ec1af4733895e 0xcac4eb895884f7 0x9ee131827a86bf) (w 0x2a523fcc8e519a1 0x19c42d448298b1e 0xf642c485270b5e 0x1a9c1ae82788a4f))) (q (q (w 0xc1c19182310d2e 0x2cc629831f0322 0x1940058053148e 0x8f460080210ee2) (w 0x1a9412982510452 0x25c1f886eb0d8e 0xfd420980a5137a 0x86410a837d0cde)) (q (w 0x2b842df892903d2 0x2a439b820d0a9a 0x2f3c1b8859d072e 0x18d41ba84ff083e) (w 0x2a545ac858f0556 0x8631a837509fe 0x13fc54a8b590b1d 0x331a029c63506ea)))) (q (q (q (w 0x11e407985f30722 0x5de0c0838d02ee 0x40c03282c7000a 0x85627f86350afa) (w 0x14523806302ed 0x92431a82150476 0x22c457b87c882ef 0x8563bc87d50fc6)) (q (w 0x8540bb81a51bbd 0x13fc124805f00a2 0xbc23c417785be 0x97c0e582d90433) (w 0x9fc37981f10ad2 0xabc1aa81770152 0x2f3c5ac88ff05be 0x107c2e28453052a))) (q (q (w 0x1e7c01080db0afe 0x14c39b8c1b06e2 0x13fc31a8375152a 0x6440be813e80a7) (w 0x1e2c07c884282ef 0x84029896084f3 0x1840c14021979e 0x5f2029c15f02b6)) (q (w 0xd04181406186aa 0x56e0c88c4b1b0e 0x1e643cb8dff0f05 0xb1e5c089e08557) (w 0xb1c48187211105 0x88450142ab8556 0x2e842574221880a 0x14dc10d8d56858f))))) (q (q (q (q (w 0x86e2e5846d0a5a 0x1f3c44e814710b1 0x230c31a821a8607 0x69c63c83b68437) (w 0x230c09887388723 0x2aac6cf41318436 0xbe4625421b9b3a 0xe5c17c848e872f)) (q (w 0x27bc5138b32872f 0x18d467687050e16 0x1ec6e58a94876f 0x634255827888a7) (w 0x2b4c39486870316 0x123e1d885750afe 0x1f0c13c84d51b1d 0x31fc1fd848f0dbe))) (q (q (w 0x320a247c8b11906 0x31f42478c7f076e 0x1cda1dbc4ff0c6a 0x1fe41db848f872e) (w 0x9d41ff43b789fe 0x219c1af887e8a5b 0x15d229bc8fd1192 0x19c631a83e707b6)) (q (w 0x1a9e31a8b531941 0x34d43538cd90e6d 0x13fc04086a78c6a 0x1dc61fd8c828dbf) (w 0x36e21480db0b95 0xba4284852313e5 0x57c04e8181145a 0x19c406d8c2501e2)))) (q (q (q (w 0x31fc3b8882906de 0xedc247835518fa 0x184c35382fd05f2 0x1b7c39b8ca1046e) (w 0x23fc27f86350ff2 0x36e2b381310042 0x320c752868d1161 0x13fc63e8c7f18f6)) (q (w 0x328411482f9072e 0x2a402881310c6a 0x25c63e40db81b6 0x13fc06d873685d3) (w 0x27fa06dc13112c2 0x2b2c081896d05da 0xe5e31a8d3511ca 0x25d44e4861d1b1d))) (q (q (w 0x31e440889070d3e 0x28b40d781bf1ba6 0x291c52481770302 0x8ec1aa86710afe) (w 0x18d440988291a86 0x3c416f80a911fe 0x36c2ee839700a2 0x328411484ff0042)) (q (w 0xd3446d43978c6a 0x243c4e487050c3a 0x32940c5434d8cfe 0xb9c46643b79b3e) (w 0x1d5c25882ed0d3f 0x15d41d88737055a 0x19fc1a689f50afe 0xab627f87f90c6a))))))) (q (q (q (q (q (q (w 0xedc0408deb0e6d 0x36c09881af055a 0xab627f83970ff2 0xab21a6ca4702bd) (w 0x602156c4ff145a 0x114e03081c108a6 0x3c422981770559 0x17741a6802111fe)) (q (w 0x13fc3fc83550c6a 0xab606d82df072e 0xab41cbc2eb0e6d 0x195206dc4ff01b6) (w 0xab602887f9072e 0xf321cbc6351941 0x27411583b71262 0x72c6f58a910102))) (q (q (w 0x6bc1cb82370e6e 0xd542298177145a 0x1fe432a834d05be 0x118c47f81310c6a) (w 0x8427f82ad01e2 0x36c2e685c50852 0x8ec1578960869b 0x1c443528810872f)) (q (w 0x28b40df876b1ba6 0xd54115845302ee 0x291c524865505be 0x2a44338839711ca) (w 0x204c39b88290452 0x171c09886351942 0x13fc15680f108c6 0x2a42e284290042)))) (q (q (q (w 0x23fc06d85cd069a 0x2b2c17685ee81b7 0x6bc6de8508855b 0x172c5738dad145a) (w 0xdc63e80f308de 0x312c05081c107ea 0x31fc02683af040e 0xdec5d68047070a)) (q (w 0x23fc00380f105f2 0xab405480510262 0x155c01081030476 0x18d469a85270e6e) (w 0xe1a103c4ff01b6 0x1dec0f58097033e 0x200c36987f70da2 0xacc2e541eb8fd2))) (q (q (w 0x1a946f7434d8852 0x28463c8711006e 0x31fc026815b13f2 0x11c1c2846308de) (w 0x7ac103837b0e96 0x8ec11482ad069a 0x1cdc09880210206 0x13fc31a8d350a4e)) (q (w 0xde06d80a900a2 0x6bc023ca0b0435 0x247c63d8c79034e 0xbe4026835502ee) (w 0x17bc20a846308da 0x4c447f865518a6 0xdec52380a90e6e 0x18d469a80db0a4e))))) (q (q (q (q (w 0x144010800b01e2 0x13fc01b82390452 0x31e402381a68143 0x1054231846d009a) (w 0xbb43a5404789fe 0x5dc0c081af008e 0x28416f805f06aa 0x23fc114823900c6)) (q (w 0x2c0788a470152 0x8401b837b00a2 0x18d469a85270e6e 0xe42023c0db09fe) (w 0x1054231846d009a 0xbb45fd874b052a 0x5dc0c08a2d035e 0x23fc16f8ad906aa))) (q (q (w 0x2c0788a470152 0x1cdc010837b00a2 0x36c27f8d350a4e 0x11c2be80650762) (w 0x2582031c0370c6a 0x36743e140a18262 0x31f403081a7035e 0xbe42e181c10642)) (q (w 0x6cc02783f50142 0x118c236804d18f2 0x291c05488ff082a 0x1564028800b01e2) (w 0x149c39b802106f6 0xec406d84ff1a6a 0x18c31a80470afa 0x11e01b80050262)))) (q (q (q (w 0x2eb423c821d1431 0x18c08c80470e96 0x14005837b0ab2 0x4c40108051006e) (w 0x18d469a85270e6e 0xeda01bc4ff01b6 0x6bc28480479262 0x1c26e8451145a)) (q (w 0x27c03e81c10102 0x33f463f823704be 0xd54660821707ea 0xbf417c8289091e) (w 0x4c401086550bde 0x1cdc01b825d04fe 0x13fc06d8d350a4e 0x11c0d7404d8c6a))) (q (q (w 0x6cc115891f13f2 0x72c175809d01e2 0x4c401088ff05da 0xd542b486f30bba) (w 0x97c040825d05be 0xdc13f804d03e2 0x13fc69a85270e6e 0x235201bc63501b6)) (q (w 0x19c0af40478a6e 0x13e0a3869e809b 0x18d41bd8cfd0add 0x36e0f3888280c7) (w 0x37aa078c5270d61 0x1a1c73241038102 0x142c05487111bd6 0x17cc1fd8915003a)))))) (q (q (q (q (q (w 0x331c5d1841705ce 0x8ac62589a30d66 0x37ac054415b85be 0x57e1418081012e) (w 0x5de457867d15e9 0x168c60887171ae9 0x243c51386bd0e0a 0x255a0d3c3fb0d06)) (q (w 0x5dc05481a70206 0xdec1c7815f091a 0x233444188fb0f2e 0x21ac47a889711d2) (w 0x56c40a87e11156 0x1cdc175822b1896 0x13fc0788a950afe 0x37aa081c2df0c6a))) (q (q (w 0x45c25385c10432 0x1cdc0ee82eb190e 0x18ac2ba84db077a 0x1774081836f0b16) (w 0x4c401088ff0142 0x13fc01b85b50e12 0xbb451940218c6a 0xdc3848021062a)) (q (w 0x2a42010c4ff0b6a 0x175c2cf8a3308c6 0x13fc2da80370e12 0x2860988961006f) (w 0x11bc050821714f9 0x2a844b040a18042 0x28409880370042 0x1f72010c4ff0e6e)))) (q (q (q (w 0x18cc3c64037808e 0x1e1c1958544808f 0x20fc181885910e2 0x40e07c8e148143) (w 0xd72098c50d18fd 0x820adc32b0d7e 0x28fc12c415f9aa6 0x7c47388e0905ba)) (q (w 0x57c13e80210c6a 0x9f431a81f282ef 0x15b458e8960834f 0x143447f863504b2) (w 0x9f4095802102ee 0x79e0af821702be 0x1c1463e8ced18fd 0x1a8c62083b7121e))) (q (q (w 0x2f620f5ca2d06ae 0x20ea0f8c2350ffa 0x34cc1af8e1501f2 0x1dc443c882f12f6) (w 0x7ce27f883318fa 0x3344d5807b1255 0x31fc0f980490372 0x13fc0f581f106aa)) (q (w 0x5dc286851911fe 0x4ac01081a703ba 0x3360f3815f04fa 0x18d4066808119b1) (w 0x1434641815f04fa 0x9f4095802102ee 0x15b41d640cd82be 0x77631a8cf50b62))))) (q (q (q (q (w 0xd1a0f3c92b1355 0x18c4b081eb892e 0x143428c80cd066a 0x9f4095802102ee) (w 0x4ac0bb8d1302be 0x2eca031c15f04fa 0x175c58e81eb0ab6 0x842868c9a819b)) (q (w 0x146447f80cc82ef 0x2584066c15f0042 0x7ce010850d03e3 0x4bc3638c471841) (w 0xd7c0ae871110f2 0x9d404584d50812 0x25ec6418ea718fe 0x7cc63d882f18fa))) (q (q (w 0x258c010850d09fe 0x217a0bbc06302ee 0x234c3b388d50a5a 0x1f54460889f10ee) (w 0x33448a41f392c6 0x14341ff873111ee 0x2e8a103c1470042 0x2ffc10388ad019a)) (q (w 0x105c13a80210a1a 0x143427f8da71b0a 0x14344d189630042 0x1acc66385eb0042) (w 0xbac06f81f31b1a 0x14340af84ff02ee 0x3862031c0630042 0x9fc31a86f30ada)))) (q (q (q (w 0x14340af806312c2 0x155c31440df8042 0x57c13f80210c6a 0x82031c06301be) (w 0x7dc28840df9a46 0xd542b68a7f0ffa 0x89461f85ab06ae 0x5de0af80210c6a)) (q (w 0x7ce5be835f1c19 0x25c0f9804f157d 0x8ac10a8ba3198e 0x16ac2bf856d1ae2) (w 0x20cc2868635187e 0x7cc285404f80be 0x331c48780970e0a 0x13a103ce4f1746))) (q (q (w 0x13fc06f8177044a 0x144054802102be 0x13e0af821d00c6 0x3a9a06fc21d02bd) (w 0x16f423c80f31ba2 0x2eb41bd8a91073e 0x16c42d58cfd0b12 0x18d464d8c7b01be)) (q (w 0x2a4010850d0a32 0x57c0f5855700c6 0x57c02782ed009e 0x87411285b0809f) (w 0x57c02783f50c6a 0x31ec1358c82809f 0x214c319879881bf 0x11e023884482ef))))))))) (q (q (q (q (q (q (q (q (w 0x1354490871115dd 0x5dc02386891086 0x20cc64d8c7b01be 0x326a023c4ff18fa) (w 0x14340f8804705d2 0x18c02880a90042 0x149447a4047809e 0x25c5a189b3003a)) (q (w 0x2e8c4d183fb04d6 0x1434115805f1066 0x11c02780510042 0x105c06680630152) (w 0x336010850d019a 0x1f7429d82ed0fc1 0x37e27f87db112a 0x268a0bbcd8d0041))) (q (q (w 0x8ac1038ba307f6 0x28a20f5c05f1066 0x163c0f58ad90472 0x38242e485ef06ea) (w 0x13fc31a80f308de 0x14441980cd01be 0x5dc0af80630152 0x84286804f008e)) (q (w 0x7ae023815f1276 0x1c4400e8de50a11 0xdc13583fb1242 0xabc1158ba3012e) (w 0x33406f817703d6 0x20cc027804700be 0x143403180510152 0xde0af802109fe)))) (q (q (q (w 0x348a023ced50fb9 0xb7c0af802105f2 0xb7c6894021806e 0x60c02286f6806f) (w 0x79447f8345056a 0x6e401080ed00a2 0x18e1678bee809f 0x278c15285f311a6)) (q (w 0x1072066c8d90042 0x4c206fc02111fe 0x842ed85c705c6 0x33601082c3019a) (w 0x3ac2098c2f30041 0x8447f813114ae 0x176c2ef8eb08263 0x3aca098c0210262))) (q (q (w 0x27e43b987110d0e 0x5de167802082bf 0x1e5c0cf815f1155 0x2a453a88fa82bf) (w 0x7ae3f08281051a 0x1ef42e484150631 0x7c61b281bd0586 0xd2c27889d710d5)) (q (w 0x7ac0f88323067e 0x1e5c0cf80f902be 0x233442888ab1bca 0x17dc0afc6190fc2) (w 0xcfc3a3883883d7 0x196c05441f18646 0x18643a388af1af2 0x17240978b60840f))))) (q (q (q (q (w 0x81c41c82a9063a 0x1c1c343899f03e2 0x124c32b87110e0a 0x210c3bf84d5033e) (w 0x20e20f5c15f03d6 0x22c4ab850d171a 0x7c64b085f70eb2 0x210c3c58eb30ec9)) (q (w 0x27e4388868703e2 0x57c30c81eb0366 0x5dc17989d1137a 0x8427f80cd0262) (w 0x57e14789608263 0x4c601082f10261 0x8416782f502bd 0x43406e415f80a2))) (q (q (w 0x24c19d8b6e81bb 0x2f6a0bbceb113c2 0x27820f5c0210852 0x5dc7068cc50676) (w 0x25c39941778556 0x2aa409b80a9082a 0x26f44b08093051e 0x33475781770b9a)) (q (w 0x57c0d781310d46 0x2da2049c4ff145a 0x23fc04982c91a46 0x2b3413c40938042) (w 0x243c4cf84f1076e 0xb2c1ae81590d7a 0x4c435185c9082a 0x176c0f5815f035e)))) (q (q (q (w 0x24c06f8a2d0042 0x5de01082c309fe 0x282c3d2833b10d9 0x7c4154815883e3) (w 0x37c27f81770646 0x8404985db03d6 0xc6420a86ac82ef 0x21d43c187a7110a)) (q (w 0x37c0bb85db1076 0x13fc0af81af0126 0x340a049c1310042 0xb0c01040df8bbe) (w 0x14e029817c82bf 0x5de3e386010d29 0x27da0f5cdfd1139 0x7c64b084af082a))) (q (q (w 0x62c103c0970b9d 0x13540f886ff0d0e 0x5dc4de8eaf1d62 0x13fc06688ff01be) (w 0xd1418d831d025e 0x8560af80930042 0x2bc2103c2070e65 0x9e44bd8b871d9a)) (q (w 0x20fc11687868433 0x86425782070dfe 0x20ba103c837082a 0x35f446442198a1a) (w 0x151476686830c36 0x9e43c5897b0312 0x86426a884310ea 0x4bc18d820703d6)))))) (q (q (q (q (q (w 0x14e417a8c3d063a 0x20dc23185db0c2e 0x57c0bb8345042a 0x4c404988ff01be) (w 0x7ae27f8021019a 0x21d44678bb510b9 0x4c404988ff01be 0x81e0f584ff0042)) (q (w 0x21e20eec28503b9 0x21aa10acdf10a1a 0x21e443385f71d9a 0x77464142199072) (w 0x22bc054850d1d4e 0x33b41fa83fd0432 0x267c34387050a12 0x2820eec2150dfe))) (q (q (w 0x77445689bd1bb2 0x171c2e4841508c6 0x23fc06f815f02ee 0x8406681310126) (w 0x3802050c1eb09fe 0x51c19581f1134e 0x176c75889e11812 0x57c0bb80a10b9a)) (q (w 0x4c404988ff01be 0x2860f58021019a 0x61c3628a971191 0x2174757897b040e) (w 0x28444e8875119e 0x37c09880cd09fe 0x7ac47f80210126 0x5de2ed8bee8143)))) (q (q (q (w 0x840af8eaf12f6 0x5dc758418789fe 0x2840c384d5105e 0x8404980df019a) (w 0x1722050c15f11fe 0x840af80df859e 0x13c165805282bf 0x3b40af846f0852)) (q (w 0x2840c889631066 0x23fc27f81310126 0x25c5d1404f8042 0x2a402f84170a56) (w 0x152c11481fd0a7a 0x20cc0f281e1044e 0x7a417182df05c2 0xa9423782cb05ba))) (q (q (w 0x2802049c021009e 0x1c443638687176a 0x1daa050c1f30a0e 0x98c1428361132a) (w 0x2a464381df0256 0x20cc66380a1012e 0x18bc5d1842905c2 0x23fc15282cf0596)) (q (w 0x13c16f802105c6 0x25a2050c4ff019a 0x2846f285f306da 0xb3c165862f0b8e) (w 0x8417188ff054a 0x1acc27f80cd009e 0x8402782e305be 0xb3c2e3850d0143))))) (q (q (q (q (w 0x24c010804f054a 0x24c02985710382 0x10a417082df09fe 0x13c16582cd05c6) (w 0x18a049c8ff0042 0x18e010804f054a 0x27e43598a0b1659 0x56403180a1198e)) (q (w 0xb2c3178093035e 0x13fc21482e3059e 0x20cc15280cd11fe 0x13c16f802105c2) (w 0x8402782a501be 0x185c298841c8043 0x19aa027c1e50bca 0x2b942be40638656))) (q (q (w 0x162c5d640938aea 0x11140368b971516 0x2861df84c30992 0xeec2c5823b1515) (w 0x2092050c4eb0142 0x1712066c44b1216 0x2cac43f40df83de 0x4c61fd88668257)) (q (w 0x5662ed8b210acd 0x314406881cf0b95 0x2c141df8477098e 0x57e0108573084a) (w 0x37b20bbc1590125 0x61e283850b07f2 0x11342ae8e0912c1 0x57c1dd892b175a)))) (q (q (q (w 0x4bc186829518b6 0x15cc2638b9900de 0x6be21284ff11be 0x7344b08bad1ac1) (w 0x2a741df80d31c12 0xc340978a691b76 0x17342e285c9052a 0x10940d784cf0c42)) (q (w 0x272435788df09fe 0xd0c1a4813e835f 0x164c06684a2827f 0xb3409640cd8a92) (w 0x77e10e800e83bb 0x2a420f0cd9d1949 0x25c18941eb8bae 0x38a0f7c6350102))) (q (q (w 0x6843ca41f183ea 0x81e402884283e7 0x18fa10ac2cf07a1 0x29c063801907d2) (w 0x12bc386850900ae 0x19ec37e899302de 0x10fc2788c4515da 0x135c194813d0952)) (q (w 0x205444b88cd11b2 0x21ac16f88830492 0x64c4aa40198f7a 0x6427f82df1106) (w 0x3cc16f88830652 0x1ef443581350312 0x297401081728033 0x4d400c8851161e))))))) (q (q (q (q (q (q (w 0x2a200cc7bd10d6 0x21ac45980191ca6 0x29a401340198f7a 0x31e0108ccc814f) (w 0x31a0b7c2a112aa 0xf7c02040c7800e 0xb2c30f419399e6 0x7ae71481eb0e5e)) (q (w 0x86615880d11389 0x8420f849908ed 0x34245f98b7a8437 0x165c28680210706) (w 0x8b62cb8cba8457 0x8ee27f84251699 0x12ea12ec96717f9 0xcfc61642799016))) (q (q (w 0xa0c17c87388507 0x36da141c5d7085e 0x34241bd4289843a 0xf74261428d9846) (w 0xe9c2128413189a 0xaa60a384b2851f 0xaae3ee81a511a9 0x1002156c0070571)) (q (w 0x2a8470380d901aa 0x80448242b5855e 0x265469242b998da 0x8431b42c99296) (w 0x1694108825085cf 0x354c427421184da 0x143400142e99aae 0xc0e0108aba85e3)))) (q (q (q (w 0x2c4a189c0211a39 0xc30182410042 0x1f6a18cc2d30bfa 0x1b4a19ac6010332) (w 0x164475585b103be 0x126c30b82cf1ac2 0x77e46f84e90aaa 0xcd6300833511a5)) (q (w 0xdbc1b88b8509f9 0x77c212802113ce 0xea40d78706867f 0x234c47b8507035f) (w 0xcd419f847f0c76 0x237c18381df0f6e 0x133c18c89610c02 0xc16986030482))) (q (q (w 0xe9c4f341df8bfa 0x8421281df1216 0x17f400186030482 0xb4c18c860111be) (w 0xc3018241004e 0x11da0efc2d30bfa 0x8420f85d90e6a 0x16c42ed8288866b)) (q (w 0xa26010880f0916 0x145a19fc55717ad 0x264c283848d0922 0x2d3c1e187210d8a) (w 0xcac1bd8d331d5a 0x185c43e855505ea 0x36dc15d85db05e6 0x107c4bd84d5067e))))) (q (q (q (q (w 0x237c2fb8289084a 0x180c12088d31122 0x17f400181eb11ee 0x1804169896103be) (w 0x1e42144c5910632 0x18542d442bb8c02 0x164446f8bad0b12 0xb4c4b086030482)) (q (w 0xa2614486010632 0xd1e3c882fb0c81 0xc64169896111a6 0x107c4f3434b8c02) (w 0xd5e0108371092e 0x11fc26a81eb105d 0x77c0a3873102ba 0x33f475388d3114a))) (q (q (w 0x17f4001896106ae 0x237c14486030482 0x77e18c82d30c02 0x1f6a1b6ccd513cd) (w 0x77e18c860103be 0x33f40ef828f12f5 0x258446f828906ae 0x90401086010632)) (q (w 0x17f400182d30c06 0x13b40d7850483bf 0xeec47b8573099e 0x237c23f8bad0c76) (w 0x320c30088a507f6 0xc183896103be 0xb4c30182410bfa 0x33b41d88722835f)))) (q (q (q (w 0x4340a58791014e 0x27ec27e8eab0da6 0x203c1be84cf06de 0x26bc6b0815f13ce) (w 0x22941fd81af1512 0x25840ef8c830042 0xb4c3018241084a 0x180446985fd0006)) (q (w 0x180c120896106ae 0x6be2fe800305a6 0x267c382834719d9 0x234c26a87db1be2) (w 0x22944bd81df1906 0x6bc01381eb11ee 0xc30086030482 0xa2616989610bfa))) (q (q (w 0x3cc3ed83471c29 0x84144841508ee 0x9c0f588f712f6 0xc3018241035e) (w 0x234c1fd89610bfa 0x229416981df1906 0x40c3ed42898c02 0x6bc4bd849f1a66)) (q (w 0x22940ef8c8307f6 0x9044b0828911a6 0x40e30082d30c06 0x9044b0849f0575) (w 0x2c72147c2d30c06 0xa3c081882f0b16 0x9040138289175a 0x25842fe80030c06)))))) (q (q (q (q (q (w 0x6bc30088df05a6 0x6be1a48d708207 0x3282144c2df01b5 0x2c32147c2350b32) (w 0x133426383b1099e 0x1c144a384c28577 0x62c3e1890f0762 0x353215dc2bb025e)) (q (w 0x18d41c586d70a9a 0xb0c4e2431984fe 0xdc640f8742868f 0x35ba1c3c12f1841) (w 0x11cc2d642018402 0x169c1708a071576 0xb7c2bc8293195e 0x33040ff8259138a))) (q (q (w 0x2824035809b0b36 0x3902149c2df0fe2 0x4544398caf05c6 0xb7c2cd8cc10526) (w 0x27dc4f24293938a 0x1fc406a81ff02ea 0xb7c4e28293046e 0x321c11689e481ab)) (q (w 0xb7c4e280d50066 0x89469e40d583fe 0x3540ff85bf05be 0x1ce417689de8527) (w 0x21ec06a82930586 0x13da06ac2df1042 0x165c4be419b8336 0x14343808c388527)))) (q (q (q (w 0x8b611680028717 0xe4626884d31395 0xcd65d6833506f5 0x57a1cbcc5b0005) (w 0x17dc3cb43a9851a 0xbe41798d90875b 0xede3a38002875f 0x1dca1e6cd5d0eb1)) (q (w 0x11fc55f43d19bea 0xc542b6828287d3 0xd0c4e682df19ae 0xb7c41a82408507) (w 0xa0e16f895d0506 0xa18ac51f1be5 0xa6418643ff8b96 0xec43b1432d865a))) (q (q (w 0xa204c5750aee 0xc0c0014413930a 0x10be27f8aba8607 0x19c5048c0102e5) (w 0x9ec061444b80de 0x240c2cc832309b2 0x35c415782891106 0x258415082df04ae)) (q (w 0x5540a688cd0896 0x5ba061c12f11d6 0xabc643871d022a 0x5be4b082a112aa) (w 0xb610c802d0e39 0x23ec2f581a11685 0x1f843ef87730a72 0xbc643809d19a6))))) (q (q (q (q (w 0xb40b684cb0e3a 0x7fc06a825904c6 0x166c12488eb1412 0x2572016c0c302de) (w 0xb4017c1730626 0x329a016c0c302de 0x96419082a3043a 0xbc2cd802d03fe)) (q (w 0xbc32f8960805f 0xa016c235005a 0x3b34174402f818e 0x17c06a887c8187) (w 0x21cc4df85ff00bf 0x343a0b7c021018f 0x10d20d0c3af033e 0x26b210cc63504fa))) (q (q (w 0x1784554427b8c6a 0x266c27b42899612 0x27ac001431387fa 0x112e2868158875f) (w 0xa228ca130fc1 0xa940014425884a 0x114e2ef8002854b 0xa231c5c50005)) (q (w 0x259c001446d8b92 0x10ce2da843288df 0xa239c5d70005 0x108c001441f883e) (w 0x10c62da84308847 0xa215c42b0005 0xabc00144298852 0x11e62ec8002855f)))) (q (q (q (w 0xa159c2b30005 0x16d44ef42b18562 0x123e53480028917 0x28ea249c5b50a1d) (w 0x2a8400144a38b6a 0x136654780028997 0xa26dc74b0005 0x2c7400144dd95b2)) (q (w 0x141653e800289e3 0x2d72286c6f90005 0x2d64001450f8b6a 0x145e39380028a23) (w 0xa293c9290005 0xe6c001452b8eaa 0x14b65e780028737 0xa298c9770005))) (q (q (w 0x26bc001453796a2 0x155e31d80028a7b 0xa2acc5b51779 0x2f1c001455b92b6) (w 0x15b65e980028ad3 0xa2b7c93f0005 0x308c00145719836 0x15de62f80028aeb)) (q (w 0xa2becc5d0005 0x30f400145678ace 0x169e61d80028b1f 0xa2d5ccb30005) (w 0x353c00145ad93d2 0x170658d80028b7b 0xa2e1cd610005 0x2b2c00145c59abe)))))))) (q (q (q (q (q (q (w 0x17266b880028b8f 0x17b22e5ccd70005 0x314c00145cf8b6a 0x1c603880028baf) (w 0xa2ecc82b0005 0xe9c00145298a52 0x176e6dd8002874f 0x2a2a2eecb8f0005)) (q (w 0xeac00145df8b6a 0x178671480028757 0xa2f6c8270005 0x2c8400145ef96d6) (w 0xa5e14b80028c2b 0xa30dce050005 0x16d40b6461f9802 0x18a62da86e882db))) (q (q (w 0xa03fc5b500fd 0x3fc00142d185a2 0xa862da82a081ff 0x265a317c5b51c79) (w 0x2aa400146338b6a 0x18fe53b80028c77 0x1ca24ac4950005 0x3b1400140738b6a)) (q (w 0x95e12b80028cab 0xa32dcb370005 0x16d40b9465f92e2 0x9e013800282e7) (w 0xa2b9c5730005 0x87c001454b8a96 0x15862da8560843f 0x10b2335ca7f0005)))) (q (q (q (w 0x167c001442d8b6a 0x19c64fd80028b3f 0xa33dc6930005 0x20c400145bf8b7e) (w 0x1a4e2da87ae8d13 0xa01cc0390005 0x88c00144018802 0x3062da80c08447)) (q (w 0xa34ac5b517c1 0xcdc001440f881e 0x1a7e2da88a8866f 0x1122353c9d30005) (w 0xe5400144498b6a 0x1ab65e58002872b 0xa357ce790005 0x29c001415f82be))) (q (q (w 0x5660ac8002814f 0xa010c0210005 0xd3400146b19d56 0x37e06f8002869b) (w 0xa050c5b50141 0x5dc001435f86be 0xb9e173800282ef 0xa0d7c1af0005)) (q (w 0x16d4066422b8456 0xb961728002819b 0xab2146c28d0005 0x7ac00142ad8b6a) (w 0x97612e800283d7 0xa2dacbc50005 0x86c00146d79512 0xd5e1ab80028437))))) (q (q (q (q (w 0xa15ac2b50005 0xa4c001423b8476 0x1b7e4fb80028527 0xa1c5c38b0005) (w 0xea40014335866a 0x30e06180028753 0xa0b7c16f0005 0x112c00142898512)) (q (w 0xa8401089548007 0x354c28d852e8897 0x32297c6350e72 0x31143ed427d84fa) (w 0xfec54346e98f6e 0xc4411485de8de7 0x210c09e8e210b76 0x1bde1eb83e309d6))) (q (q (w 0x2dbc2dc8e950bbd 0x267c37b88530666 0x141c38887050c9a 0xf8c1eb88450352) (w 0x5cc24f8bad0efe 0x212423f84cf1072 0x2c4c40046f78f46 0x20ea27cc4f909fe)) (q (w 0x2a43148ea505f2 0x2bac426883f15b6 0x6a427c8cf91002 0x2eb43bf83e3108a) (w 0x212448584cf093e 0x305a27cc1730f46 0x2eec31b84691136 0x17a442146298b36)))) (q (q (q (w 0x1c6c1878b450fd2 0x1c143ac85b7133e 0x3254131827516de 0x214c19d8b7909c6) (w 0x11fc400859b0c52 0x127c3df84f90f46 0xc3e0b988450f8e 0xcec27188171001)) (q (w 0x214c31488008677 0x1e8c187884d0676 0x1f1c24f87bf09f2 0x305a187c173108a) (w 0x20ec19dc2f905e6 0x1562187c173061e 0x15664248bad09fe 0x371c13181931099))) (q (q (w 0xc8c1a1883b1362 0x347c28387110d8e 0x156442184d71002 0xc3c05484f908fe) (w 0x21140d48849175a 0x13e63d1849f0efe 0x2a43e38ce51889 0x15645d888428ab3)) (q (w 0x325438886871002 0x21140d484f910a6 0x1e8c23f849f0efe 0x18c2187c173061e) (w 0x1bda27cca5506a6 0xd6418784f9061e 0x5ca27cc8530b16 0x2c0a2acc849175a)))))) (q (q (q (q (q (w 0x156427c87a308fe 0xdbc6f044f9908a 0x1d6414084668ab3 0x3aa441f889b0e62) (w 0x347427f84690f8e 0xa062cb847f1092 0x1b0411483b10bbd 0x1c14326899f0622)) (q (w 0x135c2dd85070e22 0x28209ec13d17c6 0xa0409e884309fe 0xc3c41c847f0b16) (w 0x21140d484f91076 0x21240b98bad0f46 0x39f43e340a19002 0x1c445b7864d0b72))) (q (q (w 0x214c1998c9509c6 0x1e8c23f81a90142 0x286422830f1072 0x1dfc09ec49f02e5) (w 0x17ec12040a18142 0x5c2050c0a10353 0xf6c0678431175a 0x544424817f02fa)) (q (w 0x2eb2067c4450142 0x359c0bd817107b6 0x33fc22280cf068a 0x2840a888491ad2) (w 0x13a424d8172819f 0x28442481a9019e 0x24ac24e8714819f 0x33c05081511092)))) (q (q (q (w 0x4f40d440cf8352 0x2eec1f38b4a827b 0x2eb424b84f30c62 0x21240b981718692) (w 0xa062fd82410142 0x5f40978af3107d 0xb363438759059a 0x5340c48adf0fd1)) (q (w 0xb3403d817f025e 0x200405080eb0d2a 0x2eb432b87110d0e 0x33c421885302e6) (w 0x3ae424884508fe 0x2b44ee8a651075 0x305c2f583cd05f2 0xf8403d8aeb0eb2))) (q (q (w 0x2d2c03a83db07ce 0x199c40080a101d6 0x21245d686570e22 0xa044298173092e) (w 0x17ec120819f08fe 0x211406788430efe 0x371c35b80a880eb 0x205c615884d0762)) (q (w 0x262c311883b0b6e 0x200426a83230682 0x272438886c702e6 0x334a075c6570e0e) (w 0x98c3ac81e9004a 0x93c15b825306fa 0x2a411480970cf2 0x20fc1fd89dd0bbe))))) (q (w 0xf5c1f280cd109a 0x3ac03a890b07c6 0x1a944f78bad0936 0x1c44382880102e6) (w 0x90414088530cae 0x4f43bf819f0bf6 0x11fc42480cf1086 0x963e388450142))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,136904701288562),(4,125356406538375),(6,125356406538379),(7,125356406538387),(8,98967321968656),(10,29233222134314316329596799642261265991261227237386),(12,708176664100139236426242064415),(13,74962256289212361784475745),(14,36574175444396339576037408),(15,8377647825138995449960361045000223),(16,14967038066),(18,67103389717813105756364854),(19,121510666362994),(21,1080966727188471920),(22,136351992635512),(23,1035946121862733938),(27,1581086),(28,999901933895303246),(32,1121528813870252208),(35,131948911910927),(38,981886983751221391),(39,9335174024612539990197),(40,14966702233),(41,544759510679549847462585991314),(42,7084112724291507142688),(45,37887480728195765903539943364824760456),(46,1012731670813146649328397598752),(47,1004408282301644864),(48,5111711971772808855189187672096916),(49,37782916774043986778521632),(52,1071953480082833547),(56,986406527370879090),(57,569519521498012310903213572211),(63,15436791923),(68,19647258389713345988214801),(71,136899466100823),(73,1071980969685581992),(76,69521425977625283500105928),(80,977381185167450166),(81,871582329921136333856434470944),(83,995413728706117746),(84,1425454),(92,1292601816894627872),(96,114912723812467),(97,75264524642111066874380402),(99,122609909366848),(100,62870046285209169762017416),(101,127242468005662085500534803),(102,623997044324473769616368795763),(106,127005874454574),(109,136352327729185),(110,64987511238522682488291475),(111,623995533130337287280361431154),(113,614090803558139192279955792038),(116,64383048328715367900954771),(117,257284543788418249606955007266481326440480),(120,76473450493250894112178356),(126,117659959230487),(127,69823694294472646213025906),(129,15435522103),(131,1657386792527667271),(132,52591188072104872689000474),(143,1072082975572320985181528924174),(146,67103500542408130997485714),(147,34155733468823776454246414),(149,1080969470195408960),(152,8855274878243026100282),(153,42041784819369028507202486142413168672),(158,119309226680435),(159,1139514622124163105),(172,136904365744242),(173,1873566168825421856),(174,3579082724898160984081),(175,990912329042026610),(177,75264192533143952200892568),(182,16644751475),(183,122608432332864),(184,5132066192780215309974142203437208),(185,16644489331),(186,64986515114354248252702858),(187,9187550529677042188402),(195,8276094665860160089353458796740640),(201,1121528813870227632),(202,10470162465),(203,1441187618846138397),(205,10551893411576533925905),(208,1121502420288675873),(211,1004398935513636999),(212,14362787955),(213,11806208973588706598929),(215,9334894775044075135090),(216,1040455772226838663),(217,10201727009),(219,67103352950441142543343768),(227,36272091640008663909163026),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(237,14905419600110310195234),(238,7969808679346279465096),(239,16173719607),(240,981886983817388059),(243,564565645203929936007949082760),(245,1139547609688113266),(246,1855551770315939888),(247,8228040583872667443215),(248,614090803558139192279955792041),(249,34155069282443883503108113),(256,1040434330005020807),(258,71939609680754869359984774),(259,8043618185727237677083),(260,1035937327380496551),(261,1035927981128999046),(263,15436030048),(264,61151790221315500427210358911792193550),(266,16980345013),(268,68916999776635988869259406),(269,968391028141899890),(271,571997215002210520882378014834),(272,1040455770481967273),(273,6936818045460558168178),(275,8412557571358597644438),(277,1040449724912582770),(278,127006881923186),(279,1342097980676988938),(280,1342104577746755594),(281,8855405529915917942896),(285,986406525491798130),(288,14362787926),(290,14020088496554242351149),(291,63140865388219903148654454255768895554),(293,1059696320886729280101571313679),(294,11142342363015744405542),(298,100067437764751),(299,626466575550026991478833766514),(301,792729753094504590),(302,6899870498173819601010),(316,3189142692455342283396361881810283811928391690),(317,8523400165387843002538),(318,8412526042863006523531),(321,139102583791803),(324,76171477261239070286585970),(326,1040456872812445810),(327,1135039062660833455),(328,1080969475833340078),(329,1040449172807925874),(331,1032495794575179479632694444058),(336,16644882547),(338,100617462112370),(340,12765556771658043711519),(341,131948912058401),(342,6863013050369096867955),(343,102816619585650),(344,100617327632498),(345,102816350888050),(346,8338910223695779127410),(348,74962256325246109491781767),(349,4503237213220062389126429973667854),(352,517249969341432039186687935647780430217282),(355,279803768724232379098615513114),(356,34155733468823776118824992),(360,124257498996850),(362,136901412724790),(363,1121518915312607411),(365,8855419042361449373723),(367,1581239),(370,127003996086386),(371,15973671026),(372,9187564043226448298152),(376,15504007282),(379,125357278830727),(385,16174997618),(388,12765709902292852555850),(393,29319845682366284872990737),(394,16443138216),(395,1139534965237194939),(396,8892371097651835691177),(402,1364634672860545038),(403,126458467917914),(406,11585073224685896048666),(407,57491443542417847953778846112267059206),(408,6369414446248334289892341505540106),(410,75264044954694361174982770),(411,1076463127560872050),(412,123617277192009961460531234),(413,136902151159862),(415,1121528814340014249),(419,1040432131384664214),(421,450593),(422,1017931725836279922),(427,1121522765482598514),(431,309519467786282299260091490318),(433,86447494099214436525146126),(438,8486502191785355919569),(440,136129065463146919049809389030130734678022),(447,12322888959833724805134),(448,12027736550504451858438),(451,103366643802139),(453,72846304054484587716984946),(456,117269494288334069109948482),(458,896319142465953906),(459,1017933926738837618),(460,138555176706172),(461,1139540462795399282),(465,55501070142877549440903508809371344910),(467,986406529921523826),(468,69823878788954775369646194),(469,1049459124130619506),(470,136349642842136),(471,129757875617906),(475,1032479775902164654429017956383),(476,1486237360156401674),(480,138552827887740),(484,1004420377198420115),(485,8523413698177427456135),(486,819734300642762767),(487,98967322066972),(488,1116971880478400527),(492,130857051988138),(500,65587804742749496837095438),(511,124258908258418),(512,842273745968218226),(514,1044962122311000233),(516,589330793661486926694128672782),(519,9187464955233519591538),(521,1139547609016713330),(523,16644882462),(525,124259512213643),(526,139104932823221),(527,118211795902578),(529,120410819158130),(530,120410953375858),(532,118211661160562),(533,120410684416114),(534,569519521498016848592064020595),(535,16175030487),(537,981901281160478835),(538,8781677098768578969742),(542,131953476305008),(543,1292568831142920221),(544,75264635318068610969821394),(545,2535548817783202240660741470543901),(548,1103501769634365555),(549,16644882655),(552,1116976276981882910),(553,139104664068210),(554,73752592536779443454320793),(556,616563056527160169971571941511),(558,29319661219454985995280398),(559,29319845736439718850330655),(561,134155586912370),(565,9187564043226113040535),(566,134154512908402),(567,842271545871089778),(569,139104933027954),(572,136905641074802),(580,136353804386393),(581,136352327688256),(583,986406529451376754),(585,15436898419),(586,1017933924591100018),(592,1121521666105114777),(593,9298280537014675341427),(603,8892168412026620747834),(604,1139547611097399374),(605,123314123386405015691821122),(613,1017928977057505394),(620,8338928240844812271730),(621,9298276030116244635762),(622,842273745968128114),(626,2515266406971510306941989988876316),(628,1026942225773822109),(632,1139547610761887858),(635,10551893412126692392977),(637,34155069282441135797829663),(642,842273746773524594),(646,1121511768218574962),(647,67103426741923787801411699),(648,1139534964968824946),(651,1085494518219350130),(659,127558852591730),(660,1049459124130234482),(661,124259646742642),(662,1121520566459342962),(663,8523400163738776830118),(664,1121523315238314098),(667,129757875880050),(670,986407080079966322),(671,76472749431397802342301729),(672,7084207325725359611937),(673,16711606350),(674,2398346975798534291481),(675,13282196222757367775272),(677,6936818045460960821362),(681,8191327264458348617875),(683,76473745596115128784969842),(684,136354006147224),(685,9003029041347177382002),(686,74961592138866218084008086),(687,72544146395566073649102998),(688,76171514199764863649734771),(689,74962256325246109491724454),(690,66496823744058005491163275),(691,1121530462801936498),(692,8191327264456335057010),(694,8191340768108660023410),(695,74962256293719261088104562),(696,124259378307186),(697,990912328974811250),(698,127008157376626),(699,68312389450507019835555954),(701,8781695141208057888977),(702,1017933926738862194),(705,999917329071677587),(706,37480722217142522764345388),(711,1121520564580032626),(719,1139547610090717298),(723,559615093345517799776568885302),(725,1135043460707270770),(726,1139547610090455154),(729,999917328266371207),(730,986391135013396594),(734,9298276030114566692978),(735,127558852329586),(736,1044962121505898610),(737,986407080079450226),(738,1099002568590942322),(739,1099002566443196530),(740,846779546565165170),(741,1139547610761625714),(743,76171366540235082543718515),(744,819718359335002163),(745,13724918087124272185396),(746,1121527164938305719),(747,8338874179505261527154),(748,76473745632148873740353650),(749,8412701704137785655410),(750,1139534963089514610),(751,129755929460851),(752,1139547609687883890),(757,16107307089),(758,1139537711600148594),(759,1139534962821079154),(770,10551929459065653248025),(772,12885540897),(773,9335052420824926757018),(774,8486470650642897944723),(776,100059920646177),(778,1121520564311597170),(781,1139547610426032242),(783,127007150391410),(786,105565598990369),(787,10551785325185745502233),(790,1035948325248360595),(791,15435980878),(793,16643940430),(796,14351864145614343323654),(797,134155922456690),(798,14499438098204019736582),(799,69520134534379144305754226),(800,1035933474257379361),(801,14942159955973048975366),(802,15089733908562725388294),(803,15089887040847405711394),(804,279807093454649707523289243680),(805,3514655),(806,3547451),(807,9335137994166521954484),(808,14362001441),(810,623996740100554288130782445682),(811,12987070831177367224352),(812,2957581),(813,68916852360312683276427378),(814,3350797),(815,124255217016946),(816,138548935098401),(817,3481873),(818,126456722620471),(819,3547409),(820,8892357563210836279438),(821,842273747041992818),(822,3350805),(823,1085494517749383337),(824,1139547610493419634),(825,66496823744058005826723980),(826,3449113),(827,3547417),(828,12322785372643577421855),(829,8338932741693915963506),(830,3023135),(834,16644751456),(835,3547423),(836,846779546565034098),(837,14499591248083033849922),(838,34155069282436737415774239),(839,3187015),(840,8486502173637977514081),(841,15435980896),(843,3186987),(845,3350827),(846,10551974489564368805902),(847,38219199386220596571603232820713218070),(848,3481903),(849,12886179873),(850,3547439),(851,15369388146),(852,3350833),(853,106390084321065885076414496),(854,1121520566325100658),(855,9335174022963070926962),(856,986406526431354994),(857,136354878455872),(858,95662813470735),(860,3350845),(861,80273610948675),(867,3547457),(868,986391134678147211),(869,8892402596457726746766),(870,14942313105852063088706),(871,80273610948709),(872,80273610948638),(873,1035908187906162790),(874,131953677508720),(875,8191340775807120490610),(878,9335174030110903369933),(879,127007687327858),(881,8855279414832968810608),(883,3481935),(884,86446682307337515455217678),(887,282280555275775397087943393298),(888,1071952929722081295),(889,34155733468823776722993184),(890,12214755358),(896,132506319544525),(897,1080944184179867760),(900,1139536614437609586),(903,136904567341239),(907,12986944727088460570656),(908,8892402627248079315142),(910,1116972981198831736),(911,111527207249060129654824974),(914,130857722667147),(917,7564079388915934544008),(920,3579064710499651502097),(921,27808651527870649867649038),(923,122610177704104),(924,125356406628520),(925,65289410557456870878118033),(926,136354341593184),(928,1085494517078286505),(929,123314123386405014953541657),(930,9187577558973267247304),(934,9335151500566417998024),(942,869291496381349984),(955,309514329630138468605683433497),(957,684627416971264024),(958,8892402627796627103889),(960,16644751438),(976,139104396050640),(982,16711606302),(986,9297861653862831333457),(989,1134986279256711183),(994,1085498367919333575),(1010,24181431293125797785845774),(1012,819735405792378934),(1014,12952453150),(1016,864771402066083904),(1017,23879015370781403396653070),(1019,80273610948686),(1021,124258371461295),(1022,1022419930287661190),(1023,119858848399450),(1024,15436529779),(1025,80273610948704),(1027,16175128798),(1031,8597218688323234226386),(1037,138550546071676),(1044,9298240007917235028172),(1046,999917328870719511),(1047,138553901629564),(1049,12886147105),(1056,16617317561422626556905373725637033990),(1069,8855301930079440609313),(1076,75264044963701557141061766),(1084,126456320933946),(1088,1080981568514555993),(1095,66498483964537087903039633),(1111,86441553765684210439553055),(1112,138553095594014),(1113,10551803340134145040398),(1117,23879015370789649801011222),(1119,138553901891708),(1125,8117432186374928293921),(1131,1135009920837574749),(1142,1040455773166362759),(1143,1121523315976298665),(1148,129757540212911),(1156,12322934001327489499206),(1157,125359158403281),(1159,3383583),(1165,9298276031213608435826),(1166,10551947470165694996502),(1168,238048629882912),(1169,157784281055264),(1171,837722313356206107),(1173,1026940026482163865),(1174,3383599),(1175,12986944725439260139551),(1177,279803768576604364068803043350),(1178,3383611),(1179,1581209),(1180,8781713139660964085898),(1182,86446239315251122252668960),(1184,1026940026280878283),(1185,2398346963154150572046),(1186,102816082608270),(1189,1441214007527989280),(1190,8855419025868775497821),(1193,15436791929),(1194,16644882646),(1195,10551947470165694996494),(1198,16644751542),(1199,3579078221848289452046),(1200,16644882614),(1201,12886081569),(1202,226503757791264),(1207,109962371203209),(1213,126458468417626),(1215,8523395679382683443335),(1216,1044962122311065775),(1217,9187564043226314105007),(1219,1139543212849643722),(1220,19647258394216945615552526),(1221,37783211944481459865616416),(1222,1715924790516776992),(1223,1121530463808848073),(1224,963850593868234838),(1225,3514721),(1229,1292586425543950368),(1231,3383643),(1232,2892123),(1233,136355549855856),(1236,1134987379708313724),(1237,65289927079803932852248712),(1242,86441110935733452277014553),(1243,16980418780),(1244,138555109851260),(1248,14362787870),(1250,1040432131183337622),(1251,1139536064883155144),(1252,3416445),(1253,14315123807345938333762),(1254,16980418748),(1260,824241204979908742),(1264,136352328237120),(1271,3383631),(1274,3416411),(1278,2744607),(1279,125356406562984),(1281,1040428282691272873),(1282,136904432746649),(1283,1044962120432017583),(1284,1040432130981970062),(1286,708174244735713846544371671072),(1288,2398292919958622093326),(1294,166029410197518),(1297,1035930179346415643),(1299,3481969),(1301,175933739245600),(1306,7969930299079226892424),(1312,1855545173246074912),(1314,61355900246275644908060686),(1319,76472970805842434749710536),(1320,56220363783318729667117082),(1324,11585073225236054728730),(1325,139102985756733),(1326,14362820694),(1329,136355549724784),(1333,999917328870465671),(1334,68916963067816319242567830),(1335,102258474082319),(1336,1044962121572728967),(1338,279803768724178321057532600345),(1340,8486326530506415587462),(1345,136901479956576),(1346,279807093454708262015361998880),(1347,29319698112943136233275424),(1350,139104932995265),(1352,136905573990569),(1353,999917328870744214),(1354,1071986468854644940),(1357,3579078226246335963158),(1358,999919527894032538),(1366,1441220604597633053),(1368,62871485144761566481203340),(1370,37783396411922195417628704),(1373,1974494),(1374,9298275991627162722397),(1375,29319698112917294823981070),(1377,10551803340134145040406),(1378,68916704768357243251392650),(1379,29319845736440270149648410),(1380,1139541562776838349),(1383,9335174029561080512725),(1384,29319698112917294823981078),(1385,13577312604388730871887),(1386,8191340772507713495179),(1387,76473745632148873740386504),(1390,8296213655892576140887563882962958),(1392,1085494518957400233),(1393,869297544366366874),(1396,34156139337730741036646417),(1397,1121528814205984976),(1400,1080983763846643793),(1401,10551893412126692425745),(1405,1071986468384489611),(1408,1589788262728417302),(1409,563003285641371677),(1410,999917878962176135),(1411,68916963058801972490772634),(1413,131947905556510),(1415,10551929453568162258970),(1416,3579082724901046706193),(1417,1892574),(1418,1121530463808970968),(1419,10551974491763392094230),(1420,1121527164602957993),(1426,86441553765684210439544854),(1428,1878069771875614780),(1431,27808651527870649867649046),(1432,157784281153568),(1437,1414234198319259674),(1438,999920078253678731),(1439,1288114715712815135),(1440,16644882661),(1441,4169432579004432777248),(1443,139104395952309),(1446,999917328870269063),(1447,1441205211435073561),(1450,1139536064882999453),(1455,8781695141206178586793),(1457,34155991763778151293124625),(1459,8191327264457341984921),(1463,37783211944482009621430304),(1465,3579082729848245288992),(1466,10551929453568162258958),(1467,990912328639144075),(1469,1071983720075436198),(1471,1135043461982617789),(1473,8523395679932774531207),(1475,29319845686869884500394006),(1476,139104395927753),(1481,846779546028187787),(1486,138554573168861),(1489,16644882510),(1490,71939646596776408078729384),(1491,1139544862318362829),(1492,9187519002281500024982),(1493,1026941125792456904),(1494,1121521666105204940),(1498,1441220604597854240),(1500,11806479192865622065184),(1504,1071982620563685550),(1505,1026942225639629000),(1508,842273747780214938),(1510,139104932995241),(1519,12987052816778589241376),(1525,626472924403076050965243756749),(1526,76472970648196653763477643),(1530,57128644878783260614418486),(1535,309514329630138468605683433504),(1537,14020088505352482938909),(1538,102265051635847),(1539,9335079425928473149594),(1541,1441220604597805088),(1544,1441187618846318624),(1545,122105197422654854925770786),(1546,102816485294234),(1547,100067639099446),(1548,37782510941182860168790047),(1551,8892272008013733568687),(1552,103366643802266),(1554,9298240007911865663622),(1555,999920078253801619),(1557,29319845736440270149992480),(1560,29319698112943136232964110),(1561,100059182276633),(1562,1080963972637270070),(1568,103366643810479),(1569,106115087147062),(1570,10551947455322220896270),(1572,117659825143863),(1575,69823878784448976383066262),(1576,98416425255046),(1578,8486502191235264069775),(1579,8486502191235264069766),(1584,8781438389294415822982),(1586,1818799),(1587,8523422700980582056135),(1591,136349106462736),(1594,9187564047075276095689),(1595,131956832125040),(1597,126456723587136),(1598,15436529742),(1599,15436529760),(1601,131956831862896),(1602,34155733468823776722681870),(1603,968374537145409671),(1604,15436791838),(1605,15436791990),(1608,102265051004955),(1609,14362083383),(1610,12987070831177165439005),(1611,119861130215514),(1613,15436529694),(1614,12322934001327489499150),(1615,15435751502),(1616,1135039063466459306),(1617,105557411618831),(1619,136351522816120),(1622,12080971806),(1623,105565197238336),(1624,824256600088977543),(1628,8781690634858845749382),(1631,136349643333656),(1633,995415378779332754),(1635,136354878406714),(1639,1134986279256858705),(1640,1017933375103950986),(1641,127558852591782),(1646,1071983720276967638),(1649,8523413698176957669511),(1650,100059182391311),(1652,999920078253432971),(1654,12987016787981905813536),(1657,1121528814205984944),(1658,132506990543024),(1662,1085492868750647441),(1663,8191345281055680061597),(1665,1139544860908757149),(1666,16108036313),(1672,15503081502),(1673,1490974),(1674,136355549462640),(1678,15503966383),(1679,139102986543292),(1680,7121262966551994310710),(1682,12987016787981637378080),(1683,12953264182),(1684,702640713217220636),(1689,126456052252696),(1690,15973785818),(1692,132507124932784),(1697,1071986468854382766),(1698,8855401009271242760281),(1702,8892402627797902033067),(1705,15235186856),(1707,125356406538407),(1714,1012654900665982928595003260938),(1717,999919527893885067),(1718,1085463728873414798),(1719,842269348726972551),(1728,999917878961627271),(1729,5756032712776511356943),(1733,16643940382),(1734,16711966903),(1736,98967322034200),(1740,119859653066785),(1747,136354878668890),(1749,12080971872),(1755,126455918166118),(1759,279803768724178316658479456278),(1760,12322780866295170981919),(1762,6442835983),(1763,11806425149670160719904),(1766,136901345599627),(1771,136901278507086),(1781,1004403333962997902),(1784,12765561280206010277919),(1787,1288112508703596570),(1789,1134992874514653262),(1792,14020088509750865256508),(1796,1022435325195247754),(1798,9298275989428407902297),(1799,950361788171845811),(1802,309514329630138465305336471574),(1803,3579082725450198679584),(1806,1445740694684819470),(1807,1292568831210020889),(1809,1139547611097522352),(1810,11584825526706189361181),(1813,136355548913776),(1817,131956831314032),(1818,1121513967241822294),(1819,136903560454230),(1820,2434136767347830231678982132613144),(1823,16980476085),(1825,12322861933837510909966),(1826,1071980969685639307),(1827,12322825909438941618190),(1828,747787723374966377226004979726),(1829,8412557571359268733078),(1835,71939609689777463925047464),(1838,702630267856855070),(1839,9187527987483609186358),(1844,9187564047073396727953),(1845,100065759387672),(1846,10551893420373096783894),(1847,86441406191725022686732313),(1848,8781474434036165386382),(1849,16644874355),(1855,8892357563211104788625),(1856,1139547061072363632),(1859,15369650290),(1863,1062974871351754920),(1868,9298140877039728304144),(1871,9298239962829606625341),(1872,8855419025868774957083),(1874,34155733486838174628306976),(1875,126456052187152),(1887,2398342459554523226126),(1888,15827815375332908326944),(1889,1121498572064768054),(1892,1950120765420855328),(1896,5132014178744612506526785484234889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212a03acc330efd 0x349c41d40cf8be6 0xc0203ac0750c22 0xa54236424f8596) (w 0xade00a883a8503 0xb3603a8bb51075 0x18e131857f00c5 0x11d2147c2f1051d)) (q (w 0x1f1438c430189fe 0x146338204861f 0xf8e2fe8074840b 0x33a1f3c83305be) (w 0x2582067c849043e 0x13ac067821f851a 0x33e428884909ce 0xe5c32f80d30bb5))) (q (q (w 0x39fc05b428d8aee 0xfec1fe884d0eb2 0x14cc4b044319092 0x15c42cf84a70756) (w 0x169c08880310a7a 0x212414684c702aa 0xeae212802108fa 0xeac4298b011929)) (q (w 0x131c3d1812f0f8e 0x11f4079807519fe 0x211423f84250042 0xeae424828d0a7a) (w 0x2eb42e18d6b0fd1 0xacc2128021153a 0xace424828d072e 0x2d405b8d21037d)))) (q (q (q (w 0x20423e8029079a 0x1d40c4818b01e6 0x141c382890f0f8e 0xf942e1840f08fe) (w 0x55427e85a707ba 0x136c159812f02a2 0x15f4212802100ea 0x14ac2678849051a)) (q (w 0x29b43438df6816f 0x2dc28384eb0e22 0x1f1c2e1847f108a 0x8403a81550b4e) (w 0x133c424828d084a 0xacc06784da816f 0x2da067c4250a56 0x2a1a05bc0cf025e))) (q (q (w 0x20fc42283db0862 0x11fc2b8894106f6 0x8ec2e183850052 0xec40aa837d0b4e) (w 0x2dc2b984c70756 0x1d41cb857d051a 0xa621280211092 0x2de1dd8bad12c1)) (q (w 0x84424847d0712 0x33e2e18573084a 0x15cc424822d016d 0x33c01985c314d6) (w 0x2eaa019c021084a 0x1b5c23683a1089a 0x1fa406880d708fa 0x15cc263806f0066))))) (q (q (q (q (w 0xce21280211092 0x2dbc18685cd0501 0x214c03a88390666 0xf346b7881c816f) (w 0x1d41be812719ca 0x2e1c41687c7107e 0x5540e787c714d6 0x29c09780b70ada)) (q (w 0x13a44e38bc30f46 0x133c01484250042 0x3494388864d07f6 0x20fc4248033108a) (w 0x87a067c07508fe 0x33c24d884906de 0x2dc3d140cf909a 0x3cc53684ed09d6))) (q (q (w 0x8409787c70312 0x1c443268687084a 0x1d442488450a0e 0x2de01984cf08fe) (w 0x13bc3be82cd10a5 0x2b0c58887a30eb2 0xec43e384cf00ea 0x14a42ed848f01e6)) (q (w 0x1b1c4858839016e 0x211428387110d0e 0x133c23f80751092 0x33c2c8883f0066) (w 0x1d643be82b6816f 0x624588818d00b2 0x176c49580f30efe 0xec425e83d70a52)))) (q (q (q (w 0x242c41e87e7108e 0x1c4433b86870d8e 0x1d442488450a0e 0x20fc01984cf08fe) (w 0x6fe06785910f8e 0x1d6467286cb1039 0x5740c5823b14d6 0x15b456a812f039e)) (q (w 0x2dc3e381bf014e 0x8441f80cf0b22 0x1c443438029084a 0x11fc03a88450a0e) (w 0x211205bc033099e 0x300c42987a10146 0x19fc48789c90e0a 0x1e8c2bc8ac30afe))) (q (q (w 0x1ac403888390f8e 0x12f406887e91ad6 0x170c01984cf00ea 0x203c41f86d701e6) (w 0x2dc01482f106da 0x1d0a051c4250042 0xfdc04a80910c8a 0x1c141f683f30a0e)) (q (w 0x33e341890f0dce 0x141c676848d048d 0x6fe382873f0a12 0x24244b08c751099) (w 0x13bc42981bf13de 0x97441c8ac30f46 0x211c0678e6d103a 0x133c03a883d0fce)))))) (q (q (q (q (q (w 0xdb4079837d0066 0xbc41c6838f107e 0x2fc2b583b10a7a 0x73c3e3810d0efe) (w 0x314423685cd0052 0x1b5c051848f077e 0x109405b85c30042 0x36fc4224029908a)) (q (w 0x1664426881d0f8e 0x3cc41f80290b22 0xcc26780b70dae 0xdea014c0750042) (w 0x1c042c3839b061e 0x2e244c7403385e2 0x28e2c385d908e6 0x17ec0b98bad0481))) (q (q (w 0x165c49c40b79092 0x13cc1dd858b19d2 0x214c05b80a11002 0x2002067c1a909fe) (w 0xfec426858d15d6 0x20fc1fa80b7108a 0x1bd20dfc85302e6 0x1c44343883f115e)) (q (w 0x33c42181bf0a16 0x211403a847f1072 0xd2468f40cf903a 0x28427980cf037f) (w 0xfc2067c0b710a6 0x23435289ef1c92 0x142c3ac87110e0a 0x98c57583f5081a)))) (q (q (q (w 0x164c0c98589107e 0x1d423f884d1cbe 0x5cc40e80b7108a 0x341210fc8010bf2) (w 0x8a4060425d8b3a 0x339429a81e904a6 0x1c443528597103a 0xfc2060c0751a4a)) (q (w 0x974060837d19ca 0xfec400881d016e 0x2114692870513de 0x30623f8075043e) (w 0x2ac405a896f0a69 0x9544b780bc8503 0x204093837d0a6a 0x3b2441d41278502))) (q (q (w 0x1ec12e8127037a 0x1d4692871106de 0x1964108412788fe 0xe742c0805700ee) (w 0x23405680af1c86 0x1d645b1826d15d2 0x27bc51380c1024e 0x1c1438586a50cce)) (q (w 0x11fc1fd8d250e22 0x2114050816100ea 0x33c40e80b70786 0x17ec120849f0c0e) (w 0x20042cb821f02e6 0xe1c3984057907e 0x6f41a08759107e 0x8043fe408d908a))))) (q (q (q (q (w 0x3ac5c98cd11842 0x30642180751002 0x30442984f3037d 0x2114050847f09fe) (w 0x64a060c057016e 0x30463240cf850a 0x11fc252808d0382 0x2dc1ba836f0142)) (q (w 0x23609e87c700ae 0x1d6439880eb070d 0x304429883f1086 0x6a424f817109fe) (w 0x284424807508fe 0x943e38057108a 0x4f42ac4025811a 0xc32012c025016e))) (q (q (w 0x1bcc2dd810714b6 0x267c388864d0966 0x34943858a270e0a 0x18c459d8578811b) (w 0x214c04683b10b16 0x211c26784d50722 0x1c443268839107a 0x8ba046c0751a4a)) (q (w 0x16ec1868311047e 0x190c34c808d1be2 0x3d4326899f0c72 0x349456887110e0a) (w 0x244067884d07f6 0x1f9c41f83cd012a 0x166c0a38075107a 0x6a424f877f1002)))) (q (q (q (w 0x9243e380251072 0x15c23f8845016e 0x214c36e8c34811b 0x243c1fa87050cae) (w 0x20040468957157e 0x211403a847f028e 0x9441c87c7016e 0x6a427f8d1c804b)) (q (w 0x94421880100ae 0x6b4284402582e6 0x15e46d8775199e 0xba2046c51919b9) (w 0x28613f8b15059e 0xbb41718d8d1cad 0x260446f408d811a 0x30604b87d8816f))) (q (q (w 0x78c28c85971749 0x30420440cf8a36 0x146447c80a90b2e 0x13bc1a940c18a3a) (w 0x1714624884881d7 0x78c28c81e50b8e 0x13fc38741278a3e 0x49c2c88e730c6e)) (q (w 0x4f42fe8848827b 0x164454a4127824e 0x49c28e83770a32 0x3a1a093c5191782) (w 0x4f60f286a71c1e 0x16542d48c1f1a71 0x147428d837706e6 0x156a093c591024e))))))) (q (q (q (q (q (q (w 0x27341a984ef0e12 0x147c28c81e50c56 0x26da0b0c51d06f2 0x3ae0f289cd01d6) (w 0x33b20b8c1170559 0x3ac69a4193899e 0x228c1f38ea481d7 0x17c442488eb05de)) (q (w 0x7940f18caf0bfa 0x133c09388e311a2 0x16644db81610152 0x2dc42440eb81d6) (w 0x231205bc5fd0bf2 0x127c2e2878f0eee 0x2d041fd87450e1e 0x4f46a185971146))) (q (q (w 0x147428f83730a32 0x3ac40d886311a2 0x78c65780a904d6 0x58609388e303ca) (w 0x228c36281b51d81 0xbbc23f835b0f1e 0x17c442488eb0946 0x2a413581610bfa)) (q (w 0x238c468851b06f2 0x3ac40d832b024e 0x218c0f281e3195e 0x146c28c80b681d7) (w 0x22d42e28a94816f 0x4f44c08db70bfe 0x7940758599016e 0xddc28f81e30a32)))) (q (q (q (w 0x30205bc51d0a36 0x17e446f88a307f6 0x234428f85190b8e 0x78c657826b016e) (w 0x30609388e303ca 0x212430080cf11bd 0x146447c80a90182 0x23aa05bc0b70a3a)) (q (w 0x14642fe85f70ace 0x2dc16f88490a3e 0x3062a08802816f 0x196032806f02f5) (w 0x5ea037c1b90ac9 0x19435140cf8376 0x40c43c40eb8322 0x20e470a8852824f))) (q (q (w 0x1f1c03a88451086 0x58616f8800827b 0x13b40d6c433004d 0x2dc1bd41b986ea) (w 0x6fe05b89408377 0x271a0e0c0b71255 0x2dc56241e3816e 0x3e05b800e83cb)) (q (w 0x22006c0b70019 0x2dc56b4009816e 0x84605b8bac8403 0x242a10fc0b70aad) (w 0x2dc2744255816e 0xa0605b84a084bb 0x2d52156c0b70add 0x2dc39c42b3816e))))) (q (q (q (q (w 0xb3605b8a4e856f 0x29b2167c0b7189d 0x2dc2ed430f816e 0xd6e05b8e4a86a7) (w 0x301a1b6c0b71d1d 0x2dc3274373816e 0xde605b89fe86ef 0x2c1a1bdc0b71235)) (q (w 0x2dc5f64387816e 0xe6e05b865a871f 0x33f21cec0b70cd1 0x2dc11343a1816e) (w 0x16e05b805a844f 0x355a1d5c0b70869 0x2dc43443c3816e 0xbde05b82f687af))) (q (q (w 0x1aba1edc0b708b1 0x2dc07843e5816e 0x33605b80cc81e3 0xea2174c0b705d1) (w 0x2dc19a43a9816e 0x86605b8218866b 0x95a144c0b70511 0x2dc0614257816e)) (q (w 0xe2e05b838a8187 0x3b4213ec0b704f9 0x2dc0f343e7816e 0x81605b820483cf) (w 0xca146c0b70519 0x2dc0514033816e 0x28605b80a08147 0x17f430180211111)))) (q (q (q (w 0x280c6a68404816f 0x34721f6c5930a9a 0x180c44440b7816e 0xdac1b482a8880b) (w 0x6ec22783a88553 0xbc428b87010b8a 0xdac1b483088753 0xdae30088908613)) (q (w 0x21bc3e681a51119 0xe240fd822c8813 0xf6411c81cb06f2 0x14c4296834d0376) (w 0x180c44b88890b1e 0x17f41b582f10bee 0x18042cb889083f7 0xbc414641fb83f6))) (q (q (w 0x27d4154888b06d7 0xda41b38dc10dca 0x49c2fe87cd10ae 0x1014169882303f6) (w 0x242444641fb910e 0xf0c2b144058dce 0x8d430d85dd0442 0x886178859b051e)) (q (w 0x7ec30080b71121 0x6ec21186ac816f 0xefc35d820316f6 0xbb430a80930776) (w 0x22442cb82f1092a 0x22242fa85ff112e 0x24a0fdc0b7107a 0x125417686bb077e)))))) (q (q (q (q (q (w 0x844bf859705e2 0x2dc41e84250a1a 0x215c58b87a8851f 0x3cc2da86b10f9a) (w 0x844468c570d76 0x2dc41e862d084a 0x1e140da86f2881b 0xd9c2e1840f08fe)) (q (w 0x20f416f886f06d2 0x224c0fd888d016e 0x1a1c20681fa836b 0xda444689090dd6) (w 0xa3c0da83671126 0xefc30f41b583f6 0xbc424a86bb00e2 0x225c2f9889112fe))) (q (q (w 0x8405b883d036a 0x6d644381fb084a 0x1fcc04b8d6d1045 0x4bc033815d0ebe) (w 0x6940da836906ce 0x20f416f886f0f9a 0x123a0fdc88d016e 0x221c03881fb077e)) (q (w 0x33a45bb812480e3 0x840058071099e 0x17cc44b4071884a 0x57c1dd88910422) (w 0x7ee2b981b50752 0x141418784ed02ad 0x1aec535811706a6 0x109401080b7107a)))) (q (q (q (w 0x18b2038c1fb00e2 0x20f4038849505e2 0x2aec0da4071816e 0x1e1407d88ba83f7) (w 0xda41b3882300a2 0x17fc448428f910e 0xea417889828753 0x21bc0d281fb051e)) (q (w 0x223405b883d05be 0x1c444487cd036a 0x1c42fa8888836b 0x1c40da889680e3) (w 0x6d617682e880e3 0x2dc41e81fb85c6 0x2b8415282b6851f 0x16ac05b883d05e2))) (q (q (w 0x3c2147c2f1051e 0x20f4178828f0bda 0x3c62c98071016e 0x3c444885ff1111) (w 0x7ac5d3821081e3 0x3c2147c02708e6 0x17cc44840f18606 0xc8c09786888607)) (q (w 0xb8c17683c28753 0x22ea206c0b7107a 0xb7407987cd0812 0xe42cc8823081a) (w 0xb7c1b483670c6a 0x102605b883d055e 0x102431b42e785ce 0x103617888908813))))) (q (q (q (q (w 0x102403882e70a01 0x16ac2f9840c85cf 0x225c05b883d055e 0x22ec411440985ce) (w 0x1f341a4813f04ae 0x45c08a82230d76 0x20f41b483670226 0x4fe0798409016e)) (q (w 0x4fc15a82f112a9 0x1c405b883d110e 0x17bc1e1413f85ce 0x141410b840905e2) (w 0xc0c05b883d027e 0x1bea09fc2e7112e 0xda41b382a9080a 0x4fc42b80711116))) (q (q (w 0x1f340788893110e 0x3c61948e2480e3 0x4fe03885f91121 0x7961dd81e5098d) (w 0x2ea41c3825d077e 0x9ac217889284af 0x17ec37589211112 0x1c41b483671b82)) (q (w 0xb7c43787cd034a 0x221c05b883d111a 0x224c71188988553 0x27d4131826b0612) (w 0x1bac37288971242 0xda41b38dc10be2 0x21bc3e681a500e2 0x20f409f888d05be)))) (q (q (q (w 0x221c154888b016e 0xd84378818c8553 0x1d7a173c6c70d0e 0x22c04088930d96) (w 0x1bac44383f31212 0x1f34446836906ce 0x166c05b883d03fe 0xc0e09f82a91046)) (q (w 0x204184ca2b04bd 0x1b1c43787cd034a 0x4fc0ff859b0606 0xb7c44682a91046) (w 0xada194c0b7107a 0x3cc4e282c305da 0x17c444b8329031a 0x21bc3e681a500e2))) (q (q (w 0x2dc41e888d05be 0x1a1c09f82a91046 0x17f40b740718606 0x20ec2fc805e816f) (w 0x17e06380b70042 0x2de04881450315 0x31e03880f51ac9 0x2040f78c150431)) (q (w 0x5be1d085ae827f 0x14020f7c2ed0011 0x38244aa42a98042 0x16f40fb82f10a0a) (w 0x622181c1ef0012 0x67407983299662 0x1954177877b13b2 0x52409786d10fe2)))))))) (q (q (q (q (q (q (q (w 0xd1418182df029a 0x5342e481af0646 0xc0e491818a835f 0xc0a1b3c02b10cd) (w 0x251412c808104c6 0x7fc12480d5046a 0x67c46d40d58b32 0x67470f89b4846b)) (q (w 0x1324613815684b3 0x1b4463086b482af 0x3a21b4c0810fee 0x111c18740e98842) (w 0x15442df43f389ea 0x8d611a87e2880b 0x159a204c8070559 0x8b410184090c1e))) (q (q (w 0x2e0c1c4822b0a4e 0x8ae1788021000a 0xad2204c0211625 0x17ec301884d05e2) (w 0xad643384a91172 0x18ea0f7c2e303dd 0xffa144c28908a6 0x23c52e4315862a)) (q (w 0x23e27f868509fe 0x724215831508c5 0xbc415c841b0ac6 0x121455f41c98c6a) (w 0x6218ac8f51446 0x27bc343870517be 0xdfc18a40198dd6 0xbc40f881c8862b)))) (q (q (q (w 0x7c602884ff0896 0x13fc1bfc5fb14b9 0xc641b641f183e2 0x167427f8e81168e) (w 0x642678abd062a 0xf4409a83fd02ba 0x21ac3f087bd0ee6 0x1440ca84ff14ba)) (q (w 0x29742fa81f1011e 0x6627f878109fe 0x1a1c58782ef107d 0x11fc25c8dfa82bb) (w 0x174a0f8c50b0a12 0x110c15e82ef0ba2 0x15c39683330c42 0x120428184b90d9a))) (q (q (w 0x1fd4450860708fe 0x1c43b084070806 0x12e45f5828080af 0x325428388ad099e) (w 0x18d40f883f500ae 0x13c6eb40578f56 0x142464f847f1bf6 0x1d2402b85eb0a16)) (q (w 0x2164648815d0e22 0x65427f8a5d0f9e 0x7aa027c019011e 0x360c72e40578bf6) (w 0xfc40aec7bb09c6 0x11fc267805708b6 0x6542f5850b0a12 0x391c28540578dd6))))) (q (q (q (q (w 0x7c60ae87b50dd6 0x11cc0f58ba70501 0x65426781f10bf6 0x23c00c804f00ae) (w 0x4202bc4ff14ba 0x461fe82fd05ea 0x23c0ca80570a12 0xf3202bc04f0032)) (q (w 0x4d44598b0f05de 0xff43ad875103e3 0x9e428542819a52 0x1e943ce818b0286) (w 0x138c72e84df0f66 0xa04284815d06c6 0x23c0ca84ff14ba 0x15c343804f0032))) (q (q (w 0x194c021415d80e2 0x2b4055863d0426 0xf4c0628143020a 0x13940458af309ee) (w 0x1ecc3d2879d0e9e 0x13c08e84a90f36 0x186402b86670d0e 0x1204241850902ba)) (q (w 0x297404781950a16 0x2102021c07109fe 0x40404887530ed2 0x2c5c4598af3020a) (w 0x2b72062c071026a 0x1d6c3f584bb0116 0x31603880c510c2 0x191c16f826f0f95)))) (q (q (q (w 0x1f0414e82990f8e 0x8f411741018fae 0x2ac01e81010616 0x5940b38645015a) (w 0x14412481390276 0x1f043e484cf03d6 0xc4201ec0710d36 0x404323830d047e)) (q (w 0x32b2080c7d70f82 0x1fb2080c101041a 0x6ac0b587cb14b2 0xf41968101015a) (w 0x1f2426781eb05ea 0xa7c198830c807b 0x21404386450272 0x1d4425d869b007a))) (q (q (w 0x3143e487c10fae 0x133c0f5804309c2 0x2974285850908fe 0x144124819509fe) (w 0x1b1c0278019011e 0x15c32686670d0e 0x23c008807102ba 0x1d3a008c04f0032)) (q (w 0xf63ad875103e2 0x22c5ba88b31d85 0x13fc17789c08087 0x1a1c01e804f0086) (w 0x65400c80110e22 0x1e8a021c4ff14ba 0x1e6c0458b7505de 0x1c44343803d0086)))))) (q (q (q (q (q (w 0x297400c804f0022 0xba2008c19509fe 0x1041458019883a 0x4fc7388378807b) (w 0x18d404080970152 0xbb45e48db68087 0x51c09b88650f6e 0x200427f87db118e)) (q (w 0x13e097807f0542 0x169c1cb84951321 0xe24116405788de 0x162c2888204810b) (w 0x165c11083af05e2 0x8ac0188084810f 0x178432b88fc8063 0x243c19187051a2a))) (q (q (w 0x21343c98a0d04b2 0x3452042c7dd034a 0x21fc23f8085093e 0x9c05488d51192) (w 0x23e155887e810b 0x89a056cb1318ad 0x3a062c84d05da 0x8e438182ed05c6)) (q (w 0x31642680c50203 0x312082c5fd0041 0x2b605680210bfa 0xbb4171852f05b9) (w 0x38cc4268203022e 0x38ca062c0210bfa 0x7bc64141399626 0x4e606281390062)))) (q (q (q (w 0x8e42cb82f11941 0x19fc2db8b288277 0x1b8c0c587331d3e 0xc8209fc8fd025e) (w 0x23f426a813f05ae 0xc7c1768372827f 0xbb4171800c82bb 0x1ccc20a80ad0466)) (q (w 0x57409786e3129a 0x23544268101027e 0x31408280471192 0x2a43ee802109fe) (w 0x54c0aa8702815b 0x268c71582e4818b 0x17342dc846c820b 0x23f4221833316de))) (q (q (w 0xeec0ab82cd099e 0x11dc549847f0422 0x203400584ff020a 0x36406b80d111c2) (w 0x23540cc815310ce 0x1c43ee814b0f72 0x31dc2fd82e4820b 0x1252082c1051172)) (q (w 0x8cc167413f85e2 0x17ec0a9c8b9084e 0x414005884d027e 0x17f41b588b8827f) (w 0x4fe09f82d30c06 0x31dc6418e330735 0x4fe09f8157820a 0x17f42fd81531099))))) (q (q (q (q (w 0x4160ab81050016 0x414237842b0dbd 0x4fc0ab800b000e 0x4fe086830e820b) (w 0x219a0a9c3370c6d 0x1c191832b0a96 0x23f474f82df10fe 0x298a0abc2df10fe)) (q (w 0x102400d415d85de 0x2354003815d0042 0x71c186415d85de 0x2b1c38884390c9a) (w 0x55c26a86571316 0x54c433841311fa 0x41446480bf0c0e 0x21fc0d282b105a6))) (q (q (w 0x10a446a87dd05be 0x55e010856908fe 0x55c2ae85750035 0x8421481150ad2) (w 0x55e0ae88d5000e 0x23f45318d8d0b59 0x181448787050cae 0x1e4c0ab88b91102)) (q (w 0xac443f81a502ba 0x1f7408288c905be 0x180c45c415791aa 0x34520aec157109a) (w 0x43423b416582ae 0x27d41e284b082cf 0x2cbc5c3867f0dde 0x123424884d50312)))) (q (q (q (w 0x104c3c988fd033e 0x11dc07980d3021a 0x232447080bf08fe 0x8422b88d50fba) (w 0x594082815d0852 0xd3c2a2887e817f 0x133c47e85e10646 0x1ee438285070cae)) (q (w 0x3e40c48a9b121e 0x127c0b340d3833e 0x59405f80d30f26 0x21340ae80210852) (w 0x1f7408288c902ae 0x10a406e40bf91aa 0x55e038864281a7 0x1b320aec0710c89))) (q (q (w 0x1c44e5416580e2 0x656038868a82d7 0xb020ccc0710c71 0x1c42c241ab80e2) (w 0x7c60388246838f 0x7a102c0710e85 0x1c400a401f80e2 0x8360388e38802b)) (q (w 0xe420c3c071030d 0x1c41b8421380e2 0x25345b9887e80e3 0x89e19183490686) (w 0x8ae18382b518ed 0x89c2f084a9004e 0x1f72113c4a911fa 0x73c31f84dd167e))))))) (q (q (q (q (q (q (w 0xbc4641860d0272 0x12bc1d48e008273 0x132c2e384150b9a 0xec429b422d89aa) (w 0x15fc11c83ae845f 0xec42cb8e44847b 0x173411e861c847f 0x8fc615841508c6)) (q (w 0x8b464180310e06 0x1a1c26a8139069a 0x2724382899f0e22 0x8ac11386570e0e) (w 0x89e1108c828273 0x320a09cc1390056 0xbe421e422b85be 0xbc4641422d85e6))) (q (q (w 0x6de01081b707fe 0x1b8c0db81010cd5 0x4020dbc021160a 0xd44ec4101822e) (w 0x100416e847b00da 0x8415784290202 0x1ee435f8aac806b 0xc8c09781af052e)) (q (w 0x135401a85c90cd6 0xabc01381eb11fa 0x8b442d847f10fe 0x320a01ac4a91a8a) (w 0xd66a280350812 0x2cc2080c1af0cd5 0x45c1118e6d0646 0x7dc10441af81e6)))) (q (q (q (w 0x6bc16e847b14f2 0xabc43f80a9033a 0x229c64182df0056 0x10020fbc0210fba) (w 0x6be0d7835d1c3a 0xb7c09d8239010d 0x8265718ea0810f 0x11bc0688105017e)) (q (w 0x320c3ee80870e06 0x3141a940d185be 0x2fc0978208818b 0x8aa104c70308de) (w 0x3440628209010e 0xc464140878fba 0x622043c08705be 0x19dc00a869d00b2))) (q (q (w 0x141c38886c70d0e 0x444267884d0f26 0xd4c26380f3022e 0x1094010880d11c2) (w 0x560d285c308fe 0x1c1409181690a0d 0x189c340890f0cea 0x1660d280f90a8a)) (q (w 0x316157811705b9 0x2c0c47e83bb0599 0x1643c985b30382 0x5409781510f72) (w 0x11fc46a808710fe 0x29ac062884d0b86 0x563ee8021084a 0x8400a8d6b0e05))))) (q (q (q (q (w 0xe3200ac105084a 0x166010847b0812 0x1e4c4d182ef1905 0x11ec02c838303ee) (w 0xe5464140598042 0x8423d80590062 0x4e420489a280b3 0x54464805908fe)) (q (w 0x166043808f11aa 0x229c00a80870109 0x8bc2564085844e 0x8340d584370afe) (w 0x1c1438b850907f2 0x19fc48789f51392 0x238408e87dd1cda 0x31626a80f308ae))) (q (q (w 0x4640db8ea1017d 0x23f406280350fba 0x229c303802703d6 0xc446a808f0272) (w 0x2a40428d151906 0x23240438059044e 0x6740d74015802a 0x1e4c3ee80470646)) (q (w 0x45c08982230152 0x16445380150056 0x49a00ac08710fe 0x8433d402b85a6) (w 0x11e27f86d6806b 0x330a02cc1a30625 0x8407f4085835a 0x23e2cd82b8810f)))) (q (q (q (w 0x24bc28484d30409 0x1d9c04487d4817f 0x17f441d408990ee 0x20041468c8a818b) (w 0x3fe2ff8a5c81a3 0xf02091c2e305d1 0x23445f412789fe 0x26e427f8635024e)) (q (w 0x1094263412789fe 0x26a40a586608273 0xd4c0938067169a 0x1143954067884a) (w 0x52c3ba85731352 0x236c33081a304ba 0xd4c0238a930382 0x1f8c0c8842500ce))) (q (q (w 0x11e01082350f32 0x236c0d282f71109 0x8d43cc89a90fc6 0x2dfc06b846c80cf) (w 0x9c0738183019e 0x6943ba888500f6 0x127c46d86610346 0x10a454984770376)) (q (w 0x86c3f1819100ce 0x11c01082350f32 0x842f889028043 0x67c442879905f6) (w 0x863f188db034a 0x1494291832504a1 0x23da023c71f0b4a 0x16f448185f305e2)))))) (q (q (q (q (q (w 0x19e183839910da 0x1bb404180910815 0x134c10981950332 0xbc42d5408389a2) (w 0x35e17885d6819f 0x5a63f181a51109 0x2c5417e85e705d1 0x24e6a98092833b)) (q (w 0x255a0d1c3fb0575 0x2bea0d5c4d51336 0xb8c3f041ad846e 0x13fc15486f50be2) (w 0xaa41768d8a835f 0x6bc65686f509fe 0x1f820d7c4ff0552 0x1bd42f881b78f5a))) (q (q (w 0x8dc161817483ef 0x18720bac27b03fe 0x150c3194209931a 0x20fa113c4ff0552) (w 0x13fc15482270bfa 0x8ae0a08198844f 0x36da116c6351cd1 0xf601e822d042a)) (q (w 0x8be653828b0cdd 0x17e401e82a1168e 0xf627f82a90be2 0x23dc481822d0245) (w 0xaa42f885f9007a 0x85421e403d89fe 0x17c447d88fd05da 0x6210ac4ff0552)))) (q (q (q (w 0x3a643b6801985da 0x133c10a803d18de 0xaa42fc85070cae 0x20c197421589fe) (w 0x62c0c4809501ea 0x17e4404804f0107 0x135401e422d87f2 0x254197403d899e)) (q (w 0x8de09b8c45046b 0x4bc0a38bc910d5 0x8d611a818a847b 0x1ef411a823d045d) (w 0x20543b9803d046e 0x17c411381af03f6 0x2b201ec4ff0552 0x2b60a382db06ce))) (q (q (w 0x23ec0d782df00be 0x8be27f82a90be2 0x203411783f90105 0x1a1c4cf822d007a) (w 0xfe410a87110e0a 0x6bc27f82a907ea 0x13fc056403d844e 0x86412f4083835e)) (q (w 0x3cc05481ff068e 0x2afc0c48081012e 0x142c38886870c6a 0x1dbc7198083015b) (w 0x17c411381af11f6 0xb7c02f84ff0552 0x24c2a68b5e8107 0xfc41f7837d0762))))) (q (q (q (q (w 0x7ec11e886b0086 0x51c09782270c6a 0x2f240da4043835e 0x13c0218c6f0eb6) (w 0x17e40d7812f028e 0x10e27f82a90be2 0x17e463781230ed9 0x112c171839c8247)) (q (w 0x2a46f58123015a 0x10c55f8081012e 0x13fc1548227035e 0x48e285870513de) (w 0xec43fd80f110c9 0x12bc25880a90b76 0x1edc37484d7012e 0x6d62fc8493009e))) (q (q (w 0x11ac17182ed06b5 0x2b409b81e10f7a 0x1c144cf81b50be2 0x142c38886870c9a) (w 0x6bc11382df00be 0x31ba10ac4ff0552 0x48c0da821503f6 0x1a1c326899f0106)) (q (w 0xf428587110e0a 0x89c0d784ff0552 0x294201ec2df00be 0xfac05480d501e2) (w 0x12bc25880970b76 0x135c09b8c45015a 0x1c44326868707f6 0x20e6928705133e)))) (q (q (q (w 0xa8c06ac2ed06f1 0x4bc0f0831d063e 0x1d3c1ae80ad0646 0x1c4436383fb0f7a) (w 0x89466940f19a4a 0x48e5e4835b03f2 0xe04083857f0ba9 0x1fac43580c70db6)) (q (w 0x3dc1d8837d0246 0x63464283f101e6 0x17c42fc863508ae 0x27bc1fd84ff0552) (w 0x2dc3858a270e0a 0x89c69287110d0e 0x41e0d78147025e 0x61405481ff05cd))) (q (q (w 0x18d40568107012e 0xfec16f805f035e 0x2b61138d250e22 0x1d6c5e480d5063d) (w 0xc8c637812f028e 0x20c07880ad06ba 0x13fc15481af0be2 0x1c4436382df00be)) (q (w 0x2822041c2271a4a 0x2a41a38deb06f2 0x624040809701e6 0xfec0d78083157e) (w 0x89c69287110d0e 0x2b61718db68107 0x20404b80a91bd6 0x20c225804f157e))))))))) (q (q (q (q (q (q (q (q (w 0x89c0d7803d07f6 0xf627f82a90bf2 0xd1c50385490609 0x9d405483670e82) (w 0x3cc1be836104d2 0x1b1c4f7805907e2 0x13c38887050956 0x1cc42858c31028e)) (q (w 0x6bc01e83fd0116 0xaa42fc811d044e 0xf616f805f09fe 0xe2447687411aa5) (w 0xd1c12f8069013e 0x3cc054836703fe 0x255c1318269009e 0x1a1c08f8af30336))) (q (q (w 0x13fc15485f90c6a 0x22c05282df00be 0x1da02cc1af044e 0x198c05780ab04de) (w 0x2bcc1c086830076 0x5ac255865d0d1e 0x1c5c28480bf076a 0x1bac3888e4307e2)) (q (w 0xee1fe808b12be 0xec08f827500b1 0x6bc22b83fd0116 0x13fc15485f9044e) (w 0x124424682df00be 0x74c19e403b807a 0x134c10280710d72 0x5aa02cc0f709aa)))) (q (q (q (w 0xfbc1c083b30d1e 0x142438289ef07e2 0xd841ae827100b2 0x2dc4ab818d01ee) (w 0x124424686c70d0e 0x2b4a02cc3fb12be 0x9cc1388547038e 0x1c4c0c5890f12ca)) (q (w 0x14240ca84d50956 0x1c4439483ef0e2e 0x124424680590dd6 0x71c2d1405987f6) (w 0x622034c9210e52 0x151c0a085a50cfa 0x7440ea80c702ba 0x8140ca871300d2))) (q (q (w 0x124424684d509a6 0x16404a809107f6 0xcba034c3fb1c2e 0x1a0203bc5091342) (w 0x106414d80e10196 0x1c40cc86470312 0x1dc2698213040a 0x97c0ff8809009e)) (q (w 0x1a4131827304e2 0x25c04880950152 0x18d41fd80590102 0x16624885f10bf2) (w 0x124c478898711ed 0x1a40ff830880d3 0x27d435e84b30762 0x62420c867f121e))))) (q (q (q (q (w 0x24405480710332 0x134c26a8081012e 0x1c63f284910426 0xe0403881450455) (w 0x1c624882130d1e 0x281c11281750125 0x304411840778c6a 0x2a413282531826)) (q (w 0x1a4181826300ee 0xdf401183b10956 0x1b9c35e83f107de 0x634341890f0d42) (w 0x1c4000809501ee 0x17c02c85f90c6a 0xaa40d7822705be 0x59426a845709fe))) (q (q (w 0x124426982130d2e 0x2052000c03d091a 0x206440688090032 0x17e426784d50002) (w 0x17c01e80590be2 0xaa40d7822705be 0xf3a000c45709fe 0x10c3de82ed05c6)) (q (w 0x17c411a8237045e 0xf402c803b0922 0x6bc11382df00be 0x1a1c22b84ff0552) (w 0x1c144cf89ef0e22 0x205200cc0010a12 0x64406802383f6 0x17c01e80590be2)))) (q (q (q (w 0xaa40d7822705be 0x8d200cc45709fe 0x267c00c8809009e 0x142438887050d0e) (w 0x17e411381af0002 0xf424884ff0552 0x2dc06381888003 0xec40f880688033)) (q (w 0x272425784b10b6e 0x13c00c867f13ea 0xdda021c5f90c6a 0x7ec70685871c7e) (w 0xb8c39b404f823a 0x7c402788fb05da 0x27d44e484af0b6e 0xfd42f880190cfe))) (q (q (w 0x140c1fb82050086 0xb7c02f80590002 0xf4246849108ae 0x13fc15481af044e) (w 0xd8412982768087 0x13e0ec81d70462 0xce40ed82451311 0x272448786bd1816)) (q (w 0x482034c18d0cfe 0x302c0728069007e 0x1af434086750cda 0x13a01fc18d121e) (w 0xcf415f8121002e 0xfc1b0835d0486 0x243c33a86a10d7a 0x2540c686810d06)))))) (q (q (q (q (q (w 0x50409b80c702ba 0xec0218147028a 0x6bc16f805f00b2 0x140c22b84ff0552) (w 0x1a6c248848d02ca 0xfdc10286b90d52 0x601e82270002 0x440680231011)) (q (w 0xb7c02f803d00b2 0x17e411381af08ae 0x627f82a90be2 0x214c2bf84d50411) (w 0xcfc5e68cf307ea 0x2c540b185cd043a 0x55a00bc84d1cbe 0x24740ed809501ea))) (q (q (w 0x310441c8c1112ae 0x98c13982710646 0x252c1b0835d0152 0x1a1c05b85fd0fce) (w 0xfec28487110d8e 0x264c00c80be8047 0x1af43628147121e 0xc8c5fa835d1072)) (q (w 0xe0c0dd858b0c62 0x2a4410b85e30a6a 0x133c20e82ff0aa2 0x5c1fd87e7035e) (w 0x20040b9802506b2 0xaa42fc85fd0002 0x89c31a811d09fe 0x6bc01184d510a6)))) (q (q (q (w 0x941ac8017044e 0x17f4000880102e6 0x47427f82a90bf2 0xcec02f40178c6a) (w 0x17f40008173002e 0x1ffa000c4ff0552 0x233427f82e305da 0x17c42fe80011086)) (q (w 0x1b3a000c4ff0552 0xbb4007800d0012 0x17c417188e8802f 0xaa42fe8001108e) (w 0x17c4474801709fe 0xaa400085fd108e 0xbb46c8400189fe 0x4177801785c6))) (q (q (w 0x21d40a388548033 0xee00c844a8047 0xd1c17582b71389 0x32fc01d80510226) (w 0x427f82a90032 0xee2fe877e8033 0xec0b985fd05a9 0x6427f82a90002)) (q (w 0x662c481ba8003 0x17c446c82ed1505 0x13fc15485fd108a 0x772000c0010077) (w 0x36a01ec111008a 0x10e24f803f8be2 0x13e16f85fd1885 0xaa202cc5f701b5))))) (q (q (q (q (w 0xf8a02fc4ff0be2 0x17c06d806985de 0x427f82a9009e 0x17e16f8172809f) (w 0x20cc0d084ff0552 0x6027803b0002 0xeb201dc19f006d 0xec16f80750342)) (q (w 0x13e000873c8077 0x1c601d81910eb9 0x403882f90e79 0xbcc02740718076) (w 0xec03882871b56 0x165c1788ba48077 0x24dc01d81b2809f 0x1c62fb80748077))) (q (q (w 0x1de05d83e10165 0x2f4041c21d0011 0x241c28a348117 0x2d2048c07b0376) (w 0x64400080451b02 0xec419803b12c6 0x25601d88328127 0xf409680ef0121)) (q (w 0x2540888963008a 0x1a8c01d81910126 0x190446940918076 0xb8412781828127) (w 0x127c145800901da 0x1ec0c88045017a 0x2444b186a30382 0xa4404540958076)))) (q (q (q (w 0x64405a809d017a 0x22e4b186a300f6 0x22a04ec4090125 0x45a681b9012a) (w 0x64402280b5000e 0x258c35181c100f6 0xec41980910076 0x24601d89628117)) (q (w 0xec04880451065 0x98410e8378808b 0xf4041409184be 0x36042d981bb00ee) (w 0x114088812d01de 0x258c00086a31066 0x36a01ec1910076 0x24c022c49f0be6))) (q (q (w 0x17cc04940778712 0x1dc01e408381b6 0x11f203bc03b1066 0x401d88330222) (w 0x20cc022803c812b 0x10cc20440458076 0x1c02280930932 0x20cc01e8077012a)) (q (w 0x17c42b940078076 0x127c06d8255000e 0x20cc01e8499037e 0x1312003c03b0116) (w 0xf600084270296 0x401e8ce90181 0xf601d86a3000e 0x24c03a81131751))))))) (q (q (q (q (q (q (w 0x17c42fc85fd01b6 0x30412e814f014e 0x1a8c41980070002 0x1cea022c03d0076) (w 0x434073825d0382 0x20cc01e84ed008a 0xf601d89630d46 0x109c0a5853f0041)) (q (w 0x20cc000800b021a 0x236a005c03b0d46 0xefc060402182d2 0xf401d80070016) (w 0x5fc07683548017 0x79a022c07900de 0x1de276825d0096 0x1dc0be82c500c1))) (q (q (w 0x304073842701ba 0x20cc0038191077e 0x186401d89630d46 0x53c0a580c080c3) (w 0x1a8c01e800b00c2 0x19e2005c0070076 0x19cc219403d93fa 0x1861ba83dd07c2)) (q (w 0x154c077806f0181 0x403081bb07e6 0x258c35180070322 0x1de01d88330226) (w 0xdd42088561007d 0x102403b80d90866 0x1c1c6800b0c32 0x1de232803b073e)))) (q (q (q (w 0x10cc22483750e99 0x26ac06c83e68117 0x22e0458408812b 0x22a04fc3510019) (w 0x1dc01082b3012a 0x258c351819108ca 0xe7c003838d0016 0x102203bc03b1066)) (q (w 0x22e24f80db0be2 0x4089807708ee 0x1c1c6803b1066 0x127c02c4077873e) (w 0x104202cc03b1066 0x2561ef81bb033a 0xe8406680ef00dd 0x10441ee804480df))) (q (q (w 0x20cc0c8872500de 0x35c4b186a30b2e 0x25408684710182 0x1d402c807101b6) (w 0xe7c003838d00ee 0x10ca037c03b1066 0xdd4030c06101b2 0x11dc20485610822)) (q (w 0x403880db00de 0xe3435188330322 0x1d402c839f000e 0x16601d800b00ee) (w 0x17f406d849f03d5 0x1be01d88330bee 0x1dc03a80590566 0x16601d86a3073e))))) (q (q (q (q (w 0x27203bc00108f9 0x20cc24f80db0be6 0x64403b80610076 0x20cc0e084990d46) (w 0x44c03840618076 0x36c02c800b00c2 0x18601d8833093e 0x1c6000841f08e9)) (q (w 0x1c203bc00116cd 0x77c03a40718bfa 0x25601d883300ee 0x82a04ecdcd04f9) (w 0xf7c036825b075e 0x12c094841102f6 0x26c04e80b30092 0x1a8c03c88330322))) (q (q (w 0x9ac0f6409b92c6 0x187a052cb25121e 0x26c054406d80da 0x34440d288d5014a) (w 0xac03780db0042 0x366428780850bee 0x1dc03a86090016 0x1c06080951066)) (q (w 0x11d423d80f30c4a 0x164000803b00c2 0x18403b807500e2 0x1c601d883300b2) (w 0x184038810d08f5 0xec419800100b2 0x5ec06c847680b3 0x1cec05881bb07ba)))) (q (q (q (w 0x4340c880011356 0x122c172406181ce 0x127402c8007071a 0xf8412a817b093e) (w 0x20cc07381910382 0x36423e803b0d46 0x70412a83e102f6 0x408680e700c2)) (q (w 0x258c35188330322 0x127c24540618076 0x2582038c03b1066 0x403882ad0036) (w 0x1c02c83a110ee 0x20cc24f849d12c6 0x122c29b40718076 0x7041ef8071071a))) (q (q (w 0x20cc24e849f037e 0x1c601d800700b2 0x10cc23b81130189 0x14dc01d800b0002) (w 0xe340dd83d507be 0x18402c8833073e 0x216038803b000e 0x6ec03283df0a6d)) (q (w 0x274059804b0252 0x2c940c780a90102 0x13546f886ff0d0e 0x6444f0806f0042) (w 0x21dc3048d990c4a 0x1e402c87cb0046 0x1a8c00380610182 0x20cc03b807512c6)))))) (q (q (q (q (q (w 0x3cc00580270076 0x1c423a841508f6 0x189408180850002 0x1c4042807700ea) (w 0x214287803b1066 0x86005800100e2 0x17f424582ef00e9 0x2782011c03b1066)) (q (w 0x86c22a811308f2 0x12640118027083e 0x20cc35180590042 0xba010c00b0076) (w 0xec0414023821a 0x1cc08983e280b3 0xdbc02581e700c3 0x1c00080270132))) (q (q (w 0x20cc24f89630d46 0x182032c03b0322 0x10b2030c0070002 0x39c2c18c570e76) (w 0x1c0008061021a 0x20cc24f89630d46 0x36444740618076 0x39c2c184770376)) (q (w 0x162037c001021a 0x14a030c00b00c2 0x180403a407186aa 0x13402240778226) (w 0x11ec1c683a5016a 0x8c060807900ee 0x4032806103d6 0x258c351800b000e)))) (q (q (q (w 0x84419849f0126 0x8e02c803b0322 0x3640bc82cb001d 0x44d584770092) (w 0x10c073810d0322 0xec0dd807b004e 0x10e00085830016 0xb92022c49d0e75)) (q (w 0x5ec24f80db0be2 0x6ec021807b00de 0x43401d8191008a 0x39c00080230b06) (w 0xec351803b12c6 0x9c034803e8087 0x1c201fc03b0016 0x3bc02982cb013e))) (q (q (w 0x44c17584770866 0x1a8c00581910002 0xec00380430182 0x1b2005c3e3007e) (w 0x8c0c8817b01d6 0x1c02180c100f2 0xfc01d89630d46 0x87405e400b8016)) (q (w 0x840c8800d0092 0x1c02180c100f2 0x1a8c00580ed12c6 0x8c01d808b0076) (w 0x322005c03b1066 0x30402583a700d6 0x123c54e813f04ba 0x40a884250272))))) (q (q (q (q (w 0x1a8c41980070322 0x86005803b12c6 0x53403c802702fd 0x34a011c00b0322) (w 0x304237814901ce 0x1a8c419800b000e 0x1804049403f8076 0x10a022c61f0087)) (q (w 0x1ac05a83a10276 0xd140068049008a 0x20cc0c880230692 0x8e44b180790042) (w 0xfc0a684dd00ea 0x8e005803b0d46 0x8c07780271195 0xfc00580211066))) (q (q (w 0x5e2010c03b0d46 0xf8a011c0ed068a 0x8c006802105d6 0xec41986a3029a) (w 0x16a006c1910016 0x5ec0078049043a 0x52408680e70046 0x1c0c8800d0182)) (q (w 0x258c35188330016 0xa9c074400d8076 0x1cec02481bb001e 0x79c0a4810d01ce) (w 0x1e403d80c10382 0x20cc3518963001a 0x2c003803b0322 0x2e2c584f0800f)))) (q (q (q (w 0x3600082e30481 0x1222007c0010a01 0x1e247358001002e 0x5541c740178002) (w 0x9040068e348043 0x42448017090e 0x19c42a781e2801b 0x2a0c244401783d6)) (q (w 0x324a011c00d0002 0xbb4011403b8002 0x34244803b108a 0xb4054400d8002) (w 0x40b640239cde 0xf0a01dc2a9005b 0x42f68293010e 0x23c054403f800a))) (q (q (w 0x125447d871d1266 0x18d4178803f0066 0x3ec4aa87e11156 0xce00088bd0fc2) (w 0xfe01d802d001a 0x2b841bd82a5019d 0x191c0c3404385e2 0x99c35e87051822)) (q (w 0x39bc4c4890f04ca 0x11619580fb012e 0x4178804301c5 0x23d402280a903fe) (w 0x21ac01f81270bfe 0x2054474802d001a 0x1f8445582df1106 0xfe00088bd0076)))))))) (q (q (q (q (q (w 0x5443448323169d 0x1af43828507157a 0xb7c4418023121e 0x445e87e11156) (w 0xb4006803f0066 0xf2c02b400d8076 0x16d415782d305e2 0xec4aa800114ba)) (q (w 0x342fa8001005a 0x8e27787b0801b 0x20cc00680010d09 0x36000895d05be) (w 0x43c485f50f2d 0x18d4046400d801a 0x90403f800d0067 0x3201dc0010bf6))) (q (q (w 0xfe00082411c6e 0xca021c2ed0019 0x10c00680ad0002 0xa019c03f0bfe) (w 0x4645800d0076 0x85c202403f8066 0xbfc0008c8b001a 0xce01d8033007e)) (q (w 0xc60b82f90019 0x4120800d0c06 0x322c01d803305be 0x36000803305be) (w 0x32019c32306b9 0xb6016803b85de 0x1524050857b0081 0xbf450280010c6a)))) (q (q (q (w 0xb40d4403f801a 0x249c460402d8002 0x10e13f83ec8083 0x32e2022c1050e05) (w 0x431a80090786 0x23c1428ce28093 0x12fc215861f0396 0xb417882890836)) (q (w 0x12e007800d00a2 0xc006800f0022 0xbc4024404d805a 0x69c1494053805a) (w 0x144016800103ea 0x340088053001a 0x1f2008c04d001e 0x12d40e481810e02))) (q (q (w 0x12c168841b0982 0x14401682f10512 0x4400680ed001e 0xe029802d0006) (w 0x4178804301c5 0x3402881f5005a 0x7d420280030023 0x34028802d0006)) (q (w 0x322c01d844b0007 0x19aa001c0030002 0x73c0e584cb0982 0xf24200403b805a) (w 0x1b24658803b0216 0x1440168001055e 0x12201dc00f001a 0xb41788011006a))))) (q (q (q (w 0xe2c01f40118006 0x14401680010442 0x4401d800f001a 0xc01d8c8b0006) (w 0xe55d80018002 0x3472006c00118c9 0x10244ae400f8002 0xfdc26f85088023)) (q (w 0xd61028186805b 0x467481e5070d 0xfe00680a88077 0x165c021c0010c6d) (w 0x108c17280d68093 0x12e00082f109b2 0xaec1fd8ebf0f71 0xe5a026c001012e))) (q (q (w 0x2032028c1cd039e 0xa82029c1c3049a 0x12466340578092 0x1640a38da680b3) (w 0x4e44aa405b8092 0x4bc48187bd09de 0x288a030c001026a 0x17cc21288f70c16)) (q (w 0x196000812f12a6 0x1a6000860b0f61 0x16c02c806500c1 0x1a4202dc0570092) (w 0xd4c030c001022e 0x2041f48d8080cb 0xa94048406b8002 0x1b62cc81fd190e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,223),(1,241),(3,1761313),(4,12080971911),(5,1139547609688023154),(6,175),(7,1892527),(8,136354945482866),(10,1080982120619196528),(11,9335174024612539990130),(12,132507057684680),(13,74962256289212361784475745),(14,36574175444396339576037408),(15,1022662088029581465168818470943),(16,9335038892432046751883),(17,1139532216457232412),(18,119309226369078),(19,121510666362994),(20,986406528108871734),(21,15436562487),(22,12987070831176561827872),(23,1035946121862733938),(24,127008022519922),(25,175934544551968),(26,8276094665860160089348510792810521),(27,1581086),(28,999901933895303246),(29,8117553798961519894682),(30,10588791429714879569951),(31,46),(32,981886979790856219),(33,238),(34,1080984316354281584),(35,34155954793723862473629710),(36,231),(37,8523382167482679083122),(38,326707464120177820375334196512282076512287),(39,8560329681782390980722),(40,8080642258478279213170),(41,11142914320168420458531),(42,7084112724291507142688),(43,2031731),(44,16644522042),(45,1116994970491019291),(46,1012731670813146649328397598752),(47,16644579443),(48,8486470648441726771297),(49,71635385522569407101362208),(50,569518614692823022498344747105),(51,1135009922716500082),(52,9335038905074483724316),(53,532357440971822534247665885210),(54,7932924206643713990770),(57,569519521498012310903213572211),(58,12214255649),(63,15436791923),(68,58033752436173981467541530),(73,126456722931745),(81,1139547611097423986),(84,1425454),(92,1292601816894627872),(97,9187564043225642893426),(104,1035952173807517878),(111,623995533130337287280361431154),(126,117659959230487),(127,14362820711),(128,842273747042017394),(132,52591188072104872689000474),(146,67103500542408130997485714),(149,1080969470195408960),(152,8855274878243026100282),(153,42041784819369028507202486142413168672),(158,76170370253907366989185046),(169,999901933895573618),(172,136904365744242),(173,1873566168825421856),(175,990912329042026610),(176,15436619891),(179,8191327264458147045523),(183,8892402629995918655633),(184,7932937721842857205875),(187,9187550529677042188402),(201,12987503185538090393632),(202,1769969634775760968),(203,1441187618846138397),(209,4503237213220652761497982344617998),(213,309514329630138465305336471566),(214,1071986468384530571),(216,1040455772226838663),(219,12281905182),(221,14228750536),(229,94018043199622),(245,1139547609688113266),(247,16711606407),(249,34155069282443883503108113),(251,942110),(256,9335174027361318961352),(259,8043618185727237677083),(262,297135835857889432578000748568),(263,15436030048),(264,136903762043084),(271,9335174018015335997554),(273,6936818045460558168178),(281,8855405529915917942896),(285,986406525491798130),(288,14362787926),(293,1059696320886729280101571313679),(299,616563963221542896988075540630),(302,121510733349021),(321,139102583791803),(327,9335174030110031011954),(336,16644882547),(349,4503237213220062389126429973667854),(355,279803768724232379098615513114),(356,34155733468823776118824992),(367,1581239),(370,127003996086386),(376,15504007282),(384,986407080080064710),(385,2398292919958622126094),(395,1139534965237194939),(403,126458467917914),(404,2398346963154150572054),(410,9187446934790850691186),(415,1121528814340014249),(421,450593),(422,1017931725836279922),(425,986406526230118514),(427,1121522765482598514),(431,309519467786282299260091490318),(436,1071936984925126671),(437,8523382168582190710898),(444,12080996520),(447,14362820723),(448,12027736550504451858438),(461,8080642278820318175346),(464,132505379938449),(465,55501070142877549440903508809371344910),(469,1071955679106105486),(475,1032479775902164654429017956383),(476,1486237360156401674),(480,138552827887740),(481,12080971943),(491,9187455941986816770182),(492,130857051988138),(493,75263823593769874975285383),(498,1139547609419382898),(512,842273745968218226),(516,15503908978),(519,9187464955233519591538),(523,16644882462),(525,124259512213643),(529,120410819158130),(530,120410953375858),(533,120410684416114),(543,1292568831142920221),(544,75264635318068610969821394),(552,1116976276981882910),(558,29319661219454985995280398),(559,29319845736439718850330655),(566,134154512908402),(569,139104933027954),(572,136905641074802),(583,986406529451376754),(585,15436898419),(603,8892168412026620747834),(632,1139547610761887858),(637,34155069282441135797829663),(642,842273746773524594),(646,1121511768218574962),(664,1121523315238314098),(670,986407080079966322),(687,72544146395566073649102998),(688,76171514199764863649734771),(691,1121530462801936498),(697,990912328974811250),(730,986391135013396594),(736,1044962121505898610),(740,846779546565165170),(741,1139547610761625714),(743,76171366540235082543718515),(747,8338874179505261527154),(751,129755929460851),(752,1139547609687883890),(757,16107307089),(774,8486470650642897944723),(781,1139547610426032242),(790,1035948325248360595),(791,15435980878),(799,69520134534379144305754226),(804,279807093454649707523289243680),(805,3514655),(808,14362001441),(811,12987070831177367224352),(818,126456722620471),(821,842273747041992818),(828,12322785372643577421855),(835,3547423),(838,34155069282436737415774239),(840,8486502173637977514081),(841,15435980896),(847,38219199386220596571603232820713218070),(848,3481903),(849,12886179873),(853,106390084321065885076414496),(856,986406526431354994),(857,136354878455872),(858,95662813470735),(867,3547457),(873,1035908187906162790),(874,131953677508720),(883,3481935),(910,1116972981198831736),(958,8892402627796627103889),(1017,23879015370781403396653070),(1019,80273610948686),(1024,15436529779),(1025,80273610948704),(1027,16175128798),(1044,9298240007917235028172),(1047,138553901629564),(1049,12886147105),(1084,126456320933946),(1111,86441553765684210439553055),(1112,138553095594014),(1113,10551803340134145040398),(1117,23879015370789649801011222),(1119,138553901891708),(1131,1135009920837574749),(1143,1121523315976298665),(1159,3383583),(1166,10551947470165694996502),(1168,238048629882912),(1174,3383599),(1178,3383611),(1182,86446239315251122252668960),(1185,2398346963154150572046),(1189,1441214007527989280),(1194,16644882646),(1195,10551947470165694996494),(1198,16644751542),(1199,3579078221848289452046),(1200,16644882614),(1202,226503757791264),(1213,126458468417626),(1225,3514721),(1233,136355549855856),(1271,3383631),(1288,2398292919958622093326),(1294,166029410197518),(1297,1035930179346415643),(1299,3481969),(1312,1855545173246074912),(1314,61355900246275644908060686),(1326,14362820694),(1335,102258474082319),(1336,1044962121572728967),(1338,279803768724178321057532600345),(1345,136901479956576),(1346,279807093454708262015361998880),(1350,139104932995265),(1353,999917328870744214),(1358,999919527894032538),(1370,37783396411922195417628704),(1373,1974494),(1380,1139541562776838349),(1383,9335174029561080512725),(1400,1080983763846643793),(1413,131947905556510),(1420,1121527164602957993),(1428,1878069771875614780),(1438,999920078253678731),(1441,4169432579004432777248),(1475,29319845686869884500394006),(1486,138554573168861),(1489,16644882510),(1492,9187519002281500024982),(1500,11806479192865622065184),(1535,309514329630138468605683433504),(1538,102265051635847),(1547,100067639099446),(1548,37782510941182860168790047),(1554,9298240007911865663622),(1562,1080963972637270070),(1578,8486502191235264069775),(1579,8486502191235264069766),(1586,1818799),(1594,9187564047075276095689),(1595,131956832125040),(1597,126456723587136),(1598,15436529742),(1599,15436529760),(1604,15436791838),(1605,15436791990),(1608,102265051004955),(1611,119861130215514),(1613,15436529694),(1614,12322934001327489499150),(1615,15435751502),(1617,105557411618831),(1635,136354878406714),(1650,100059182391311),(1652,999920078253432971),(1654,12987016787981905813536),(1658,132506990543024),(1665,1139544860908757149),(1672,15503081502),(1673,1490974),(1678,15503966383),(1682,12987016787981637378080),(1689,126456052252696),(1705,15235186856),(1717,999919527893885067),(1755,126455918166118),(1759,279803768724178316658479456278),(1760,12322780866295170981919),(1762,6442835983),(1763,11806425149670160719904),(1789,1134992874514653262),(1806,1445740694684819470),(1817,131956831314032),(1846,10551893420373096783894),(1848,8781474434036165386382),(1874,34155733486838174628306976),(1875,126456052187152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569983 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1be1358097008d 0x2a2038c8ab11f6 0xfec035807100da 0x22ac47d88f50036) (w 0x255400188d90002 0x16c02b804912c2 0xfec035806c8037 0x1ae00088d30d22)) (q (w 0x2a2038c94b1345 0x2e8c038806b80d6 0x243c35e85f31346 0x2e8c04b806a80e3) (w 0x1c40c585f31346 0x16c00d80030092 0x2584024895500ae 0x40d1401b8092))) (q (q (w 0x1ae11d806c80b7 0x9741be8a450ae5 0x1846028a9308fa 0x4212869100ca) (w 0x11fc267815e80c3 0x56a038cd2519da 0xcac46688d9076e 0x1de02b886b0036)) (q (w 0xc9c1958ab5041d 0x12400d8077198e 0x1e61df871c80ef 0x45c03c8065041d) (w 0x4bc1cd8353091e 0x1dc02b804912aa 0x1e6195832880cb 0x15cc03683b10211)))) (q (q (q (w 0x11f4602825d06fa 0xd4c62b8a9318aa 0x4212807901e6 0x1b435a40799156) (w 0x1a4411d8ba300c2 0x1e42f988d30002 0x12402c806512aa 0x258403b801b00ae)) (q (w 0x10fc0c5401b8092 0x12400d86b280af 0x1c02489548037 0xcfc061401b8036) (w 0xcac0f940598b26 0x1043b388db11aa 0x2162030c85f113e 0x2c10840658262))) (q (q (w 0xedc35f400b83d6 0x1de2fc886480db 0xcd203cc5f9118d 0x33d42d885890aaa) (w 0x454017407b8b22 0x243c5208e32805f 0x18bc03b803f115e 0x12403c80030092)) (q (w 0x1c4434383a280f3 0x1f6000870513de 0x29bc041c26b008d 0x19401f886710b2) (w 0x2c47e406590ca 0x25c487835f1482 0x1b45dc4085915e 0x9ac00588ad0656))))) (q (q (q (q (w 0x340548085114e 0x306445f406d804e 0x11fc0998c76810b 0x11cc00681eb0152) (w 0x327c22f84cf010a 0x6c032806d14ba 0x19603c80030092 0xfa036ce710755)) (q (w 0x2bc444e88c900de 0x1240018065118e 0x98c1d0807a80cb 0x236c1958bb90112) (w 0x1af452e8357051e 0x2a449e890f0bfe 0x217c00d869318ca 0x10444f804911a6))) (q (q (w 0x2a0a020c00100ca 0x2a404085991ce2 0x18405c893d12ae 0x2974013800b11b6) (w 0x6c02085f90bfe 0x227c02488d310be 0x2002020c0651182 0x19463f40618092)) (q (w 0x29c2020c0490082 0x440340658406 0x15441718d5280df 0x1edc511805680f3) (w 0x5c420d86d280af 0x17e4020862d0926 0xf1c1dc40858092 0x32743708ced0286)))) (q (q (q (w 0x27bc00f87110316 0x9ac4b28921121e 0x202404280a9012e 0x1dc25485f91c66) (w 0x1fc02080490006 0x1de024862f0092 0xda2036c59900d9 0x1ea042c5990d62)) (q (w 0xfd41fe875b096e 0x143402d82bb10ce 0x219407f8001084a 0xdf429e407b812e) (w 0x3cc08b83d71176 0x13341a98a9d0762 0x3702043c001084a 0x13b41be85730762))) (q (q (w 0x11411983db08fa 0x1b9c001804d029e 0x21c097818b0d06 0x1094017835700b6) (w 0x116000807b012e 0x1362d8828b1b6d 0x17fc12e85550b22 0x1184194408987ea)) (q (w 0x131c1d8812f0fe6 0x1db428680890986 0x17fc04b845d07fa 0x16c2044c0010656) (w 0x9742aa8c7500c6 0x15ac0ac4063899e 0x6ec2aa8c75009a 0x164403184c90776)))))) (q (q (q (q (q (w 0x1db41fa812f0002 0x17fc04b845d07fa 0x15c04484231286 0x31dc05188bf0656) (w 0x25c2ff845d07f6 0x2a40228a5d00f6 0x1dc024801b001a 0x87c22040458082)) (q (w 0x136000842508e6 0xd4c08b86b10fed 0x250c02bc12f1922 0x18e42c88ad0656) (w 0x2e1a02bc02f00ad 0x2142f580f31bf6 0x1094035806d18ae 0x1b60008081005e))) (q (q (w 0xa5423b861308d9 0x24d40c4830d01e6 0x371c12586bd0c96 0x18c02b806d0152) (w 0x229c02688ad0656 0x1094017850d0006 0x3fc00088590036 0x12403b8045114a)) (q (w 0x33a440140458082 0x1a43d88023084e 0xc0c000812f026a 0x3474054826b00ca) (w 0x15fc10040238002 0x153c03c85a11592 0x1ca42cb80230a72 0x3474054826b1242)))) (q (q (q (w 0x34740548dc50002 0x1ec2011c00111aa 0x22cc079812f04ae 0x2a46e28e6d0316) (w 0xd7435e890f001e 0xc01188db0656 0x227c42f80410036 0x1a4c1bf8001008a)) (q (w 0x2e74092400f808a 0x166440186b1035a 0xbc000842500d6 0x38746e34023809a) (w 0x8c0548dc5010e 0xbc02688db0656 0x2354024889f10be 0x124469800301fe))) (q (q (w 0x10400d8045001e 0x8e24980d0801f 0x8a017c5e51a05 0x8e00780410092) (w 0x102022c54f0375 0x15e011800f06d6 0x18e27781970f45 0x1b1c03180330bc1)) (q (w 0x5c23f8d250e22 0x17345948706802f 0xce26780df19da 0x42eb82e5098d) (w 0x6ec1dd817680c7 0x18c2158c250362 0x213420d804b0066 0x166c41c88530656))))) (q (q (q (q (w 0x20e4426801711de 0x297422e8ce50152 0x180c178883f186a 0x10402b8a5d00de) (w 0x5e00d8023001e 0x2972019c0291915 0x162025c4090c06 0x195c1fa8c3508fe)) (q (w 0x210c4228853027a 0x247448787050c36 0x4416f88391086 0xbec07e405785be) (w 0x12c02b82df0812 0x17f4025c2df0022 0x1354163884c80af 0x105401288530ac2))) (q (q (w 0x2a401e88ae80b3 0x1645468c3518ca 0x210c23b847b06fa 0x416f8025107e) (w 0x15243be8758807b 0xfd461a83fd0b26 0x305a02cc2df107e 0x133c26b87a3005e)) (q (w 0x3cc02c813d170e 0xbe42fd8a5d007a 0x210c103883900be 0xb7c0258057108a) (w 0x180c1b58a5c805f 0xf62fe802f05be 0x22cc097803b0f45 0x142434384cf0316)))) (q (q (q (w 0x339433c807d0dd6 0x11ec1be800d0152 0x16416f883f1752 0x3cc1bf803b8002) (w 0x17c0128839005e 0x12e01e82df108a 0x4741c080130231 0x65410684270db2)) (q (w 0xdf41c983c70602 0x1b9c21d867907de 0x1f434185090a16 0x340548ce51cda) (w 0xbc29084570076 0x9441c8847107e 0x211402f80590c0e 0xdfc025803d05be))) (q (q (w 0x4c014895c8027 0x9616f802f007a 0x34740548ce508b9 0xa452e802500b2) (w 0xf4422883f0026 0x4e00082df005e 0x194416f860300e9 0x4e0098025800e)) (q (w 0x582017c34b00e9 0x4c015403b8026 0x6ac005882e807b 0x210c61a8ce5004e) (w 0xec645802912c2 0x2a416f803d108a 0x322a006c013001a 0x4c16f800d000e))))))) (q (q (q (q (q (q (w 0x62006c0011576 0x4c43c40198aaa 0x59a006c00d05be 0xda009c001084e) (w 0x459e400d801a 0xee0008d6a806f 0x1a4201ec0010b9d 0x4039404b8002)) (q (w 0x166000855e80af 0xf6a01cc0010071 0x40a9405f8002 0x18e124863e8003) (w 0x13a032c2490c19 0x1c328404f8492 0x2c0268026800f 0x5bc00c85b08017))) (q (q (w 0x12401540198742 0xae10b83c2804f 0x1a026c26b0b41 0x127c00940698bf6) (w 0x264c0c984f08027 0x371c32486c50afe 0x133c2bf8a8480d7 0x1ac19185e10b96)) (q (w 0x1f2c3ea87dd0f9e 0x3400d841680d7 0x1be2fc887c80db 0x3441d80230f8d) (w 0x5c0194023804e 0x20ec3e388450082 0x21f200bc027001a 0x9e00685f90092)))) (q (q (q (w 0x1f3c1fd801d036d 0x9c00787dd0faa 0x76011800d007e 0x16a011c0490015) (w 0x22140d58875084a 0x6c22e8a5d0046 0x21c443b812b1946 0x3442a887f0f96)) (q (w 0x1c200dc01d007e 0x2ffc36287d31326 0x1ac3f18c891772 0x34441fd826b00da) (w 0x1f243e787dd0faa 0x7400b801b001e 0x24a007c00d007e 0x3c003800d0bfe))) (q (q (w 0xd2003c0030092 0x12c401400d805a 0x5e1838006801f 0x1a00dc239000d) (w 0xc6c003401d8682 0x9e19080068047 0x1a016c505000d 0xc5c0034033806e)) (q (w 0xde01d8006806b 0x1a01dc5c9000d 0x194003404180c6 0x18e33580068097) (w 0x1a00bc01700a9 0x100400340398072 0x196111800680ab 0x1a035c8d7000d))))) (q (q (q (q (w 0x16d4003406d869a 0x1d6141800680e7 0x1a03bc101000d 0x19c00340018002) (w 0x5600a800680cf 0x1c72003c021000d 0x5c64b400f801e 0x1fba00bc2410782)) (q (w 0x177a010c1c500a6 0xcc5ce83bf0036 0x14e2fc86d28067 0x17c02982ed000d) (w 0x124c01a8211159e 0x14a003c03f0096 0x17e025803583de 0x8c31783230d3d))) (q (q (w 0x6c02b80f305b2 0xb7c003805f000a 0x124719803f0096 0xcc01a400580c2) (w 0x234a003c03f0096 0x11fc31785f90592 0x45c01e80590c2e 0x1a4a011c2ed05c6)) (q (w 0x9c035862f1b7e 0x14c07982d90036 0x12c003802300ae 0xb7c024800500de) (w 0x124719803f00c2 0x12403f80490542 0x99c02e400583ee 0x1af43828007801a)))) (q (q (q (w 0x1600180048047 0x144c28a804d11c1 0x160348004804f 0x1430d800b1915) (w 0x7bc08d80408067 0xfc02480010016 0x2582019c033000a 0x257401980050812)) (q (w 0x114416440358066 0x4bc031403d8faa 0x25c34683030452 0x9ac0028039007a) (w 0x20cc35989a3007e 0x3cc0978054807b 0xe401f8e6d0316 0xe401f8097000a))) (q (q (w 0x12401e4041800a 0xce01980350006 0x34cc006c01f0019 0x9ac63e882f18fe) (w 0x252c36289930d7a 0x289c01080271936 0x252c35e86c3125a 0xfc024803318f6)) (q (w 0x7e00280151066 0x21143bf800710a5 0x23740114007908e 0x18044178c7f1a66) (w 0x1af43828a1d000e 0x39b4341890f0d42 0x1d62003c0971422 0xfc13182690032)))))) (q (q (q (q (q (w 0x1c4400640198b22 0x641b089210d7a 0xd5c07c87e7108e 0x25844178c7f1a66) (w 0x31f401f8005000e 0x31ec419801f1a26 0x12464580330092 0x1c43558874800f)) (q (w 0x17fc0018873002a 0x21f4020890f0e0a 0x19c01c87cb10ee 0xcc0038049000a) (w 0x7bc4aa400d9066 0x7a40168065022e 0xc8c01d822904a6 0x243c35086bd06ba))) (q (q (w 0xe404b80410d06 0x66024803f000a 0x121c16480030fb9 0x7e01f80050072) (w 0x133c458847f02bd 0xc00a8ea50592 0xe401f801f0fa2 0x643ea8779000a)) (q (w 0xcc0038833001a 0x1af44a5803e800f 0x1702006c041121e 0x20a41bc836f0aa2) (w 0x6617881590b2e 0x2294469809700b5 0x258200fc03f0fb6 0x1d416f85970016)))) (q (q (q (w 0x2e00380050086 0xc00a8601003d 0x7e00284250092 0x25ec63f84d514e9) (w 0xb7c01f8c7d105e 0xc00a80490016 0x326c00f8005000e 0x34cc024800705be)) (q (w 0x2e003804905be 0x741b281bd1d4d 0x11c3d1826304da 0x21144218c3512be) (w 0x339441f884b0052 0x12416f800b0f8e 0x1c0018015007e 0x1c16f8c8b000a))) (q (q (w 0x1e00380250092 0x1c00282f507c9 0x7617780068017 0x1094009803700a1) (w 0x322c0028007081e 0x2582009c049003a 0x2200fc0130092 0x400782eb05c2)) (q (w 0x124009801f00e6 0x5da000c007000a 0xbf40dd8c25077a 0x1c298803100da) (w 0x262cb800505e2 0x2c641ec8045009d 0x242cb803f0032 0x186c178856708f2))))) (q (q (q (w 0x322a004c001000a 0x24003800b093e 0x199427d8c7c8017 0x3e0028015007e) (w 0x33944258c350105 0x31fc007883b107e 0x326c01f8005002a 0x2c0048001002e)) (q (w 0x400280108003 0x1aca000c00112c2 0x1b540034009801a 0x9ac29d8b428017) (w 0x1f543ed87e11616 0x12400580090f96 0xc01f8001003a 0x72a001c02f0003))) (q (w 0x26003810b021e 0x2401682e10055 0x1c00280770036 0x600086a30006) (w 0x1244b0800705f6 0x105be 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  intro h59 h79 h86 h92 h95 h97 h103 h112 h117 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569983 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3999 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,Z962,Z2025,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z300,Z4076,Z300,Z300⟩,Z1216,Z2224,Z3463⟩,⟨⟨Z525,Z4166,Z525,Z525⟩,(R u92 Z1442 92),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3745⟩,⟨Z722,Z1770,Z2768,Z3924⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4019,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1009 82),Z2094,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4106 u103 103),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1259,Z2265,Z3540⟩,⟨(R Z586 u28 28),(R (R Z1499 u95 95) u125 125),Z2594,Z3827⟩,⟨Z785,(R u98 Z1827 98),(R (R Z2881 u55 55) u64 64),Z3943⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4039,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1083 18),(R u34 Z2135 34),Z3323⟩,⟨⟨(R u1 Z408 1),(R Z4124 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1306 18),Z2315,Z3616⟩,⟨Z631,Z1529,Z2664,Z3874⟩,⟨(R (R Z828 u79 79) u112 112),(R (R Z1900 u97 97) u103 103),Z2948,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4057,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1181 u95 95),(R u59 Z2190 59),Z3385⟩,⟨⟨Z462,Z4145,Z462,Z462⟩,(R u92 Z1423 92),Z2344,Z3670⟩,⟨Z671,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2697,(R Z3906 u103 103)⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),Z3001,(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4005,(R u65 Z26 65),(R u65 Z26 65)⟩,Z966,Z2031,(R u59 Z3074 59)⟩,⟨⟨Z308,Z4081,Z308,Z308⟩,Z1226,Z2233,Z3488⟩,⟨Z536,Z1455,(R (R Z2459 u47 47) u64 64),Z3760⟩,⟨(R (R Z747 u31 31) u47 47),Z1792,(R u117 Z2782 117),Z3929⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4024,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1023,Z2106,Z3223⟩,⟨⟨Z361,(R Z4111 u103 103),Z361,Z361⟩,Z1268,Z2276,Z3551⟩,⟨Z593,Z1503,Z2623,Z3832⟩,⟨Z790,(R u98 Z1837 98),(R Z2906 u128 128),Z3947⟩⟩,⟨⟨⟨Z184,Z4043,Z184,Z184⟩,Z1129,(R u98 Z2151 98),Z3335⟩,⟨⟨(R u1 Z426 1),Z4129,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1323 82),(R Z2326 u125 125),Z3620⟩,⟨Z650,Z1536,Z2678,Z3879⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),(R (R Z2961 u123 123) u125 125),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4062,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1190,Z2201,Z3405⟩,⟨⟨Z489,Z4149,Z489,Z489⟩,(R u92 Z1427 92),Z2362,Z3686⟩,⟨Z690,(R u34 (R u1 Z1666 1) 34),(R u117 Z2730 117),Z3910⟩,⟨Z917,Z1962,Z3013,Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4011,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z974 18),(R (R Z2058 u103 103) u112 112),(R u92 Z3112 92)⟩,⟨⟨Z315,Z4091,Z315,Z315⟩,(R Z1230 u86 86),Z2241,Z3496⟩,⟨Z547,(R (R Z1473 u31 31) u61 61),Z2541,Z3764⟩,⟨Z777,(R u34 Z1800 34),(R u127 (R u117 Z2834 117) 127),Z3934⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4030,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1048 u53 53),(R Z2114 u97 97),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z392,(R Z4115 u112 112),Z392,Z392⟩,Z1277,(R (R Z2300 u47 47) u61 61),Z3594⟩,⟨Z619,Z1508,Z2643,Z3854⟩,⟨Z794,Z1852,(R Z2910 u128 128),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4048,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2161 98),Z3351⟩,⟨⟨(R u65 Z443 65),(R Z4134 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1332 82),Z2330,Z3637⟩,⟨Z654,Z1545,Z2682,(R Z3897 u79 79)⟩,⟨(R u18 Z886 18),(R u34 Z1922 34),Z2978,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4067 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1197,Z2211,Z3424⟩,⟨⟨(R Z509 u66 66),Z4154,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u92 Z1432 92),Z2374,Z3706⟩,⟨Z701,(R u98 Z1736 98),(R u117 Z2738 117),Z3915⟩,⟨Z948,(R (R Z1983 u47 47) u55 55),(R u63 (R u59 Z3019 59) 63),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4015,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z999 82),Z2083,Z3177⟩,⟨⟨Z323,Z4101,Z323,Z323⟩,Z1242,Z2253,Z3524⟩,⟨(R Z559 u79 79),(R Z1494 u95 95),(R u98 (R u82 Z2577 82) 98),Z3813⟩,⟨Z781,(R u34 Z1810 34),(R u127 (R u117 Z2847 117) 127),Z3939⟩⟩,⟨⟨⟨Z141,Z4034,Z141,Z141⟩,(R u117 Z1069 117),(R u34 Z2125 34),Z3317⟩,⟨⟨Z403,Z4120,Z403,Z403⟩,Z1286,Z2307,Z3604⟩,⟨Z624,Z1515,Z2647,Z3861⟩,⟨Z814,(R Z1877 u53 53),(R u59 Z2916 59),Z3957⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4053 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1177 u95 95),(R u59 Z2173 59),Z3373⟩,⟨⟨(R u65 Z450 65),(R Z4139 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1370 92),Z2339,Z3644⟩,⟨(R Z666 u79 79),Z1606,Z2692,Z3901⟩,⟨(R u18 Z894 18),(R u98 Z1937 98),Z2994,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z275,Z4071,Z275,Z275⟩,Z1208,(R Z2220 u123 123),Z3452⟩,⟨⟨Z518,Z4162,Z518,Z518⟩,(R u92 Z1438 92),(R Z2378 u112 112),Z3735⟩,⟨Z718,(R u98 Z1742 98),(R (R u117 Z2750 117) u125 125),(R Z3919 u79 79)⟩,⟨Z952,Z2016,(R u63 (R u59 Z3029 59) 63),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4000 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z963,Z2026,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z302,Z4077,Z302,Z302⟩,Z1217,Z2228,Z3464⟩,⟨⟨Z529,Z4167,Z529,Z529⟩,(R u92 Z1444 92),Z2446,Z3756⟩,⟨Z723,Z1780,(R Z2776 u53 53),Z3925⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4020,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 (R u82 Z1010 82) 92),Z2096,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4107 u103 103),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1262,Z2269,Z3542⟩,⟨(R Z588 u28 28),Z1500,(R u59 Z2602 59),Z3829⟩,⟨Z786,(R u98 Z1828 98),(R (R Z2883 u55 55) u64 64),Z3944⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4040,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1087 18),(R u34 Z2137 34),Z3325⟩,⟨⟨(R u1 Z411 1),Z4125,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u92 (R u82 Z1316 82) 92),(R Z2323 u125 125),Z3617⟩,⟨Z632,Z1530,Z2665,Z3875⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,Z2958,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4058,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1182,Z2197,Z3395⟩,⟨⟨(R Z483 u2 2),Z4146,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u92 Z1424 92),Z2345,Z3680⟩,⟨Z677,(R u92 Z1643 92),Z2699,Z3907⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),Z3003,(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4006,(R u65 Z28 65),(R u65 Z28 65)⟩,Z967,Z2034,(R u59 Z3079 59)⟩,⟨⟨Z309,Z4083,Z309,Z309⟩,Z1227,Z2235,Z3491⟩,⟨Z541,(R (R Z1469 u31 31) u61 61),(R (R Z2460 u47 47) u64 64),Z3761⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1794 u97 97) u103 103),(R u117 Z2787 117),Z3930⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4025 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1025,Z2109,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z375,(R Z4112 u103 103),Z375,Z375⟩,Z1271,Z2285,Z3561⟩,⟨(R u92 Z607 92),Z1504,Z2633,Z3842⟩,⟨Z791,(R u98 Z1839 98),(R Z2907 u128 128),(R Z3949 u103 103)⟩⟩,⟨⟨⟨Z185,Z4044,Z185,Z185⟩,Z1132,(R u98 Z2154 98),Z3337⟩,⟨⟨Z429,Z4130,Z429,Z429⟩,(R u92 (R u82 Z1325 82) 92),(R Z2327 u125 125),Z3632⟩,⟨Z651,Z1538,Z2679,Z3881⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1916 34),(R (R Z2964 u123 123) u125 125),(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4063,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1191,Z2203,Z3412⟩,⟨⟨Z491,Z4150,Z491,Z491⟩,(R u92 Z1428 92),Z2363,Z3688⟩,⟨Z691,(R u34 (R u1 Z1668 1) 34),(R u117 Z2732 117),Z3911⟩,⟨Z935,Z1971,Z3015,Z3985⟩⟩⟩,⟨⟨⟨⟨Z88,Z4012,Z88,Z88⟩,(R u18 Z982 18),(R (R Z2059 u103 103) u112 112),(R u92 Z3113 92)⟩,⟨⟨Z317,Z4095,Z317,Z317⟩,(R Z1234 u86 86),Z2242,Z3498⟩,⟨Z548,Z1478,(R u34 (R u18 Z2557 18) 34),Z3794⟩,⟨Z778,(R u34 Z1801 34),(R u127 Z2837 127),Z3936⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4031,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1063,(R Z2115 u97 97),(R Z3228 u125 125)⟩,⟨⟨Z400,Z4116,Z400,Z400⟩,Z1280,(R (R Z2302 u47 47) u61 61),Z3595⟩,⟨Z620,Z1510,(R Z2644 u123 123),Z3855⟩,⟨Z795,Z1854,(R Z2911 u128 128),Z3953⟩⟩,⟨⟨⟨Z194,Z4049,Z194,Z194⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2163 98),Z3352⟩,⟨⟨(R u65 Z446 65),(R Z4135 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1341,Z2331,Z3639⟩,⟨Z663,(R Z1547 u86 86),Z2683,Z3898⟩,⟨(R u18 Z887 18),(R u34 Z1923 34),Z2989,(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z244,Z4068,Z244,Z244⟩,Z1200,Z2214,Z3427⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,(R u92 Z1433 92),Z2375,Z3726⟩,⟨Z706,(R u98 Z1737 98),(R u117 Z2739 117),Z3916⟩,⟨Z949,(R (R Z1984 u47 47) u55 55),(R u63 (R u59 Z3023 59) 63),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4016,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1000 82),Z2088,Z3197⟩,⟨⟨Z329,(R Z4103 u103 103),Z329,Z329⟩,Z1245,Z2257,Z3525⟩,⟨(R Z560 u79 79),(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3816⟩,⟨Z782,(R u34 Z1814 34),(R u127 Z2850 127),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z146,Z4035,Z146,Z146⟩,(R Z1070 u86 86),(R u34 Z2128 34),Z3318⟩,⟨⟨Z404,Z4121,Z404,Z404⟩,Z1288,Z2309,Z3613⟩,⟨Z626,Z1516,Z2652,Z3866⟩,⟨Z815,(R u117 Z1886 117),(R u59 Z2928 59),Z3958⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4054,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1178,(R u59 Z2178 59),Z3375⟩,⟨⟨(R u65 Z452 65),(R Z4140 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u92 Z1375 92),Z2341,Z3651⟩,⟨(R Z667 u79 79),(R (R (R Z1628 u28 28) u31 31) u64 64),Z2693,Z3902⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1938 98),Z2995,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z288,Z4072,Z288,Z288⟩,Z1213,(R Z2221 u123 123),Z3456⟩,⟨⟨Z519,Z4163,Z519,Z519⟩,(R u92 Z1439 92),(R Z2379 u112 112),Z3738⟩,⟨Z719,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R u117 Z2751 117) u125 125),Z3921⟩,⟨Z953,Z2019,(R u63 (R u59 Z3030 59) 63),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4002,(R u65 Z24 65),(R u65 Z24 65)⟩,Z964,Z2028,(R u59 Z3042 59)⟩,⟨⟨Z304,Z4078,Z304,Z304⟩,Z1218,Z2229,Z3465⟩,⟨Z530,(R u92 Z1446 92),(R (R Z2456 u47 47) u64 64),Z3758⟩,⟨Z735,Z1781,(R Z2778 u53 53),Z3926⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4022 u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u92 (R u82 Z1011 82) 92),Z2102,Z3220⟩,⟨⟨Z353,(R Z4108 u103 103),Z353,Z353⟩,Z1265,(R Z2271 u112 112),Z3543⟩,⟨(R Z590 u28 28),Z1501,(R u59 Z2603 59),Z3830⟩,⟨Z787,(R u98 Z1829 98),(R (R Z2884 u55 55) u64 64),Z3945⟩⟩,⟨⟨⟨Z172,(R Z4041 u112 112),Z172,Z172⟩,(R u18 Z1089 18),(R u98 Z2145 98),Z3327⟩,⟨⟨(R u1 Z417 1),Z4126,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1319 82),Z2324,Z3618⟩,⟨Z633,Z1532,Z2670,Z3877⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1906 34),(R (R Z2959 u123 123) u125 125),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4059,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1184,Z2198,Z3397⟩,⟨⟨(R Z484 u2 2),Z4147,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u92 Z1425 92),Z2354,Z3682⟩,⟨Z680,(R (R Z1656 u95 95) u128 128),(R u117 Z2727 117),Z3908⟩,⟨(R u82 Z914 82),(R u98 Z1949 98),Z3004,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4009,(R u65 Z29 65),(R u65 Z29 65)⟩,Z970,Z2053,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z310,(R Z4085 u112 112),Z310,Z310⟩,Z1228,Z2236,Z3493⟩,⟨Z542,(R (R Z1470 u31 31) u61 61),(R u117 Z2525 117),Z3762⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1795 u97 97) u103 103),Z2793,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4027,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1037,(R Z2111 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z377,(R Z4113 u103 103),Z377,Z377⟩,Z1273,(R (R Z2297 u47 47) u61 61),Z3589⟩,⟨Z613,Z1506,(R Z2641 u123 123),Z3848⟩,⟨Z792,(R u98 Z1841 98),Z2908,Z3950⟩⟩,⟨⟨⟨Z186,Z4046,Z186,Z186⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),Z3339⟩,⟨⟨(R u65 Z437 65),Z4131,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 (R u82 Z1328 82) 92),(R Z2328 u125 125),Z3633⟩,⟨Z652,Z1539,Z2680,Z3895⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1917 34),Z2965,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4064,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1192,Z2207,Z3420⟩,⟨⟨Z497,Z4151,Z497,Z497⟩,(R u92 Z1429 92),Z2364,Z3690⟩,⟨Z694,(R u34 (R Z1729 u2 2) 34),(R u117 Z2733 117),Z3912⟩,⟨Z936,(R (R Z1979 u47 47) u55 55),Z3016,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4013,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z997 82),Z2064,(R u92 Z3117 92)⟩,⟨⟨Z318,Z4097,Z318,Z318⟩,Z1235,Z2247,Z3506⟩,⟨Z554,Z1479,(R u34 (R u18 Z2560 18) 34),Z3799⟩,⟨Z779,(R u34 Z1802 34),(R u127 Z2841 127),Z3937⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u117 Z1064 117),Z2117,(R u127 Z3260 127)⟩,⟨⟨Z401,Z4117,Z401,Z401⟩,Z1282,Z2303,Z3596⟩,⟨Z621,Z1512,(R Z2645 u123 123),Z3857⟩,⟨Z796,Z1867,Z2912,Z3954⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4050,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1161,Z2166,Z3353⟩,⟨⟨(R u65 Z447 65),(R Z4137 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u59 Z1361 59),Z2332,Z3641⟩,⟨Z664,(R Z1548 u86 86),Z2690,Z3899⟩,⟨(R u18 Z890 18),(R u98 Z1932 98),Z2990,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨Z247,Z4069,Z247,Z247⟩,Z1202,(R Z2217 u123 123),Z3434⟩,⟨⟨Z513,Z4156,Z513,Z513⟩,(R u92 Z1436 92),(R Z2376 u112 112),Z3729⟩,⟨Z707,(R u98 Z1739 98),(R (R u117 Z2747 117) u125 125),Z3917⟩,⟨Z950,Z2011,(R u63 (R u59 Z3024 59) 63),(R Z3993 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4017,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u92 (R u82 Z1007 82) 92),Z2091,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z332,(R Z4104 u103 103),Z332,Z332⟩,Z1248,Z2258,Z3536⟩,⟨Z565,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3823⟩,⟨Z783,(R u34 Z1815 34),Z2859,Z3941⟩⟩,⟨⟨⟨Z147,Z4036,Z147,Z147⟩,(R u18 Z1077 18),(R u34 Z2131 34),Z3319⟩,⟨⟨Z405,Z4122,Z405,Z405⟩,(R u18 Z1297 18),Z2311,Z3614⟩,⟨Z628,Z1525,Z2653,Z3868⟩,⟨Z817,(R u117 Z1888 117),Z2946,Z3959⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4055,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1179 u95 95),(R u59 Z2180 59),Z3380⟩,⟨⟨Z455,Z4141,Z455,Z455⟩,(R (R Z1393 u95 95) u123 123),Z2342,Z3661⟩,⟨(R Z668 u79 79),(R (R (R Z1629 u28 28) u31 31) u64 64),Z2695,Z3903⟩,⟨(R u82 Z901 82),(R u98 Z1942 98),Z2997,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4073,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,Z1214,(R Z2222 u123 123),Z3460⟩,⟨⟨Z522,Z4164,Z522,Z522⟩,(R u92 Z1440 92),(R Z2381 u112 112),Z3739⟩,⟨Z720,Z1746,(R (R u117 Z2752 117) u125 125),Z3922⟩,⟨Z960,Z2020,(R u63 (R u59 Z3031 59) 63),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,Z965,Z2029,Z3071⟩,⟨⟨Z307,(R Z4079 u103 103),Z307,Z307⟩,Z1225,Z2230,Z3467⟩,⟨Z531,Z1447,(R (R Z2458 u47 47) u64 64),Z3759⟩,⟨(R Z746 u47 47),Z1782,(R u117 Z2781 117),(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4023,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1012 82),Z2103,Z3221⟩,⟨⟨Z357,(R Z4110 u103 103),Z357,Z357⟩,Z1267,(R Z2275 u112 112),Z3545⟩,⟨(R Z591 u28 28),Z1502,(R u59 Z2614 59),Z3831⟩,⟨Z789,(R u98 Z1836 98),Z2898,Z3946⟩⟩,⟨⟨⟨Z177,Z4042,Z177,Z177⟩,(R u18 Z1094 18),(R u98 Z2148 98),Z3328⟩,⟨⟨(R u1 Z421 1),Z4127,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1322 82),(R Z2325 u125 125),Z3619⟩,⟨Z634,Z1533,Z2671,Z3878⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),(R (R Z2960 u123 123) u125 125),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4061,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1187,Z2200,Z3399⟩,⟨⟨Z486,Z4148,Z486,Z486⟩,(R u92 Z1426 92),Z2361,Z3684⟩,⟨Z681,(R u34 (R u1 Z1663 1) 34),(R u117 Z2729 117),(R Z3909 u112 112)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),(R u98 Z1950 98),Z3007,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4010,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z973 18),Z2056,Z3111⟩,⟨⟨Z314,Z4088,Z314,Z314⟩,(R Z1229 u86 86),Z2240,Z3495⟩,⟨Z546,(R (R Z1471 u31 31) u61 61),(R Z2538 u97 97),Z3763⟩,⟨(R (R Z750 u31 31) u47 47),Z1799,(R Z2805 u86 86),Z3933⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4028,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1046 u53 53),(R Z2112 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z378,Z4114,Z378,Z378⟩,Z1274,(R (R Z2299 u47 47) u61 61),Z3591⟩,⟨Z618,Z1507,(R Z2642 u123 123),Z3849⟩,⟨Z793,Z1850,(R Z2909 u128 128),Z3951⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4047,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2160 98),Z3341⟩,⟨⟨(R u65 Z441 65),Z4132,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 (R u82 Z1329 82) 92),Z2329,Z3635⟩,⟨Z653,Z1542,Z2681,Z3896⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1918 34),Z2977,(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4065,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1196,Z2209,Z3422⟩,⟨⟨Z498,Z4152,Z498,Z498⟩,(R u92 Z1430 92),Z2365,Z3697⟩,⟨Z695,(R u98 Z1735 98),(R u117 Z2736 117),Z3914⟩,⟨Z941,(R (R Z1982 u47 47) u55 55),Z3017,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4014,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u92 (R u82 Z998 82) 92),Z2070,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z320,Z4099,Z320,Z320⟩,Z1236,Z2252,Z3517⟩,⟨Z558,Z1481,(R u34 (R u18 Z2561 18) 34),Z3800⟩,⟨Z780,(R u34 Z1803 34),(R u127 (R u117 Z2843 117) 127),Z3938⟩⟩,⟨⟨⟨Z139,Z4033,Z139,Z139⟩,(R u117 Z1065 117),(R u34 Z2119 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z402,Z4118,Z402,Z402⟩,Z1285,Z2306,Z3602⟩,⟨Z622,Z1513,(R Z2646 u123 123),Z3860⟩,⟨Z797,(R Z1875 u53 53),(R u59 Z2915 59),Z3955⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4051,(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1176 u95 95),Z2170,Z3359⟩,⟨⟨(R u65 Z449 65),(R Z4138 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1369 92),Z2333,Z3642⟩,⟨(R Z665 u79 79),(R Z1552 u86 86),Z2691,Z3900⟩,⟨(R u18 Z891 18),(R u98 Z1936 98),Z2992,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4070 u112 112),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1205,(R Z2219 u123 123),Z3439⟩,⟨⟨Z517,Z4157,Z517,Z517⟩,(R u92 Z1437 92),(R Z2377 u112 112),Z3733⟩,⟨Z713,(R u98 Z1740 98),(R (R u117 Z2748 117) u125 125),Z3918⟩,⟨Z951,Z2013,(R u63 (R u59 Z3025 59) 63),(R Z3994 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4018,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1008 82),Z2093,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z4105 u103 103) u112 112),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1254,Z2259,Z3538⟩,⟨Z574,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3826⟩,⟨Z784,(R u98 Z1826 98),(R (R Z2880 u55 55) u64 64),Z3942⟩⟩,⟨⟨⟨Z149,(R Z4038 u103 103),Z149,Z149⟩,(R u18 Z1081 18),(R u34 Z2132 34),Z3321⟩,⟨⟨Z406,Z4123,Z406,Z406⟩,(R u18 Z1305 18),Z2313,Z3615⟩,⟨Z630,Z1527,Z2654,Z3873⟩,⟨(R (R Z826 u79 79) u112 112),(R u117 Z1898 117),Z2947,Z3960⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4056 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1180 u95 95),(R u59 Z2186 59),Z3382⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,(R u92 Z1421 92),Z2343,Z3665⟩,⟨(R Z670 u79 79),(R (R Z1630 u31 31) u64 64),Z2696,Z3904⟩,⟨(R u82 Z903 82),(R u98 Z1943 98),Z2998,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4075,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,Z1215,Z2223,Z3462⟩,⟨⟨Z524,Z4165,Z524,Z524⟩,(R u92 Z1441 92),(R u127 Z2420 127),Z3741⟩,⟨Z721,Z1763,Z2753,Z3923⟩,⟨Z961,Z2021,(R u63 (R u59 Z3035 59) 63),Z3998⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
