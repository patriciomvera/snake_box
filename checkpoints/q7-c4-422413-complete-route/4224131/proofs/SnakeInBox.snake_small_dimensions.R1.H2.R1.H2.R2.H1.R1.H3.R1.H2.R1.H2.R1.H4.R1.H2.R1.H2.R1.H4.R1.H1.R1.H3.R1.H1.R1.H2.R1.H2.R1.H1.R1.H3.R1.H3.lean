import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 136354877866086) (lf 548875) (lf 548875)) (lf 132503030849705) (lf 136904298930377) (lf 3440993)) (node (lf 954862087519248530) (lf 106115288719513) (lf 1612345298024710182) (lf 10469531676)) (node (lf 6862900449933387776138) (lf 1679555) (lf 134156727763122) (lf 117659421818926)) (node (lf 96218610196615) (lf 925775) (lf 3514795) (lf 827459))) (node (node (lf 11208351879) (lf 133602945163411) (lf 53332555817045) (lf 3244397)) (node (lf 87421443301511) (lf 102816351084699) (lf 13282196226605860028456) (lf 100066161770526)) (node (lf 19193389078) (lf 118210990497927) (lf 1693419988130267224) (lf 117659958689846)) (node (lf 11879653543) (lf 8929188018558074372242) (lf 3260709) (lf 123159127523406))) (node (node (lf 13624500363) (lf 12685058197) (lf 1008927827197329612) (lf 3416479)) (node (lf 7896026205551422750854) (lf 106115557187757) (lf 129758144512202) (lf 11678277678)) (node (lf 1008894837821505688) (lf 113813212455051) (lf 1024091) (lf 119859250413626)) (node (lf 102816082649227) (lf 48934106587159) (lf 3473719) (lf 133055269191766))) (node (node (lf 1812127763) (lf 101167352037526) (lf 8634112179769926238370) (lf 123155503644696)) (node (lf 50031738740763) (lf 12953559201) (lf 1974385) (lf 1876131)) (node (lf 1482915) (lf 15906480331) (lf 2040049) (lf 12885729344)) (node (lf 15906349229) (lf 66526426882133) (lf 3244363) (lf 131956428636256)))) (node (node (node (node (lf 1335431) (lf 136355146301546) (lf 1335431) (lf 1335431)) (lf 1080969475564880040) (lf 6241869907) (lf 3162467)) (node (lf 30238650343447) (lf 136901614297241) (lf 127008828350631) (lf 119857237147676)) (node (lf 103914386186381) (lf 1876169) (lf 68727597867093) (lf 15369355310)) (node (lf 127004935774343) (lf 102158438020455122562727954) (lf 3293449) (lf 15704342595))) (node (node (lf 13356032135) (lf 8929061900174174208146) (lf 68725718605853) (lf 3457393)) (node (lf 118207768879239) (lf 846779546229620890) (lf 136904835915977) (lf 13087522846)) (node (lf 87971601793174) (lf 127008023044231) (lf 16712114409) (lf 15369420854)) (node (lf 15637815465) (lf 6241820755) (lf 3162411) (lf 128656685744206))) (node (node (lf 113810124955787) (lf 1396146674501828646) (lf 1008927826794610844) (lf 86871619387416)) (node (lf 119309428007061) (lf 106115557138589) (lf 1941613) (lf 12483584058)) (node (lf 352291) (lf 129207314800843) (lf 942139) (lf 126456320278586)) (node (lf 6862972516324592599178) (lf 1540278906820018198) (lf 3375425) (lf 14630559834))) (node (node (lf 14161191059) (lf 35737953558569) (lf 860261) (lf 128653061865496)) (node (lf 102814874558611) (lf 869298094524989600) (lf 16175145137) (lf 16241279011)) (node (lf 1482925) (lf 1695823) (lf 1974465) (lf 131954281152576)) (node (lf 20267261990) (lf 66526963769429) (lf 3490127) (lf 15436914790)))) (node (node (node (node (lf 1597579) (lf 16107143280) (lf 1597579) (lf 1597579)) (lf 92487031319405306755432466) (lf 121510733439131) (lf 3424615)) (node (lf 47830836371475) (lf 4094124083) (lf 127558852591782) (lf 126454307012636)) (node (lf 121508719730837) (lf 1026937276964864194) (lf 136905641320629) (lf 133052584837166)) (node (lf 127005875298439) (lf 133605361361107) (lf 3359007) (lf 16241279043))) (node (node (lf 5033385995) (lf 4094107701) (lf 68725987057693) (lf 3252619)) (node (lf 118209782145171) (lf 68723839311931) (lf 9150634525732254580904) (lf 123155906297886)) (node (lf 88521357631641) (lf 14564270279) (lf 136905641238713) (lf 133053121708086)) (node (lf 25841543503883) (lf 14832804051) (lf 3457327) (lf 13825441870))) (node (node (lf 113811198697607) (lf 101717107957927) (lf 123709890961569) (lf 100065759117336)) (node (lf 972878684850667668) (lf 175926223011896) (lf 110016824868412175078228012) (lf 1335363)) (node (lf 1400995) (lf 8043708269824413548682) (lf 8389566573) (lf 136351925076026)) (node (lf 1417261) (lf 118211661586583) (lf 3506497) (lf 131956025983066))) (node (node (lf 12013756563) (lf 66524816023605) (lf 1908965) (lf 10201563160)) (node (lf 120409073885339) (lf 680003) (lf 7852679219) (lf 1015843)) (node (lf 1368103) (lf 113813011087502) (lf 3187075) (lf 13825065027)) (node (lf 792729753094504590) (lf 119311441764505) (lf 3293523) (lf 16242221170)))) (node (node (node (lf 1105927) (lf 133603213615283) (lf 120960977617050) (lf 3178857)) (node (lf 47832447049751) (lf 3959775259) (lf 66527500754985) (lf 136349911810076)) (node (lf 157232243359766) (lf 118211393167559) (lf 2039929) (lf 105565330604086)) (node (lf 8486322024707295297670) (lf 120410953375891) (lf 3522847) (lf 1015875))) (node (node (lf 11476787339) (lf 16443154611) (lf 121510733455517) (lf 3539321)) (node (lf 118209782145159) (lf 35738221912093) (lf 130307900334283) (lf 131951999451166)) (node (lf 123705863954585) (lf 1663051) (lf 16711884985) (lf 12482797626)) (node (lf 129204361732267) (lf 14564368533) (lf 3277107) (lf 15369683030))) (node (node (lf 927837190347636870) (lf 828762948696850582) (lf 1859683) (lf 13087473688)) (node (lf 17044376608779) (lf 21475369016) (lf 132507057627309) (lf 14362632278)) (node (lf 434217) (lf 630859) (lf 8389369917) (lf 113262583201856)) (node (lf 15906218155) (lf 118761685827734) (lf 3260741) (lf 15033213024))) (node (node (lf 29139004497941) (lf 106115288719541) (lf 57731273252903) (lf 95667980976156)) (node (lf 120407194820747) (lf 1728707) (lf 134706483585203) (lf 105564793733166)) (node (lf 56628540203047) (lf 6510207053) (lf 3326211) (lf 14630469699)) (node (lf 96218677297294) (lf 136903762043081) (lf 3490135) (lf 1876092))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15436054630) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 132504104607919) (lf 9150593986187843240136) (lf 3490145)) (node (lf 954862087519273109) (lf 136902151184567) (lf 128108608643271) (lf 13087506460)) (node (lf 8043492070650799079562) (lf 1745091) (lf 133605831098546) (lf 119858445107246)) (node (lf 127005338443943) (lf 925793) (lf 3547567) (lf 1876163))) (node (node (lf 13355835527) (lf 133603213598867) (lf 53332555817037) (lf 3285391)) (node (lf 100615985504407) (lf 103366643826858) (lf 136905372803303) (lf 102265185058846)) (node (lf 88521357615255) (lf 127008023109831) (lf 1693419988130267192) (lf 119858981978166)) (node (lf 12416524455) (lf 8929206032956583854226) (lf 3309861) (lf 13825253454))) (node (node (lf 7453250302387237781643) (lf 16443220149) (lf 1008927827197329564) (lf 3506557)) (node (lf 1253401) (lf 106115557187741) (lf 129758144512170) (lf 12214255651)) (node (lf 1008911880453079196) (lf 129207314784459) (lf 1024059) (lf 123157785346106)) (node (lf 129205167055019) (lf 1540279456911474758) (lf 3506487) (lf 136353804124246))) (node (node (lf 3422740499) (lf 100617260679318) (lf 8929260084949279064226) (lf 10201374744)) (node (lf 87421711769747) (lf 12953526449) (lf 202317723697256) (lf 15436374118)) (node (lf 1417385) (lf 13758980237) (lf 2040033) (lf 15369502784)) (node (lf 1433647) (lf 66526963769431) (lf 3342667) (lf 133055940280416)))) (node (node (node (node (lf 1597575) (lf 15704490090) (lf 1597575) (lf 1597575)) (lf 1080969475564863656) (lf 6241869851) (lf 3309923)) (node (lf 47830836387863) (lf 9150449853405433594024) (lf 127558852821190) (lf 123155772080156)) (node (lf 121508719730843) (lf 1745101) (lf 68727597867061) (lf 126455514972206)) (node (lf 100617059360903) (lf 120410953392339) (lf 3424537) (lf 15705071722))) (node (node (lf 145138219417606) (lf 1482805) (lf 68725987057749) (lf 3482023)) (node (lf 118209782161559) (lf 102816283967642) (lf 136904835915945) (lf 113260301500446)) (node (lf 87971601793166) (lf 7896134315035445444742) (lf 16712114393) (lf 126456051843126)) (node (lf 15637881001) (lf 7852433491) (lf 3244331) (lf 131955220676686))) (node (node (lf 113811198697611) (lf 1396146674501828630) (lf 1843297) (lf 10200834072)) (node (lf 119309428072601) (lf 106115557073053) (lf 68727060930667) (lf 12885426211)) (node (lf 417827) (lf 120410416439435) (lf 876635) (lf 128655343566906)) (node (lf 8633859947400709554314) (lf 119311441748167) (lf 3408193) (lf 15369715802))) (node (node (lf 10403111059) (lf 35737953558553) (lf 893029) (lf 131951596797976)) (node (lf 120407060603027) (lf 1597507) (lf 132506990739632) (lf 16241680498)) (node (lf 1876141) (lf 183623744045126) (lf 1843393) (lf 133053792796736)) (node (lf 166029410254886) (lf 66526963769369) (lf 3539279) (lf 15705350250)))) (node (node (node (node (lf 1335443) (lf 136355683172466) (lf 1335443) (lf 1335443)) (lf 102816619602099) (lf 121510733373595) (lf 3457383)) (node (lf 47832446984211) (lf 4094124075) (lf 127008761233574) (lf 128653330300956)) (node (lf 6936696433977169445004) (lf 1630279) (lf 134706483601589) (lf 136351119769646)) (node (lf 6715398561535624495238) (lf 120410819158163) (lf 3440927) (lf 16241942642))) (node (node (lf 9597722763) (lf 12416622771) (lf 123709890978005) (lf 3375481)) (node (lf 100615985488007) (lf 68723570860061) (lf 9150666052578913616040) (lf 15369224222)) (node (lf 106113677910173) (lf 15638012103) (lf 136905641107641) (lf 136351656640566)) (node (lf 90068884532266470469812234) (lf 16443416787) (lf 3506479) (lf 119861129461846))) (node (node (lf 113811198828687) (lf 101717107957911) (lf 15101304993) (lf 102264782405656)) (node (lf 972878685320454294) (lf 175926223011896) (lf 132507057873101) (lf 1597603)) (node (lf 1466531) (lf 8634004080183119200394) (lf 8389566557) (lf 12483264570)) (node (lf 4094009387) (lf 118761685926086) (lf 3522881) (lf 133055537627226))) (node (node (lf 14161240211) (lf 35737953443865) (lf 1941733) (lf 86871887822876)) (node (lf 102815008776339) (lf 811075) (lf 64329148424243) (lf 1335420)) (node (lf 30239724216359) (lf 13893189774) (lf 3195139) (lf 13826023502)) (node (lf 96768768688294) (lf 123709622509769) (lf 3359063) (lf 16643981413)))) (node (node (node (lf 2617434119) (lf 133602810945683) (lf 120960977551514) (lf 3211625)) (node (lf 87421443301523) (lf 103916399648939) (lf 66528037642281) (lf 10469998620)) (node (lf 157232243359766) (lf 127007486189767) (lf 66528306077785) (lf 12214362166)) (node (lf 1384489) (lf 133605092909203) (lf 3178789) (lf 1597564))) (node (node (lf 13624270987) (lf 12685090997) (lf 121510733389981) (lf 3187075)) (node (lf 6715326495144419672198) (lf 68723839311917) (lf 130307900334251) (lf 133051511095326)) (node (lf 123708011454623) (lf 99740291233316286277107722) (lf 1121530463204868280) (lf 13087752250)) (node (lf 102815948431499) (lf 16443482325) (lf 3326259) (lf 126458199326806))) (node (node (lf 7600842271574514024582) (lf 101167352135846) (lf 106993846205060452603936802) (lf 113259898847256)) (node (lf 32437673631771) (lf 175926223011896) (lf 1080994218402152620) (lf 14630469667)) (node (lf 10773348927599370633250) (lf 761933) (lf 68727329366077) (lf 117660629778496)) (node (lf 12685025453) (lf 118211594469526) (lf 3293509) (lf 15369764960))) (node (node (lf 46731190542357) (lf 101717107974297) (lf 1612345848116297798) (lf 100066027552796)) (node (lf 120409073901723) (lf 1859779) (lf 133605898215603) (lf 11677491246)) (node (lf 56628003266567) (lf 7583948877) (lf 3350935) (lf 14631329882)) (node (lf 106114751783085) (lf 119311441666201) (lf 3539287) (lf 128658296356966))))) (node (node (node (node (node (lf 1138823) (lf 131957099724906) (lf 1138823) (lf 1138823)) (lf 1080961229026328744) (lf 9150593986187708924056) (lf 3514795)) (node (lf 1237015) (lf 101717107875993) (lf 128108608643239) (lf 113260167282716)) (node (lf 51131384569877) (lf 1679561) (lf 2007157) (lf 123156980039726)) (node (lf 100616656707719) (lf 1728595) (lf 3383707) (lf 15435874371))) (node (node (lf 11208417415) (lf 6863008549520194945170) (lf 68725987057755) (lf 3375473)) (node (lf 118208171548823) (lf 103366643826842) (lf 132506789404873) (lf 105563719991326)) (node (lf 88521357615247) (lf 118211393151111) (lf 1693419988130136120) (lf 123157516910646)) (node (lf 15637749927) (lf 8929206034056095482002) (lf 3326245) (lf 15369617486))) (node (node (lf 94568470126730) (lf 16443154581) (lf 1008927827197264028) (lf 3383707)) (node (lf 10330573028832560988180) (lf 103916399665309) (lf 129758144315562) (lf 12215148598)) (node (lf 1008911880453062808) (lf 120410282221707) (lf 942187) (lf 12483076154)) (node (lf 129204361715851) (lf 1540279456911474710) (lf 3522871) (lf 14362312790))) (node (node (lf 5570453523) (lf 1515577) (lf 8929278099347788546210) (lf 15369175064)) (node (lf 102815008792731) (lf 12953526433) (lf 16175177961) (lf 15704809578)) (node (lf 1482921) (lf 15906611405) (lf 2040001) (lf 126456722931776)) (node (lf 166029410254886) (lf 53332287348761) (lf 3359055) (lf 136354475212896)))) (node (node (node (node (lf 1204363) (lf 133057014022256) (lf 1204363) (lf 1204363)) (lf 1466419) (lf 6107586587) (lf 3342691)) (node (lf 47832447000599) (lf 9150449853405299277976) (lf 127558852821158) (lf 10469810204)) (node (lf 103914654638229) (lf 1876173) (lf 112434676543674628493180980) (lf 128654538260526)) (node (lf 127005875364007) (lf 133605092925651) (lf 3490073) (lf 16107044931))) (node (node (lf 1138699) (lf 4094074931) (lf 68725987057741) (lf 3277173)) (node (lf 100615985488019) (lf 1548349) (lf 9150666052579048063176) (lf 117658348077086)) (node (lf 87971601760398) (lf 8486430125394151096454) (lf 16712114361) (lf 128655075131446)) (node (lf 1044936280432255142) (lf 5704933397) (lf 3359023) (lf 133054732320846))) (node (node (lf 96217938911367) (lf 1396146674501730326) (lf 193520556802136) (lf 10939990040)) (node (lf 828750302635278484) (lf 864795044384964764) (lf 68727060930637) (lf 12886237248)) (node (lf 811043) (lf 129206509461643) (lf 876603) (lf 131953878499386)) (node (lf 8633913990596238000266) (lf 119311441748119) (lf 3440961) (lf 126458467762266))) (node (node (lf 12013723795) (lf 66524816023607) (lf 958565) (lf 133051108442136)) (node (lf 102814874558603) (lf 581699) (lf 1990771) (lf 16643981347)) (node (lf 1876149) (lf 113813078204559) (lf 136355549806784) (lf 136352327729216)) (node (lf 97318524477583) (lf 123709622509781) (lf 3162451) (lf 16107044965)))) (node (node (node (node (lf 1597587) (lf 16241361010) (lf 1597587) (lf 1597587)) (lf 100617462112403) (lf 120410684874907) (lf 3506535)) (node (lf 30238650327047) (lf 4094124059) (lf 1908841) (lf 131951865233436)) (node (lf 8117414157133615939724) (lf 56630687948871) (lf 1103514964915290292) (lf 11677958190)) (node (lf 8486285992611741450374) (lf 133604958691475) (lf 3473695) (lf 16643981379))) (node (node (lf 11476770955) (lf 12685058227) (lf 123709890977997) (lf 3424633)) (node (lf 118208171532423) (lf 35738221977629) (lf 1925227) (lf 126454441230366)) (node (lf 123705863954589) (lf 15638143177) (lf 16712016089) (lf 12214829110)) (node (lf 102816082665643) (lf 14832836821) (lf 3522863) (lf 123159664394326))) (node (node (lf 783713206178758790) (lf 101717107859607) (lf 15101272225) (lf 105563317338136)) (node (lf 972878685320454292) (lf 175926223011896) (lf 132507057873069) (lf 13825761358)) (node (lf 1859747) (lf 8634058123378647646346) (lf 8389566525) (lf 12885450816)) (node (lf 11879686315) (lf 972895731106496662) (lf 3547567) (lf 136354072559706))) (node (node (lf 14161436819) (lf 66524816023593) (lf 2007269) (lf 10469269532)) (node (lf 120407194820755) (lf 1630403) (lf 63228563054643) (lf 100067235512366)) (node (lf 56628003282983) (lf 13893157006) (lf 3227907) (lf 14362001475)) (node (lf 96768768688270) (lf 136904298930391) (lf 3424599) (lf 16644874360)))) (node (node (node (lf 4764917767) (lf 102816619585683) (lf 120410617757850) (lf 3309929)) (node (lf 100615582834835) (lf 103916399648923) (lf 13282160193960349040680) (lf 10940039198)) (node (lf 157232243359766) (lf 113812943986823) (lf 66528306077753) (lf 13087719478)) (node (lf 3825541159) (lf 133605361344659) (lf 3195173) (lf 117661569302606))) (node (node (lf 11476885643) (lf 12416622741) (lf 123709890928797) (lf 3219847)) (node (lf 7895918115861830975622) (lf 68723839311901) (lf 130307900137643) (lf 136350046027806)) (node (lf 106113677893785) (lf 120410416455883) (lf 1024115) (lf 113262180548666)) (node (lf 129205167038635) (lf 14832803989) (lf 3359031) (lf 128657222615126))) (node (node (lf 1204243) (lf 101167352135830) (lf 106994141370980030466244642) (lf 117657945423896)) (node (lf 50029859676187) (lf 12953559225) (lf 1067481769849749676) (lf 14631067738)) (node (lf 1384611) (lf 893005) (lf 68727329235005) (lf 119859653066816)) (node (lf 15906250925) (lf 1777753) (lf 3342661) (lf 126458870415456))) (node (node (lf 99516339658901) (lf 136901614297269) (lf 1612345848116297766) (lf 102265050841116)) (node (lf 120409073868947) (lf 1459221260487196738) (lf 134156727894226) (lf 13087653934)) (node (lf 88859811084653856798556166) (lf 7584096335) (lf 3449251) (lf 15033172035)) (node (lf 132503030849709) (lf 136903762043033) (lf 3318163) (lf 131956831289446))))) (node (node (node (node (node (lf 1204359) (lf 133056611369066) (lf 1204359) (lf 1204359)) (lf 1080969475564880044) (lf 1794139) (lf 3539297)) (node (lf 30238247673875) (lf 136901614297257) (lf 128108608413863) (lf 117658213859356)) (node (lf 10478164998020038606868) (lf 1745097) (lf 68727597867123) (lf 11677769774)) (node (lf 127005875314855) (lf 63228026216531) (lf 3211529) (lf 15436636262))) (node (node (lf 13355901063) (lf 8929043885775664726162) (lf 53332555816989) (lf 3441009)) (node (lf 100615582834823) (lf 103366643761306) (lf 132506789404841) (lf 10603749406)) (node (lf 87421577519247) (lf 127007486173319) (lf 1693419987324829752) (lf 12214640694)) (node (lf 12416589993) (lf 5973385299) (lf 3211559) (lf 126457662455886))) (node (node (lf 96217938911371) (lf 1499191) (lf 995415378645057692) (lf 85772107743256)) (node (lf 119307817394325) (lf 103916399599773) (lf 129207784521898) (lf 12482723875)) (node (lf 319523) (lf 129206375243915) (lf 942171) (lf 15369453626)) (node (lf 129205167022219) (lf 1540279456911376406) (lf 3350935) (lf 123159932829786))) (node (node (lf 12013707411) (lf 35737953558581) (lf 827491) (lf 126454038577176)) (node (lf 120407194837147) (lf 12953460897) (lf 16175177905) (lf 16107462768)) (node (lf 1876137) (lf 1062970472097464460) (lf 1974497) (lf 128655746220096)) (node (lf 20267261994) (lf 66526426882073) (lf 3457359) (lf 15033401440)))) (node (node (node (node (lf 1335435) (lf 136355548954736) (lf 1335435) (lf 1335435)) (lf 63225878470707) (lf 121510733439179) (lf 3359079)) (node (lf 30238650327059) (lf 1531963) (lf 1044962122311188646) (lf 15369207836)) (node (lf 121508719763613) (lf 1876181) (lf 136905641320661) (lf 131953073193006)) (node (lf 127005338427527) (lf 118211795902611) (lf 3522845) (lf 16107724912))) (node (node (lf 2885902347) (lf 7852171315) (lf 53332555702301) (lf 3309941)) (node (lf 118208171532435) (lf 35738222026781) (lf 8855486620552901755048) (lf 119857371365406)) (node (lf 87421510402190) (lf 8486466154191170060422) (lf 136905641238745) (lf 131953610063926)) (node (lf 1400875) (lf 14564368595) (lf 3440943) (lf 136353267253326))) (node (node (lf 113810124955783) (lf 1396146124410372118) (lf 15101305049) (lf 95667712540696)) (node (lf 972865490711134356) (lf 1581121) (lf 68727060930605) (lf 548899)) (node (lf 1368227) (lf 129207314768011) (lf 745531) (lf 133053390143546)) (node (lf 8633913991695749628042) (lf 119311441649815) (lf 3473729) (lf 128657491050586))) (node (node (lf 14161207443) (lf 66524279136281) (lf 1876195) (lf 136349643374616)) (node (lf 120407060603019) (lf 614467) (lf 7852679251) (lf 16644333688)) (node (lf 1026919682631073954) (lf 13893189830) (lf 3162371) (lf 12885917760)) (node (lf 96218744414351) (lf 136903762043093) (lf 3277139) (lf 16108003440)))) (node (node (node (node (lf 873787397950750854) (lf 16644014200) (lf 873787397950750854) (lf 873787397950750854)) (lf 133602945179827) (lf 120960977617098) (lf 3539303)) (node (lf 47830836371463) (lf 3959840795) (lf 66528037642343) (lf 133051376877596)) (node (lf 1302559) (lf 12027736546106338197510) (lf 1117027413064843444) (lf 102266795671606)) (node (lf 8486322021408760414342) (lf 133605361377491) (lf 3490079) (lf 16644595832))) (node (node (lf 10403045515) (lf 12148170901) (lf 123709890977949) (lf 3449251)) (node (lf 118209782210711) (lf 68723839311925) (lf 7315742763) (lf 128653464518686)) (node (lf 106113677910169) (lf 127557845983430) (lf 16712016057) (lf 105565599039546)) (node (lf 96218878664843) (lf 16443449557) (lf 3162419) (lf 14362124374))) (node (node (lf 927828394254614662) (lf 100617327796375) (lf 123709823844512) (lf 10201096216)) (node (lf 1269787) (lf 21475369020) (lf 130307900154029) (lf 14362001443)) (node (lf 368681) (lf 1679437) (lf 8389500989) (lf 13087801408)) (node (lf 12684992683) (lf 118761685926038) (lf 3178821) (lf 14630748250))) (node (node (lf 7748434236364146507923) (lf 66524816023577) (lf 1892455) (lf 10940022812)) (node (lf 102815008776331) (lf 1663171) (lf 134706483716275) (lf 102266258800686)) (node (lf 56628540153895) (lf 113813011087502) (lf 3285391) (lf 14362894422)) (node (lf 96768768655502) (lf 123709622509721) (lf 3473751) (lf 1015909)))) (node (node (node (lf 10134610055) (lf 133603213631667) (lf 1810525) (lf 3342697)) (node (lf 118207768879251) (lf 103916399583387) (lf 13282196222757368004648) (lf 95668115193886)) (node (lf 19193389082) (lf 127008023060679) (lf 66527500640313) (lf 113261912113206)) (node (lf 7046897705) (lf 8043744303020015894674) (lf 3227941) (lf 119860592590926))) (node (node (lf 13624369291) (lf 16443187381) (lf 123709890863261) (lf 3391869)) (node (lf 7896026202252887867526) (lf 106115557187765) (lf 129207851638955) (lf 10604216350)) (node (lf 123705863938201) (lf 129206509478091) (lf 1024107) (lf 117660227125306)) (node (lf 129204227498123) (lf 1761367) (lf 3424567) (lf 131955757547606))) (node (node (lf 1543675923) (lf 828762948696850582) (lf 133606435250403) (lf 119856968712216)) (node (lf 50029859659787) (lf 12953559217) (lf 1080994217999302828) (lf 15033720928)) (node (lf 1417379) (lf 14832738507) (lf 14020088509751603462204) (lf 123158187999296)) (node (lf 12684992653) (lf 53332287348821) (lf 3162439) (lf 128657893703776))) (node (node (lf 117108525703317) (lf 106115288719529) (lf 1612345848116068390) (lf 105563585773596)) (node (lf 120409073868939) (lf 1646787) (lf 134156727894194) (lf 113261375242286)) (node (lf 100617059377319) (lf 794703) (lf 3482023) (lf 15033983072)) (node (lf 106114751783081) (lf 136904298930389) (lf 3375457) (lf 133056342933606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x134240cc39707a5 0x1eba268c35d08d6 0x206e40787e506fa 0x172440ec6450c1d) (w 0x16463228590903f 0x208e08e88218b92 0x1844412c6370b5d 0xe41b9482783ca)) (q (w 0x20ae32285c89053 0x19aa416c82105ad 0x20be40787e107d6 0x174a418c03900a9) (w 0x20ce16c85d38b06 0x16042e848358c2e 0xa9241bc59705b2 0x18dc31a483981ae))) (q (q (w 0x189a41ec5cd1077 0xdd241fc6350c6e 0x117c2454841803e 0x21161fd83109087) (w 0x18cc423c6450b59 0x1644319484983ce 0x18dc300484b8242 0x1482427c635109b)) (q (w 0x16442ff4851892e 0x1a8a42ac12110a7 0x191431948578a9e 0x15f431a852490b3) (w 0x217632285fe90b7 0x214423d881d0c65 0xe0c35c4851892e 0x21862e682d890bf)))) (q (q (q (w 0x1494431c6350afa 0x219e2bf861290cb 0x16b2434c221002d 0x21642de486b9056) (w 0x21b61a4841690b3 0xdba437c3d106dd 0x69425948718646 0x21d601d837490e7)) (q (w 0x21de04e822104b9 0x98a43cc3831009 0x21ee11085030912 0xdca1a0c3410621) (w 0xd2c20d887d806e 0x220641484c490ff 0x160c2cc4883869a 0x22160e181f88b33))) (q (q (w 0x972443c17903c9 0x211c3124889843e 0x223601083749117 0x1a52447c0d7054d) (w 0x1652448c7d1084e 0xdd2449c5b10c56 0x3cc15248958626 0x70c35148978446)) (q (w 0xe0c3a648998d3e 0x22760bc81e89137 0x98a44fc08504b9 0xf62450c48102e2) (w 0x15343a048a38152 0x3d420c48a58a96 0x12440d5825a914f 0x63c24848a9830e))))) (q (q (q (q (w 0x54c11180169157 0x16de31d85b6915b 0x922457c0b7025d 0xedc27e48b184da) (w 0xb4a459c38d07ae 0x8fc28b48b58562 0x20fe41f84e2916f 0x22e60fa803b0989)) (q (w 0xb5408f82ad1071 0x16142bf85c90b2a 0x4822d6c5ad0b62 0x8cc11248398112) (w 0x22f6172812c9177 0x123245fc13b0259 0x208409048c1831a 0x5a462c2d71187))) (q (q (w 0x5a463c7770db2 0x1bd438e86c5008e 0x232e30286029193 0x18ac2f348cd8ba2) (w 0x17a630285e88bcf 0x5a2bec57d0b7d 0x1d4a467c0eb01de 0x1d02468c7410a82)) (q (w 0x233e39d86c9119e 0x1b763bd86dd002d 0x233c07880e901da 0x1bcc3cd8016919f) (w 0x1d5c366801691a7 0x1b7c3bf80168d9b 0x1cec36480168dbf 0xbf42bd85dc8d93)))) (q (q (q (w 0xfc442248d58b4a 0x16c62bf85b0908b 0x40246bc5cf03d2 0x5a46cc011002a) (w 0x236e18886e18dc2 0x237617b82f9082d 0x149246fc6450b79 0x237c2e448e1907a)) (q (w 0x170a472c24d11c7 0x165c12688e78b02 0x23ae31b85f491d3 0x23be1e388ed8b26) (w 0x164a478c6450be5 0x239c12748f38afa 0x16bc0f448f58b2e 0x1c74362801691ef))) (q (q (w 0x160e2c185b48d8b 0x9b43e145b583d2 0x98a47cc75b0e42 0xf8c39948fb831a) (w 0x17fa47ec7250e42 0x190431f48ff91e2 0x16062c085968c7f 0x1f922cbc82b0be5)) (q (w 0x1906392875f04da 0x3dc415c0490255 0x1c540fd816e9203 0x16e2481c7f90de6) (w 0x15de2d082110aee 0x240e48181ff0e29 0x1b663dc86d902dd 0x5ba482c5d705f9)))))) (q (q (q (q (q (w 0x1692379c7f90de6 0x106a2bdc15b0af6 0x11c09545a58696 0x242604d8128920f) (w 0x3fc153490b81e6 0x243e23a84fe921b 0xf4151491188de 0xaaa48ac2a51227)) (q (w 0x233416b49178072 0x246e07d812e9233 0x1b3248ec39907ad 0x54c131491f8092) (w 0x3cc36e4921829e 0x7ca491c0fb01ee 0x11c09749258386 0x1d62494c0f7124f))) (q (q (w 0xbe41ed491f923e 0x70c262492b85ea 0x24be029812e925b 0x130a498c071002d) (w 0x235c16b493388be 0x24de07a8128926b 0x140a2f2c6450bc9 0x23cc08c493988be)) (q (w 0x200c25188108233 0x24f619183749277 0x124249fc5e70b29 0x16fa4a0c183094e) (w 0x44404045bf904a 0x152412c241077a 0x250e1ba836f0076 0x4824a2c2f5065d)))) (q (q (q (w 0x153c3e7494791de 0x105a452c8a50e96 0x63424849498696 0x25360c681f89297) (w 0x150c35d821f0d45 0x1a6a4a7c6bf0a7a 0x7e24a8c2b1055e 0xaf438a49538382)) (q (w 0xbec24949558cf2 0x20dc090495785ea 0x1b0437e801692b3 0x24ac490801692b7) (w 0x1dcc36a80169243 0x8de11b80808dab 0x2576237847509f9 0x257e0f488930241))) (q (q (w 0x65226cc4d909d5 0x84c1514961829e 0x87412e4963857e 0x18a24b3c09d12cb) (w 0xf8c389457f8afe 0x10a43e346298e02 0xcda214c68b0fce 0x7842624969894a)) (q (w 0xc9c1ba496b83ae 0x235e46b82d892db 0x25be19c83850839 0x25c62c285c905b1) (w 0xdd2445c88b09c5 0x1441ba4973864a 0x4a24bbc32512eb 0xa2a4bcc0a50262))))) (q (q (q (q (w 0xdba4bdc16302d2 0x1f324bec2f505ee 0xdda4bfc72302f2 0x18cc2934981864a) (w 0x26161c187be9307 0xdd24c3c47309b9 0x8ec1524989804e 0x172416a498b8466)) (q (w 0x16fe2df81ea931b 0xc2cd863b0add 0xfac292498f82b6 0x264e42c85249323) (w 0x2656404826d0ecd 0x265e0f3886b05ad 0x15be2b8856f0005 0xdd22b8c34b06e5))) (q (q (w 0x262409749998052 0x26762d881e49337 0x216612688590a4d 0x16162de85851319) (w 0xb5a0e6c1d50399 0x26640fc498d8562 0x26861d88448933f 0x92c4b8c9710b79)) (q (w 0x269615682d49347 0x19ba4d3c10f0289 0x1be24d4c26b04da 0x10624d5c6f504da) (w 0x9bc29249ad81f6 0x26461378990935f 0x118a4d8c1790901 0x4b2231c15508de)))) (q (q (q (w 0xfc26349b3809e 0xd241bb49b5807a 0x26e61c087e0936f 0x26ee01c803b098d) (w 0x1eaa4dec26d05b1 0xe0c33549bf8706 0x270e13686a49383 0x10724e2c9bf0f41)) (q (w 0x4a24e3c0fd0732 0xc641b749c980de 0xb54471824a9397 0x46608c824a939b) (w 0x10624e7c26f0112 0x76c0fa49d181fa 0x6840fa49d383ae 0x275e1c1880c93ab))) (q (q (w 0x276617b82f90839 0x17b62eb863b0bd9 0x256a4edc13b0251 0x10724eec04f00a6) (w 0x125429349df8692 0x278e137876c93c3 0x4ba4f2c31b0915 0xf624f3c04f004a)) (q (w 0x105409749e98632 0x27b61c0876893d7 0xf5a4f7c3970839 0x18dc308445188a2) (w 0x222e44581e88c23 0x27c64b081a304b9 0x106a4f9c32306ed 0x10d418849f5886a))))))) (q (q (q (q (q (q (w 0x27e621a841693ef 0xf6a159c2b30cfd 0xc424fdc0250052 0x14c1b949fd876a) (w 0x1d64027891e93ff 0x280601483d8923f 0xf5a228c4510831 0x3d40974a038662)) (q (w 0x281e0b4820a940b 0x28261f683f30621 0xf5a505c32507b5 0x10041884a0d882a) (w 0x283e0b1828c8803 0x27b2508c3b10621 0x28563ac8a138ace 0x81a50bc43313ed))) (q (q (w 0x4aa103c20902c6 0xcf41b8420988a6 0x286e28285229433 0x12321b8c01f06e1) (w 0x16c40f34a1d8326 0x28860298376943f 0x98a511c1a312c1 0x193400b4a2593e2)) (q (w 0x90c28b464d8cb2 0x5760ae8016944f 0x1f42514c45909fd 0x87c1314a2b8702) (w 0x28be10f82aa945b 0x56a518c2c1054d 0x16fc12748d591aa 0x118623784609467)))) (q (q (q (w 0x113251ac3310655 0xc2c2224a379232 0xe5c1eb44438886 0x28e61c0870e888b) (w 0x21144514a3b8dfe 0x28f61dd84fc9147 0x242a51fc3910832 0xd241b74a418272)) (q (w 0x35c21b84189487 0x164c16a811d12aa 0xf942264a458b9a 0x280e50183da948f) (w 0xf122bbc57702b5 0x145a524c11d11da 0x292e28083d7076e 0x293608e88530899))) (q (q (w 0x293e20e835f0831 0x140a528c08b0239 0x12242314a53843e 0x85610a825c94ab) (w 0x106420b803f06a5 0x92c479812094af 0x296e15e82d494b3 0x1372470c8e105a9)) (q (w 0x3ec15244dd86ca 0x1254282852094bb 0xaaa52fc48b09fa 0xffc2004a61897e) (w 0x191431284e28803 0x8e412182a294c7 0x22c1f288ee94cb 0xc8c1ed4a6794a2))))) (q (q (q (q (w 0x27564ea81f894d3 0x21f2535c56b0599 0x87c27f487d807e 0x29be073812a94db) (w 0x150438883970e05 0x13542594a718a7a 0x29ce289850f02de 0x17e253ac37d0e09)) (q (w 0xab415348e791ce 0x23ce479824a94ef 0x21362fa884d0899 0x23b40904a79878e) (w 0xdf43874a7b878a 0x23be477811c94fb 0x150438a4a7f8132 0x2a0e0e38a2e9503))) (q (q (w 0x61c542c4a70919 0x17762ee82fc950f 0x2a260c2828504c1 0x472545c5430e29) (w 0x107c2264a8d81ae 0x137c0c48a84951f 0xa42464a8582de 0x58c539848b1523)) (q (w 0x117c27e8513150a 0x21f41554a738616 0x2a4e43e82a6950b 0x11342dec85d0b79) (w 0x124097485d8496 0x1bd44d5885c952b 0x2a5e540870290bb 0x17e254cc3830e1d)))) (q (q (q (w 0x71c45645f98c0a 0x11ec531860e9537 0x159c3874a63892e 0x340e44a9d8702) (w 0x150c37b4a9f844a 0x1c400b80ff1543 0x1c5428086c10dfa 0x2a5c20e84170776)) (q (w 0x1b41a680169547 0x2a961e983d7065a 0x1062553c5410e05 0xeec54b834f1262) (w 0x1bf436084fd0a06 0x296a551caa30972 0x19e4554c6070ba6 0x4c422686f91356))) (q (q (w 0x1bfa555c129026e 0x17542e24aad86fa 0xf4c01383d68b8b 0xdcc011836e955f) (w 0x2ace2b08a989563 0xc941b84ab58c52 0x29d437f43719416 0x1c3c5588aac94eb)) (q (w 0x2aa6554844c956f 0x12bc37c853b04ca 0x1c2426f81630aca 0x2ae62b087150cf2) (w 0xb5255bcab70e09 0x190c23d855f0a3a 0x180c30285d10c2a 0x255437f844d062a)))))) (q (q (q (q (q (w 0x2adc2b486f91562 0x1c4c38287150992 0x2ad4382870b1572 0x2abc27e870108b2) (w 0x10cc1da83bb0e0a 0xc2c20b841f0872 0x238228eca971546 0x26ac11280f112aa)) (q (w 0x1bda321c6f90d82 0x15a4321821f1516 0x143c389862914fa 0x29f600385050a26) (w 0x1a7c31b80991489 0x89429180fb0c6a 0x1be436086f51356 0x291410f8aa0948b))) (q (q (w 0x159c2b5870f092e 0x1c543808a7d0e0a 0xedc2878aaf0e26 0x28fc37f85050a26) (w 0x12e41a484fd0a06 0x1c3858a970a3a 0x284555451d9546 0x29f615081c8948b)) (q (w 0x164c5478a8d0831 0x17d432286370bfe 0x17d604c83c70be6 0x2914327808d14f1) (w 0x1a7c07d8419083e 0x24c22fac6f50bea 0x2a5c51f8417007e 0x29cc27e85030776)))) (q (q (q (w 0x1c24360851d08be 0xcb41e9451d8dfa 0x2ac41974931955e 0x2916556832f86de) (w 0x147418884d31531 0x722539c7090dfa 0x1c4a545c0391536 0x131c22c856314c6)) (q (w 0x1c3c37e86c11516 0x26ac2914a638e16 0x19142b5863304b6 0x59423d81950c1e) (w 0x1c4c45b8517092e 0x140c28284590ac6 0x2ac41898a630a02 0x1c24360836f06e6))) (q (q (w 0x1c1451d870b0e1e 0xd8426984d714e6 0x147438486fd0622 0x944b041958992) (w 0x28ee12d825d0c1f 0x183a531c3810dfd 0x183e12d825d02ca 0x2a7a539c03d14f9)) (q (w 0x123401481871536 0x5bc28b84ab0916 0x13f428184c70472 0xd8426b819508be) (w 0x1c24360851d0622 0xe0c38241958dfa 0x26408e451d8e1e 0x1c3c1cb8a4494fb))))) (q (q (q (q (w 0xe44188836109a6 0x1bf40ca8a810e06 0x175a522c7050e12 0x175e17e86090c76) (w 0x1c54538832f14c5 0x1c3c0ca86fd06c2 0xc441c88a9694c7 0x298c0ca86fd14e3)) (q (w 0x291652285670e12 0x14342ed85fd0c5d 0x125c23d462f85fa 0x2a360d3826094c7) (w 0x2a3e30088eb0789 0x97254cc27f04b5 0x135c0b74a9f80de 0x2a8e1d985110622))) (q (q (w 0x1232555c1c9098d 0x85c27f4ab5830e 0x29cc20d4ab78a22 0xd841b284d7098e) (w 0x29ce22f83910622 0xf42468189002d 0x2a8c263841b0956 0xc4427f836106ca)) (q (w 0x1c0c1c8839d14e6 0x1bf438486c11502 0x2a8e522845f032a 0x122c24680290655) (w 0x2aee19384929573 0x124a545ca8b06e5 0xa92439c48b10e6 0x12cc5484abd8486)))) (q (q (q (w 0x145c01e8165002e 0xd9427f84c70836 0xe741888a7306c2 0x21cc54087030722) (w 0x1bf438486c11546 0x29ce522845f032a 0x5c1a68a8b098d 0x22342494a8b88be)) (q (w 0x117c5458aa3864e 0x2aae1a88aaa9517 0x1419581930925 0x5bc10b82191556) (w 0x2aae22f8ab9094e 0x135437e86c11515 0xe341d984ff1556 0x134c18883950722))) (q (q (w 0x1c243608a7309aa 0x291422f81950dfa 0x29161418260832b 0x27e2539caad0e1d) (w 0x2a2e38189f98686 0x1012257c1a5095d 0x2aae1e983db0156 0x145a2edc5db05f9)) (q (w 0x2afe27e85030472 0xc4428e85411515 0xb52545c7090dfa 0x26ac16a4ac184ee) (w 0x2a2e54587149587 0x2b0e2e88a2d1585 0x2b0a562c4b109d5 0x150c30186f70c0a)))))))) (q (q (q (q (q (q (q (w 0xf74202844d0152 0x15843898aaf13f6 0x19e438a82bd083e 0x105c21a87050876) (w 0x1c0c1a185690df2 0x1c2437e83111502 0x5a452546039516 0x3f4038806b0392)) (q (w 0x180c00b4a4b807a 0xf436085611496 0x2a2c0ca84c5149e 0x1c2437e83110686) (w 0xbf2301ca810e06 0xeb41c485ed8bda 0x41c1e183c700be 0x1754322858f0be6))) (q (q (w 0x113418a86070bfe 0x1c0419786290dfe 0x1c1437c82bd0c06 0x10d438a85690cf2) (w 0x105c06b841f0876 0x13b438386fb149e 0x1c0c2b0834306ae 0x1bf41888a8b1502)) (q (w 0x5a02fc70b0e12 0x24c40368aa51102 0x1072083c3d7155e 0xa84550435781fe) (w 0x163e262841d075b 0x1c542c783491559 0x1c14387850f0a02 0x2a0438185630ac2)))) (q (q (q (w 0x92a2eac05f032a 0x87c37a85f38132 0x180e10685430dee 0xcba322c3ed1261) (w 0x1041a84707897e 0x1132440c4c30982 0x1c3a525c4250c02 0x41a545c70b14c6)) (q (w 0x14040ca86fd0d82 0x26ac301869e820f 0x18ac10f80fb0b82 0x2a2c2a186130dee) (w 0x106443686ff062a 0x159c2b584330e2a 0x13f422c85010e16 0x1bfc1a4832e8c07))) (q (q (w 0x87c2fa88ac8c27 0x163c1a785430dee 0x17d638186fd062a 0x1c1431487150c26) (w 0x65437e85010c06 0x1c2c2ea871300be 0x180e3808a810e06 0xb340b181db1589)) (q (w 0x12fc37b82a301e2 0x1c242fa85030a86 0x1c542ea8713032a 0x2a0438185690e16) (w 0x1c14314837d0e1e 0x106443686ff153a 0x180c28983bb082e 0x2a0438185d500be))))) (q (q (q (q (w 0x21b449845f58e02 0xfb61f684330c07 0x2a0438185f514ea 0x184e38786fd00be) (w 0x184c1a4858f0e29 0x14045408703032a 0x2242a9885c8b1f 0x3ec37a86430d3e)) (q (w 0x150c37b8219043e 0x211420c864f00e2 0x1c2449883dd076a 0x1c54106830b0dfa) (w 0x21b41da81068c27 0x14042c785690c26 0xfb438285d50e26 0x17c54087030bea))) (q (q (w 0xeec30141078dfa 0x1c0c2fa8107076e 0x17e02f86fd1502 0xa92083c04f06e9) (w 0x12cc55c43ed8586 0x5c0e48aaf02c6 0xd4420c80710542 0x12cc50e458f8082)) (q (w 0x5c0e4822102c6 0x163c2eac327115a 0xedc1dd850f10e6 0x10428184fd0616) (w 0x1bf438486c10ace 0x163c2b18abe8b1f 0x24cc22f84c10e12 0x29ca2c7c19500be)))) (q (q (q (w 0x1c2436088730baa 0x28fa2eac0410dfa 0xd4438a8503075a 0xeb618580410dfa) (w 0x149419388691355 0x292c31b863514be 0x140c37e86c10c52 0x17d638984fd0a0a)) (q (w 0x17d4301c32307a5 0xeb41a487030ad2 0xedc28787150baa 0x13f428189330082) (w 0x17c0ca845f0982 0x2afa1d6c58f0e0a 0xc4419f8a730ac2 0x1c242c78705075a))) (q (q (w 0x17c22f84c10dfa 0x9dc470405f832a 0x163e13582d8875b 0x8da231c2fb08c5) (w 0xbd452a406780ce 0x11860aa8460846f 0x64a114c1530451 0x53c0cc4193829e)) (q (w 0xe7e17c839e8333 0x119228ac4750a29 0xbd4195446582aa 0x89e0a982268657) (w 0x7221d1c2f90745 0x5440e541c982a2 0xd4617b83508397 0xe921d0c2f90741)))))) (q (q (q (q (q (w 0x53c0cb43a585f2 0xcb617a832c832f 0x22da112c1530449 0x11d428b45d588ea) (w 0x73e0a881ce8a2f 0xd4a1aac2f706a9 0x11c4256435385ee 0x12ce23884b2895b)) (q (w 0x136a26fc47309bd 0x11c425844db88e6 0x17d60a988ba8963 0x732309c04913b9) (w 0xbd451a41cd82a2 0x18d61dd8a268c57 0x143224ec4690939 0xbbc19d450d88da))) (q (q (w 0x6ce0a481b28677 0x128224fc469093d 0x52c10844a188d2 0x84617883888297) (w 0xc5a0bec14702f9 0x53422d431785da 0x5360a6845c8713 0xa22dc0a71511)) (q (w 0x15cc001445d8af2 0xe2ba80028ae7 0x56a2bac59b02b5 0x167c0ad45798b3a) (w 0x16762d0815a8b37 0xbf20adc5a302b5 0x18dc2c542fd8bb2 0x1636302858c8b17)))) (q (q (q (w 0x177a2cfc63b0c11 0x18ec2d445a18c76 0x15ce31e85728b47 0xa2bcc63d0af1) (w 0x18c42cd40038c62 0x1676311859c8b37 0x162217ec62305f9 0x17f42f845898bfa)) (q (w 0x17662fe85da8b53 0x11722ddc5c70b75 0x53c00b445d8b8e 0x5860b08016829f) (w 0x5a0aac155002d 0x54c00b415182a2 0x57e0af801682a7 0x5a2e3c6d1002d))) (q (q (w 0x1b8c00b45db8d3a 0x17c637580168bbf 0x5a2fec6e7002d 0x1bbc00b46058cee) (w 0x5e37280168c13 0x5ba004c00902dd 0x4c0b7400f801e 0x5be369816e8027)) (q (w 0x5321c4c2f30711 0x119c1c4414d85e6 0x536233814c8713 0x1182233c7830dc1) (w 0x11bc232462385f6 0x18c623a863488cb 0x171a0aac2fb02a9 0x1e0c0b745c785d6))))) (q (q (q (q (w 0x176e35485da82df 0x17c22efc7870bbd 0x1e3c2fe45f18f26 0x181634186048bfb) (w 0x5a304c7970c11 0x29c402f40178f16 0x176231ac7090dfa 0xe44ad43e187c2)) (q (w 0x182c0a6463786e6 0x6f402283668c77 0xf42a186f701e2 0xd0c26284350836) (w 0x18d40ca8a970e2a 0x18d60c88224808b 0x1d40a98329073d 0x190e12985f48c7b))) (q (q (w 0x54a33bc53f0e29 0xb5234ec00f0012 0x22452c46c1855e 0x1b4e01e81ca8da3) (w 0x1b86003806f1449 0xaac15281d70395 0x1b9600680730dc7 0xcba373c08b0241)) (q (w 0x19dc38646eb867a 0xec451e4045808a 0x13fc1d985028cef 0x1bd604c8a588ddf) (w 0x1c2e1b5893f023d 0xd52387c11f0d3d 0x1e1e1ba836f0076 0x48404b809108b9)))) (q (q (q (w 0x21a615d857a90bb 0x256a45bc95505ad 0x2b40aa48bb92da 0x1d41cf49dd8166) (w 0x289e48a81ca943b 0x47a51ac0390395 0xb5451ec5c90b22 0xb6441e85269497)) (q (w 0x28a61068a28907b 0x295611080ad04b9 0x292252fc19112b5 0xca41ed4a718116) (w 0x29d62e982d494e7 0xb62540c82105a9 0x76426f4a898b2e 0x130454ec4c7152f))) (q (q (w 0x2a9604683c49543 0x1872556c021029d 0x22c53d4ac38bb2 0xec4ad4ac587ce) (w 0x21f4558895a958f 0x133446a4ac9882a 0xd2455044cf899e 0x2a8606b8a7c91ab)) (q (w 0xf6a370c0750dc1 0x67c24e4acb8046 0xf4c03783a2959b 0x12942454acf87b2) (w 0xc7c2454ad1863e 0x2b4622f8ad095a7 0x2afa2d4c5a90c15 0x117c2604ad588be))))))) (q (q (q (q (q (q (w 0x2b6605583d895af 0x2b362908acd0a49 0x130256dc0eb12b5 0x29ca56ec4d30686) (w 0x15ec30f4a738172 0x27bc07784488c3f 0x2b86466844c95bf 0xc1c02f4ae385aa)) (q (w 0x2b7a572c70915aa 0x17c1a78305060e 0x3bc4f74adf872e 0x12444b38a5e95cf) (w 0x14942908265092a 0x2ba61a7841a94bf 0xc1426f4aeb81fe 0x2b5c263819503b2))) (q (q (w 0xf42634aed88be 0x1232577c34f0836 0x1132578c4930666 0x264090485590aa) (w 0x2a3e547844c95e7 0x2bd628b85d50c1d 0x145a57bc2af146d 0x10c42264af98486)) (q (w 0x2b5c1af888095f7 0xca41ec488188be 0xa9c11a822695fb 0x92a580c2ab15ff) (w 0x86427f4b0389e2 0x2c1e07682a6960b 0x1cc1d04b09838e 0xe141e14b0b8836)))) (q (q (q (w 0xdfc2b38704961b 0x1b9603a86e4961f 0x1be251ccb0f1471 0x6f426f48b7916e) (w 0x22de21b88b6961f 0x2c3e2638b0f0981 0x2c4616081bd054d 0x2b3e183831f159d)) (q (w 0x96a589c21f1229 0x10e41884b15843e 0xd9454b44398876 0x2bf254bc4c1098e) (w 0xc841ec4b17816a 0x122c01481929633 0x8cc1144b1b891a 0x130258ec26304c2))) (q (q (w 0xfbc1884b1f89a6 0x12a456943ef87f2 0x2c8605c8afc95a7 0x105a591c5e30675) (w 0x3ac20c4b0b9616 0xa9c0388226964b 0x8741314b278546 0x2cae1ce85029653)) (q (w 0x472596c8330c0d 0xd8420b4b2f8112 0x87c1524b3186ca 0x144410c85009667) (w 0x175e2eb814c966b 0x287627e8a1d09fd 0x15d259bc21f1475 0xdba59cc14d0b3e))))) (q (q (q (q (w 0xc2c5854b3b867e 0x122a59ec8d5152e 0xcc41974b3f8646 0xebc4364b4186de) (w 0x2d1619e88709687 0x722309c6130e1d 0x21041ec470f83b2 0xd2c1b74b47864a)) (q (w 0xeec1d9886c9693 0x2a961f28aa49697 0x2cf2559cab30e09 0x10e420d4b3d8692) (w 0xf0c00e8316969b 0x20a4263401d878a 0x2d0a5a8c34d169f 0xc6c1b74b43876a))) (q (q (w 0x2d561a4887096a7 0x2b2258fc33f163d 0xd24436841b00e6 0x2d5e29e87149593) (w 0x213c2264b598e22 0x12640bb847c909f 0x2d7618c805e96b7 0x17c5afc3950621)) (q (w 0x1bf4193831b12b6 0x103408e4b618e12 0xd7c4fe440d878a 0x2bb61a48aec96c7) (w 0xc1c56f8adb0891 0x21b41b8841d060a 0x2b6e1cb834900be 0x2b7e06b80fd0c25)))) (q (q (q (w 0x2d9628289ab0a49 0x2b7e1bb8adf0839 0x193a5b3c4950921 0x14944d5827714be) (w 0x2b7c1a585010a0a 0x297e37c8a390dfe 0x1c0a56fc9ab05b1 0x14fc2a0870d15da)) (q (w 0x3fc5414aed8e2a 0x2dae1a6837296d3 0x2db61cd80b107ad 0xe345b7c50f09f9) (w 0x2d765ae83d296e3 0x2dce1ce80fd0839 0xc6c18883af00bd 0x1bf422f8843163e))) (q (q (w 0x2d1c31b4b758e12 0x2d741cd8195098a 0x18de1cd83d6832b 0x1c4a5bbc53f0e19) (w 0x842494ab39566 0xe3402f4b7992b6 0x2dee38486fd0622 0x2ddc38a8adb154d)) (q (w 0x1c5451c86ff16b2 0xc14185840295b7 0x2145168ade96fb 0x263437b4adf8df2) (w 0x15a437c8adf0def 0x1e1c1898489078e 0x23c451c86ff080e 0x184c45d4adf8e2a)))))) (q (q (q (q (q (w 0x252420c80d700e2 0x14045728adf0e06 0xedc1da83af09fa 0xf7428c8a390dfe) (w 0xe741118a5e8c27 0x1be41a5895b0dee 0x15a41b787870042 0xcc45ba849106ea)) (q (w 0x2d643098403094a 0x1c5451c86ff0a3a 0x146456d8b7d0e02 0x181c2cc85d31566) (w 0x1134300883b0bfe 0x2a9a201c3dd0e0a 0x28e437f86138692 0x100c5a08b770e2a))) (q (q (w 0x1c5451c86ff0dfa 0xc643c3440395b6 0xcfc5bd4787860a 0x2b1c1b74195832a) (w 0x65418c8b4706ea 0x1bfc5bb8b5d0736 0xdd20cac7151472 0xc445b0839516f2)) (q (w 0x1bf422f8b1f16a2 0xcba02fc05f0e12 0x1bfc37e805f0c26 0x98c5b2405f9472) (w 0x17c5bb47098a02 0x12944f2405f8e2a 0x88c15548bb88be 0x1bfc309836e92b7)))) (q (q (q (w 0x972309c7151472 0x279610f85010baa 0xab44aa8b091159 0x26ac0cc82d50e12) (w 0x1be428c86fd13ca 0xf0c04283850dee 0x184c189831d078e 0x1bfc18387151176)) (q (w 0x2ddc37c88f11472 0x18042e9883b0ad2 0x1c5422686070bfe 0x17c28c86290e02) (w 0x2d643828403032a 0x284202fcab30a3a 0x107c564419586be 0x100e51c86ff00be))) (q (q (w 0x1242309c39d1649 0x100c5bb4629864e 0x1c1438a84250e06 0xebc1d1405f80be) (w 0xf6403786028747 0x1ac53444038646 0xcd443946f780e6 0xc741ba46fd8916)) (q (w 0xe1e1c383c48e13 0x4a245dc8ad0549 0xc6440c4955815a 0xc4c40f8a8a9357) (w 0x23541b78459116e 0x1c343818ac90692 0x1c4c29f854115da 0xc142b585670ac6))))) (q (q (q (q (w 0x17c5ab8711008a 0x17e38a8a390dfe 0x10041fa84351615 0x1bfe18c83d28803) (w 0x12ca386c0a30259 0x133a389c3350352 0x21ca267c50b0a12 0x5a426f471588be)) (q (w 0x1bc0a748b78a2e 0x63c23049e5804a 0x4ba230c1c303ee 0xdfc38f4a11816a) (w 0xf6252fc7251473 0xe0c3924a8b864a 0x1c8c1a4872c954f 0x6ca559c5410a7e))) (q (q (w 0x1c8a2d1c5750b46 0x3dc07c87170a9e 0x106c1a58a38958f 0x1cd251ccac7083e) (w 0x14f439a4ac98a7e 0x1c841cb873115b7 0xd3c20e8385078a 0x4bc0428ac90e5a)) (q (w 0x11342ff88f1158e 0xa9c38b4adf9472 0x79c16b8293055a 0x160c56f88c90072) (w 0x28e422686070ba6 0x1cba464c6c5158e 0x150439a4a398706 0x232456fc723158f)))) (q (q (q (w 0x131427381f49193 0x2bb60e284c495cb 0x1cba592c1c1054d 0x1c945a0c5670702) (w 0x2d6638f8b5786fe 0x150438b80fb0e45 0x6bc0f34b5d8a86 0x2d961fb83d896c3)) (q (w 0x1c925bac3810e3d 0x13c5ac4b7786fe 0xd241ce841c96f3 0x14f4391872d0e62) (w 0x27225bdc5410a7e 0x2dfe20d841d08a6 0x1b1439a8b5d16f5 0x2de45ab871f0092))) (q (q (w 0x2aa62188aa896af 0x28da5bcc5010e61 0x1cba5bdc2bd0862 0xdf43974aa7954e) (w 0x1c942b48a389703 0xa9438b4a398ad6 0x1cca5c1c2ad0562 0x2943284b8584ee)) (q (w 0x2e260e182aa970f 0x1ccc47e83eb170d 0x117c2634b878896 0x2e361ba871e9717) (w 0x2de25aecb5d0e69 0x2e325bcc5050a0e 0x2d74097802706fe 0xdd45ba4b8d96ae))))))))) (q (q (q (q (q (q (q (q (w 0x2e3439285670e5e 0x2d5c5ae812f004e 0x1b45bc852496eb 0x1c8405f83e700de) (w 0x173441d8b75025e 0x158c399827705b6 0x1cd415e81390ca2 0x4d433d8a390e32)) (q (w 0x2de65ab8b5d0256 0x1c8a5c6c1c70555 0xd2c3968b8f8a96 0xe0438f837316d6) (w 0x1cbc5bc80af0d8a 0x2d5c5ae812f0ace 0xd2c5c74b7996ea 0x10944538722971f))) (q (q (w 0x1bc5bc8725083e 0x2e465ab8b5d025e 0xf940428a7994f2 0x2de439280af0e42) (w 0x2d74097809b0ca2 0x2e3c362873516ae 0xdcc1ba831316ea 0x29e439a4b8f96ae)) (q (w 0x2bc328872107ca 0x1cb45b586c50136 0x2141ba8313171e 0x2dd45ab8b5d025e) (w 0x2e0a53ccb790e4a 0x2e0e51c871916ba 0x2bc32883e50e41 0x150c38b4b8f8136)))) (q (q (q (w 0x28e451b87189727 0x1cd45c8806d1706 0x2d5c5ae812f171e 0x23225c1cb790e4a) (w 0x1c945ab812f170e 0x1c645ae8b8316f2 0x2e02464cb751472 0x29e438f88c90ac2)) (q (w 0xdca464cb790e4a 0x9dc5714a398096 0x21ac0f34a7987d6 0x10fc21e831095c7) (w 0x2d7607d841c96af 0xa9c5bac2350555 0x4c00786c496f3 0x13f25c0c0090e52))) (q (q (w 0xa9a1d7c3b7075e 0x118c2634b838386 0x2e3e22f83ae970f 0x7d25c8c1430199) (w 0x65c0fc4b9583fa 0xa40fc4b9793aa 0x27de1da89f69733 0x7360fb81cd03f1)) (q (w 0x2e6e20d8073082d 0x12325cec08b128d 0x4d40954b9f8306 0x14c1ba4ba181ca) (w 0x260e47889829747 0xa8a5d2c5e506d5 0xd841a84ba78432 0x2eae2638ba98986))))) (q (q (q (q (w 0x2e0240fc81f08f9 0x88c1524b818e52 0x20f624b883c975b 0x2a725d7c1a5032d) (w 0x2caa54ecad708be 0x2ec638e86c5115a 0x2ece10c851109fd 0x2ed6096802307b1)) (q (w 0xa8a5dbc18303e5 0x7ca5dcc2a700e2 0x1b125ddc1f50042 0x47a5dec06b10fa) (w 0x87c3f14bbf81ba 0x2f062a1853d0e86 0x9ac32083fd0cc1 0x1ae41c186b09787))) (q (q (w 0x2f1e02a8372978b 0xf625e4c06b0839 0x21625e5c3d313ca 0x122c249849502e2) (w 0x1b400f8152979b 0x2f461da8418979f 0x120624085b50c2d 0x2f4418845b582f2)) (q (w 0x28160578a0497a3 0x76c5e9c2350599 0x2f5e13589a297ab 0xf62472c8e505b1) (w 0x1b40a94bd98746 0x13f411c822497b7 0x32c0a24bdd8a06 0x239613588e497bf)))) (q (q (q (w 0xcb249bc0af126d 0xf6c1eb8be18662 0x148a5f2c39917c7 0xe043d04be79076) (w 0x2fae1cb850297d3 0xe5c27e82390a05 0x263e0e9898e97db 0xe5c5f682250a05)) (q (w 0x2fc60e08b0097df 0x9825e8ca4f17a1 0xa9439f4bf3831a 0x26125fac2ad0562) (w 0x53c0fc49858ad2 0xbdc5104bf782a2 0x14c4b94a2185ea 0xedc295851697f3))) (q (q (w 0x2d405786dc97f7 0x124c0d2819297fb 0x2f0c3924bff8916 0x3006027896c9787) (w 0xa9c15582bf044d 0x30161b284de9807 0x1c3e263870f0981 0x1932603c0af0251)) (q (w 0x124a604c65d015e 0xc7c1884c0b8646 0x303e1918bfe981b 0x5c608c349098d) (w 0x11c459f87e89827 0x21ac0f24c1588de 0x305e1e7837490d7 0x30662e488df0491)))))) (q (q (q (q (q (w 0xf6c1eb802317c1 0x306e54b841a97c3 0x124a60ec1e109bd 0x2f4260fc0210046) (w 0x24ac1ed83d7063e 0x308618f83d897a3 0x308e36f83830bf9 0xf5a612c3dd07b1)) (q (w 0x4ba1c7c38f076a 0x231a613c0f500de 0x124a614c0b3015a 0xec420d4c2b804e) (w 0x2fa616c3570742 0x2f6a617c005001a 0x30c6130825b0166 0x72a1d0c3b10741))) (q (q (w 0x3ec15581d70ae2 0x30d60bc87dc9867 0xb6261bc06f0a01 0x128c2464c3995c6) (w 0x30ee15e89348947 0x98a61ec50511c1 0x131a61fc1f90542 0x1cf21b0c4c306c2)) (q (w 0xdf43ac4c418702 0xdfc3f04c438ebe 0x311e1be8768988b 0xdf461acc350e49) (w 0x312e04c88c49893 0x1a2a626c0990789 0xd0c4fa4c4f857a 0x31461be87a493eb)))) (q (q (q (w 0x1c7c397837d0e49 0x315626a84c298a7 0x315e355837d0d61 0x310c3b44c598d72) (w 0x1da41c1875e98b7 0x130c60e82a698bb 0x242f84c5f86c2 0x22630c7f1001e)) (q (w 0x1a72631c1ff03f6 0x1b22632c1ff03f6 0x319e3a3800f0012 0x4b2634c0fb0555) (w 0x31b60508c6b809a 0x7ca484c0f51211 0x3c0048151029e 0xdc5564c6f82de))) (q (q (w 0x1cf2556c1f503e6 0x4c6334c7186fe 0x31ce07b82a698cf 0x31ba63acbb91559) (w 0x31d41534c6f8026 0x1acc63781b518eb 0xe043554c778d52 0x2400785da98f3)) (q (w 0x31ee35980130d66 0x1b3263ccc790d71 0xe043ac4c7d8026 0x240078c7c98ff) (w 0x1bbc2ea4c7d8ec6 0x1343664c8189fe 0xdfc3ac4c83808e 0x1492643c75f190b))))) (q (q (q (q (w 0x3dc3664c89909e 0x9441454c8b81e6 0x1072646c1a30466 0x2bc41954c8f80ea) (w 0x324e22f84929923 0x32563b283150eb5 0xa8a64bc45f0919 0x68c0f94c998476)) (q (w 0xec41cf4c9b834e 0x293c0298352993b 0x31c43a14c9f883a 0x7e40dc81cc9943) (w 0x32961c187ee9947 0x1eb2653c37f0f61 0xe044074ca986fe 0x32b6026812e9957))) (q (q (w 0x32be0da89d3054d 0x7c2119c2331931 0x26fa64cc1a70346 0xe0c34a49bf86fe) (w 0x1094213869a9963 0x32d60c581f89967 0x1d0c07b80f30dbd 0x32e609c812c996f)) (q (w 0x2f8265dc3810bf9 0xdf43e84cbd94e6 0x191a660c79f197f 0x197a661c69907d6) (w 0x1d32662c7d507d6 0x15a44df4c419882 0x33261cd8be2998f 0x2f62603c0f3180d)))) (q (q (q (w 0xd4a665c9fb0052 0x32b2666c41d149e 0x327c5024ccf816a 0x276466781510732) (w 0x327e0e181c101f6 0x1dfa668cca70fcd 0x2dc4904cd386fe 0x335e0c5826299ab)) (q (w 0x26e64e289bf1371 0x247a66cc125054d 0x2f6465e4cdb93da 0x3ec490804f0046) (w 0x3ec1534bd981ee 0x2d4011812e997b 0x337e1bf879e99bb 0x1f5a670c37f0f5d))) (q (q (w 0x32ce65986890862 0xa9a671c383101d 0x339607b812b0072 0x2f3e0958bcf0549) (w 0x1122673c3150e3d 0x33945e74ce98ad6 0x339601d89ee979f 0x196a675c3810cb5)) (q (w 0x70c5d54ced86fe 0x33be0e184c69757 0x3332678c0251109 0x111a4e4c00d1392) (w 0x10a2679c305060e 0x132c35b44299966 0xf5c55780ba8997 0x307c0c781f699eb))))))) (q (q (q (q (q (q (w 0x33e660c82d299ef 0x33ee00f802503ed 0x33f610081fd18f5 0x7740b1816918ed) (w 0x6e462a4c7783c2 0xd3c077841a99ff 0x130c02084c09a03 0x341601e82a49a07)) (q (w 0x1afc2a08a170d5d 0x138a683c6b30d52 0xdfc3554d09892e 0x343607884189a17) (w 0x210a687c4250d5d 0x1c3a688c3350662 0x61c0c18225001a 0x140c2888a9b18f6))) (q (q (w 0x344e22f86a909fa 0xdcc5a8818300a9 0x31ec19f84ab091a 0x1aa428785110622) (w 0x2d4268ac45f0d66 0x13fc03a85db08be 0xc6c193845f1a2a 0x176c19f8b5e9a2b)) (q (w 0x34540ec81bf15ae 0xc6c19386b30d52 0xc441ca85da96bf 0x2d7c2638361069a) (w 0xc9c22f86b30d52 0x12ac2464b5f8636 0x135c6898c7b1a2b 0xc441b0833f15ae)))) (q (q (q (w 0x2d7c27e850f0a22 0xc9c22f86b30d52 0x15043574b5f8636 0x176a68bc39d1a27) (w 0x1afc55f8d1716a2 0x345e22f86b30616 0xd342638a9b10ad 0xe441ca86af0bb6)) (q (w 0x215e22f86ef0d52 0x2c6a68cc5410d7d 0x58c0dc8d1b8966 0x346668c86ae9a3b) (w 0xc4433b885710da 0xc9c18d8b5f1a2e 0x215e22f86b30d52 0x2d7e1958007073d))) (q (q (w 0x1ac268bc3810d71 0xe041bf86b90ace 0x89242bc8570d56 0xc2c1a84d1f84c2) (w 0x348e2b08c5e9a43 0x349626984a50621 0x349425983051539 0x13fc37785111a4f)) (q (w 0x2b5c5ff8c7b042e 0x1402081c5037e 0x124c0d286b30d52 0x6fe42b884308be) (w 0x72403a818f0bb5 0x14445d984fd09fe 0x176c0c781c89a53 0x13f427f80750432))))) (q (q (q (q (w 0x34ac2898d269a57 0x76425e8c7b1a52 0x124c0d286b30d52 0x6fc42b884308be) (w 0xa9420a8d129a4f 0x90c6938ad70392 0x1acc2898abf0d7e 0x5a46948d2b0472)) (q (w 0x117c42b8493037e 0x78c2a188989a53 0x2ffa44cc6bf1a52 0x145c003853104ba) (w 0x6e41d984f9073e 0x210c0d2889918f6 0x117c42b849313ca 0x176a1d9c6a9037e))) (q (q (w 0x14c603a84f98c6a 0xc441a18bcb0765 0x1bbc28b84a90a5e 0x1acc354853109fe) (w 0x6f46938ad7037e 0x124c0d2889918f6 0xece42b884308be 0x13e4003822117fd)) (q (w 0xecc28144f98926 0x31ec0dc81bd09f2 0x124c0d281bf1132 0x6fe42b884308be) (w 0x5a40c68c770449 0x210c24a888a8767 0x132442b849302e2 0x1a7c22f81bf0986)))) (q (q (q (w 0xc1c28b84ff0766 0x210c24981a50966 0x137c0b486b910ae 0x117c0df84c306c2) (w 0x13f41c88d128767 0x210c25483110a1e 0x117c0df836110ae 0x1afc1d986a90d66)) (q (w 0x130c42b884309ca 0x1bba1d9c45f037e 0x31546928c7b0436 0x124c0d286b30d52) (w 0x6fc26188571086 0x1c5227cc3b308be 0xc42287c3070a1e 0x13f42878abf0952))) (q (q (w 0x210c35986a900ea 0x117c0df836110ae 0x22da1d9c4f90766 0x13fc37783110952) (w 0x130c1b084f90766 0x117c42b8843037e 0x1afa0dfc6b30d52 0x19821d9c6a30a86)) (q (w 0x1f9227cc3e307ce 0x143e27c866f07ca 0x14be3da83eb0cb9 0x1e72287c50f0f86) (w 0x231a298c65b07ca 0x1cc1eb46359242 0xf4c19989308d3f 0x1f7c1f286688d67)))))) (q (q (q (q (q (w 0x222e311850290af 0x8a244cc03903e5 0x8a6130825b00da 0x7da45cc1c51171) (w 0x6fc35d48999132 0x6a40d281f698ef 0x3dc07986349a27 0xdca693c0b7115e)) (q (w 0x25921aac30506aa 0x288436a4965815a 0x7045ed4d29829e 0x10a2695c2a5054e) (w 0x2992696c41f0832 0xd8c08a4d2f8386 0x34c603e80d486c7 0x11921f9c3f313ed))) (q (q (w 0xbe44f2446585f6 0x137623984dc93cb 0x30a2257c471095d 0x13e429749f7816e) (w 0x14be17b8b6289f3 0x2dfa0cac2f90329 0x4c34e4b6381ea 0x2dfe05c8cd68d3b)) (q (w 0x2f0a31ec2f90c79 0x11cc6924bc3859e 0x228e00588a29853 0x2afa52bc8dd14ad) (w 0x3d44e44abf92ba 0x1bae18286ea9393 0x1002235c46b099d 0x1041a843ff87fe)))) (q (q (q (w 0x1a72200c4c10986 0x345f844cf82de 0x118600584608d3b 0x145a5f8c6311759) (w 0x1d1c6334cd7857e 0x1bbc28b84fe8e8f 0x2b2e00f8aca98cf 0x349600280070201)) (q (w 0xcaa699c41f0831 0x2a46421845f1522 0x1a1269ac34906e5 0x9e46374d3786fe) (w 0x543664d3984fe 0xc5423f4d3b8022 0x34f6239840088ff 0x34fe3d883151005))) (q (q (w 0x25526a0c23504b9 0x88413140e381c6 0x320e6418d43815a 0x88463e81b702bd) (w 0x25120dbcd3b042e 0x1041b9435586aa 0x34ee01e8aac928b 0x35162468af10965)) (q (w 0x351e3d3837d0fb9 0x35264018497102d 0x4a26a5c4fb08c5 0x1040e44d4d8146) (w 0x127a6a7c4c30982 0x62c0a7461f8c3e 0x2cc5fb4c319862 0x12c2ed4d51815a))))) (q (q (q (q (w 0x9c5ed4d5380a2 0x355e02889889aab 0x3566261836109bd 0x3c6adc01317ed) (w 0x7ec0ff816f18c6 0x3c00986089abb 0x124a6afc7f50012 0x158c3af4c919922)) (q (w 0x119427d841c9ac3 0x231c4fb892a9ac7 0x141c3e24d658016 0xd245584d678f82) (w 0x35ae03581029ad3 0x15a6b6c1b903e5 0xafc6374d6f806e 0x1ac1524d718582))) (q (q (w 0x5a451389629ae7 0x2ac12e4a27857e 0x35de10f8c809aeb 0x35e663381870c45) (w 0x28226bdc21f162a 0x9c05e4d7d887e 0x34e62378d389aff 0x1fd43f885070ff1)) (q (w 0x234c2838c609b03 0x2400780130c12 0xe043d64d819b02 0x1ec26c2c80d1b07) (w 0x4c0aa4d878702 0x36262378009001e 0x53a6c5c213099d 0x5bc0078d8d8026)))) (q (q (q (w 0x364624b85229b1f 0x323e07e8c8f0549 0x2c3a6c9c1c318e9 0x365617d82f70602) (w 0x13f26cbc051133d 0xe5c5574d99872e 0x3676078841a9b37 0x362a6cfc34f06ad)) (q (w 0x368615582a7058e 0x9826d1c21f0545 0x9412e4da5804e 0x9726d3c21f162a) (w 0x36a601281851b16 0x148a6d5c0370bb5 0xcc44fe483f907e 0x27f61eb83db1256))) (q (q (w 0x36b610682ad0545 0x36be010801f04c1 0x36c610f82130a29 0xa8c155803713a5) (w 0x36d603582aa9b67 0x22126d5c01f1b55 0x7742614db79376 0x2c412e4db99ab2)) (q (w 0x36f60c6825a9b77 0x362a699c3851a65 0x36fe12e8261030e 0x11f26e0c1871921) (w 0x7fc5db4dc3892e 0x371e07e8aac9b8b 0x1ada6e4c3150d55 0x14f429f86bb037e)))))))) (q (q (q (q (q (q (q (w 0x372e0e18dc4837f 0x9bc1f3808d10b1 0x3736107824a90b3 0x373e1198c9b1b11) (w 0x374613e82871b11 0x6ac6df8d5504b5 0x61c246849312ae 0x2af655e8a6c9aab)) (q (w 0x374e01e804113dd 0x30226eac5670cd5 0x5a604c3bf016a 0x1fac009800f0012) (w 0x37660da8bb89baf 0x376e009800902a1 0x9fc6eecd8918cd 0x2436a4ddf8506))) (q (q (w 0x37863d28013001e 0x378e3d381790e3d 0x5e4413c82708f9 0x128656184a09bcb) (w 0x2b0e2a485450e95 0x379e04c80890cb9 0x3c00980090dbd 0x1a8c045873e9bd3)) (q (w 0x22c3904deb8ca6 0x37a26f6cde70ca2 0x242ef4de98fb6 0x37be3f4800f0026) (w 0x257a630c01318c1 0x5e44004df182f2 0x27f420c4df38e66 0x20626fac397149e)))) (q (q (q (w 0x1aca19ac333066a 0x120c03681530696 0x19dc6cd88190a02 0xcd4188852f0776) (w 0x293c4ec8df513de 0x93219ac3970832 0x2f6c1eb46b38132 0x37e62a187e69bef)) (q (w 0x71c2638d4b0555 0x1f9a6a5c35701fe 0x352c6fdc7df0a7e 0x37f66fc874308ee) (w 0x37fe3e385410fcd 0x6846f44dfd9bfa 0x8d40fa81f9195e 0x1f7a700c2ab054e))) (q (q (w 0x14fc3e38e03869e 0x37f43f38e058a82 0x207e40f82d29bfb 0x22c423e85051451) (w 0x20ec2be86110a46 0x381e10688b09453 0x20f2704c3970f69 0x1164413483d84ee)) (q (w 0xaac25f8a52904f 0x382e07e8b73073a 0x38366bb852d14d9 0x383e2b289590ebd) (w 0xc54707850f1739 0x1ac433089b70f42 0x29c00f80270f6a 0x99404280b90166))))) (q (q (q (q (w 0x2f0470586df1b4e 0x15043e3853f0fbe 0x1f9c29e87e31bfa 0x368a707cdf90e86) (w 0x9e46ef8e11837a 0x143c5384e1385ba 0x1ac41c283970f6a 0x35c07d86610a02)) (q (w 0x38564c5827b047e 0x1ac43da83150e15 0xd0c06b80fb1146 0x6f426282ab0672) (w 0x38541468de909aa 0x1e840c287db0ada 0x98c0148021136e 0x1b7c6d38e131c1e))) (q (q (w 0x37f42a087c71c16 0x1f8c29f87df1782 0x37e43a187e70a7a 0xaac20a896a9c1f) (w 0x374428081bd0546 0x369c7068e0f0a5a 0x1d0c5e08e0b0dbe 0x15043e38dfd1bf2)) (q (w 0x14fc3ef853d0fc6 0x208453e4bc18fce 0x38560d781e49c1f 0x385e6e781db03e5) (w 0x1341568c4b0d61 0xb5a700ce01054e 0x1a2c35882bd1c1e 0x383e06b80f101f6)))) (q (q (q (w 0x27ec4424e019c02 0x1ed470cc3971596 0x292a700c1c31c02 0x1a2c3588e1b857a) (w 0x387606b80f101f6 0x21405a89590d61 0x366c5e18e1d1bea 0x38763f3875f0fb6)) (q (w 0x387e095801f0251 0x383e3af8e0f0e49 0x1ed4710c0991be1 0x1d7c70087051c3a) (w 0x14f43f18bc10e4a 0x14fc3ef8df90e86 0x1ac43f385410f8e 0x4c461d868a9c47))) (q (q (w 0x2344724c3b9c3e 0x388c61d86611c4b 0x5e470e87b51c1e 0x1d0c3af8e010e0a) (w 0x1f8c2a087c71bf2 0x1f9c29f87df0a7a 0x382261dcbc10e4a 0x182c2908abf07c2)) (q (w 0x5341ae8551147e 0x189423e84e308b2 0x16bc423883b0c22 0x1f1c3ec877d03d2) (w 0x14fc29e87e30a82 0x15a43f084970fce 0x5e461d85650fca 0x1ed2700cbc10e4a)))))) (q (q (q (q (q (w 0x14841f082a117d6 0x13242a8860b0986 0x138c22c814d06ba 0x20ec308862508fa) (w 0x1f643be85af108e 0x15043e38df90e86 0x14fc3ef853d0fc6 0x15a43f084970fce)) (q (w 0x38040f485650fca 0x2f0439281791876 0xa8c16f8aac8fb3 0x2eea5e0c1c31712) (w 0x70c5e0821918ca 0x1c61d87d90e0a 0x37e43a1877f0fb6 0x14fc3ef853d0fc6))) (q (q (w 0x12fc28147058fce 0x3f45b9839d12b6 0x1f7c38286df115a 0x14f429f87c70fc6) (w 0x1d0c6fe87e70a82 0xb52382c77f1bf2 0x139c6dc47d984d6 0xb946d74bbb8986)) (q (w 0x2f060598e1f025e 0x97413180211179 0x30dc12e48bd8166 0x2f6c61b4c3b8442) (w 0x287e50f8594986f 0x7ca6fec00d0449 0x2afa128c2a304a2 0x380617d82f90606)))) (q (q (q (w 0x382616081bb1b45 0xf5a707c21f0a01 0x388e03a8e1d80da 0x7da507c169141d) (w 0x4ec0954e278302 0x26364c6875a9c53 0x38ae2b38d090f7d 0x183e640860f18cd)) (q (w 0x158c716c3830f69 0x38c62b087bf1c5f 0xdf43ce86eb11a9 0x1e72719c7bf0eee) (w 0x87c3074e358692 0x14f42a187c10e7e 0x34bc582460f8f8a 0x14f42a187c10e7e))) (q (q (w 0x141c2858b38960b 0xd3c01088c69673 0x88c26381f303ea 0x1ecc39f8c670386) (w 0x15042a18b050f82 0x1762582c7c50a7a 0x11645824e378856 0x150c39f4e398f7a)) (q (w 0x38e45dd81c31c77 0x38e63e287bd08b2 0x52c46f80630499 0x38f61698cf90b92) (w 0x3c42e28e0717e9 0xaf429186870c72 0x18342dd8e3d0aaa 0x5343d9873f0e42))))) (q (q (q (q (w 0x14f42a085430c1e 0x5640ba849904ea 0x1f143e1847708b2 0x1c043df85690eb6) (w 0x8ac63341599c72 0x5d667c8e3d041a 0x5d4115c2b710d1 0x23e430681790b76)) (q (w 0x183c3e0814d0e42 0x1b5c3db853d0a86 0x1d6c3e2847708b2 0x38e438087bf0ad2) (w 0x13342eb415982b2 0x148c27185070a12 0x17342e7883b0afe 0x2eec63a449985a6))) (q (q (w 0xab4158873f0386 0x70c5dd44cd8eee 0x141e2a18b050e7e 0x4a22ebc0a7118d) (w 0x23e424c4869979e 0x11643db87750c1e 0x11dc3e282cf0f86 0x38e43e18159092e)) (q (w 0x15542ab883e960b 0x56424b87c5107f 0x23e2582cb050f86 0x116471c8b050c1e) (w 0x38b2307c2cf08ee 0x183c3ad8b058ad6 0x141c3e2415982b2 0x2eec0f08c748a0f)))) (q (q (q (w 0x183e0e184c31ab2 0x2f3e2828a6d1acd 0x56467cc53f0f89 0x381e1118b2a82b3) (w 0x17720acce3102b1 0x148a215c42d0856 0x351424a8d5511f2 0x6f40f28171091a)) (q (w 0x1ee42618d03035e 0x1f0c0ac87bb08b2 0x172442385670ac6 0x12626aac5cd1076) (w 0x2ce424682bb092a 0x834124817302e2 0x2f3c27f872111f2 0x1edc3ba85051ace))) (q (q (w 0xb3c0ac87bb0dae 0x183c38085630f86 0x1ddc22c87bd1c76 0x131a24cc5670f7e) (w 0x231c0d78b39869e 0x210c0b8802903ca 0x1ecc24a8e07091a 0x14f42a084e30f82)) (q (w 0x15fc24c8d550992 0x17242e7884711be 0x1c0416781590f76 0x11643de8e3b0c1e) (w 0x35562b387bf0eee 0x35646df81c70bad 0x19742bd896703a2 0x9d447c827704e2))))))) (q (q (q (q (q (q (w 0x1b5c3dc87b704ca 0x1ef416787bb08b2 0x159c0ac83890c1a 0x148a2ebc5630f86) (w 0x16bc41d857d0932 0x126c6a2817103d2 0xadc15d857b0336 0x1c046aa85d705a6)) (q (w 0x1b5c3db8e3b0c1e 0x1ef43dd84590eee 0x1efc0ac83890c1a 0x12662b187c30ace) (w 0x319c4f281c714c9 0x87c5298889162a 0x38da2ebcd7714da 0x1584283442d885a))) (q (q (w 0x1ef422c87770c1e 0x66c24f4d559c76 0x29b427184951636 0x1b626b3c5050aa2) (w 0x7a40de81711a2a 0x1eec22c84c90986 0x157a718c1590f7a 0x1efc6b38e31085a)) (q (w 0x1dd428c85611766 0x182c3dd84590f6e 0x5641c4859f0c32 0x172c31f85c9108e) (w 0x1f0438085cf0afe 0x5c4578460b8a7a 0x23e41c88e3d0622 0x142c5e784fd0e42)))) (q (q (q (w 0x11643bb87b90a0a 0xa3c16781590f76 0x1272285c7c30f82 0x23e4291817502e6) (w 0x2b7428585d70e42 0x182c3e1856d09c2 0x14f42a087c10f66 0xb3c22c8d550e02)) (q (w 0x186430685bb0f7a 0x1ed40ac83890b3e 0x20ec71d828f0932 0x2ccc39041758b9a) (w 0x1f043d9817301e2 0x15ec29e854103d2 0xaf415d87010d0e 0x5d415684cd056e))) (q (q (w 0x1b5c3db85c9108e 0xe2430687bd08b2 0x9820bace3b02b2 0x231c24cc191014e) (w 0x9cc390865d12ce 0x1a1c2bd8b0904d2 0xab415b82bd0576 0x1edc16c826505ae)) (q (w 0x1eec71d81750dae 0x5641c4860d0f7a 0x5d60c78aba82b3 0x2e7a0acc53f02b1) (w 0xdf471a4273894e 0x5660ac87c48713 0x13362468d131a89 0x15ac2b48e2d0f7d))))) (q (q (q (q (w 0x52a0acc1590eb6 0x2d44463406380c6 0x1ddc3078e3a8a17 0x36ca2ddc7c509c2) (w 0x14fc3de460b8382 0x96c0118bda8c1b 0x6ac689889917e6 0x6342498d450352)) (q (w 0x16ec306460f9182 0x2da44f245bb8f8a 0x294c7068889162a 0x14f42a087c10f66) (w 0x1eca30cc5430e7e 0x197669180f10a82 0x21a23dcc46b0a45 0x130255dc0e5026a))) (q (q (w 0x15043d984c90712 0x1e740c4850a8713 0xdf47198b1b091a 0x15fc1c484e3092a) (w 0x1cfc70382d70b9e 0x15042a187c10f66 0xe263da84e10a7a 0x58c0b88e151ab1)) (q (w 0x2f3e58d848d0a17 0x2f3a1c4c5630711 0x5e436c87bb0956 0x6f43e081e51766) (w 0x211c32e853d035e 0x127a32ec7210e02 0x1ecc2718e3308ee 0x15e430d85410aae)))) (q (q (q (w 0x172431282d904d2 0x138436b87b70cba 0x158c3da85190e42 0xac439f82bb056e) (w 0x1ef41c482bd0d0e 0x2f3c24a87b88713 0x7940bc81730f76 0x1dd426484c3035e)) (q (w 0x1c8438084e10dae 0x2f3a32ec5cd1076 0x38ac27187bb092a 0x13842e7857f0cba) (w 0x2f3c3dd465d8e02 0xb4c41f8495092e 0x1c0427088470cba 0x148c2ad84e28cbb))) (q (q (w 0x22c429e80628ab7 0x16bc0b8857d049a 0x15d45e7848d0b6e 0x125424b849b0f76) (w 0x22d415b82bb0ab6 0x1724312863305a6 0x1f0c47c856d0cba 0x1ef430c87210712)) (q (w 0x1d6c27086d70f6e 0x1f1429f85bb0e02 0xe260358b8880c7 0x369a24dc5430f89) (w 0x3fc0ed81551b9e 0x368c7058b89155a 0x15043e087b3043e 0x126c39f81c30a7a)))))) (q (q (q (q (q (w 0x1c043de87770f8a 0x16ee07886868b6f 0x15fc291855109c5 0xb4c2e685cf1076) (w 0x117c3dd8497107e 0x1f0c47c853d0f82 0x1d6c3e28e2d0ac6 0x1ef403185b700c6)) (q (w 0xaf42dd8bf48b6f 0x148c1328b148b77 0x38ac23e855102e2 0x1ed42b187c3092e) (w 0x173c41d857f0706 0x150c39f81590b9a 0x14f43e0845f0f76 0x369c5b4815482b3))) (q (q (w 0x16ec0ac82d304ca 0x1ecc39f821f1c16 0x14f42a085430f82 0x1eea0acc7c5103a) (w 0x14f43e0845f113a 0x1d6c3e281590e42 0x24320acc84700c6 0x5642db45bb838e)) (q (w 0x6bc4cb41598f7a 0x369c6b981548b6f 0xab413289151112 0x186610f82d705b2) (w 0x5663e2853f02b1 0x1ab232ec39d13a1 0x17244c646d7823e 0x1f023dac7c502b2)))) (q (q (q (w 0x18c22f87b78a7a 0x23e23dcc7bd0f8a 0x18663ad82d90c32 0x1cfc3dc84631c5e) (w 0x5642e480630f6a 0x7d2031cb0519f2 0xd245cd41598096 0x1ee660f8c908f6b)) (q (w 0xdd241fc4b31571 0x10545c4490d83da 0x131410c8d2f0a02 0x80427381fd0db2) (w 0xd3c6a5498d8386 0x844ad88c7160b 0x26340f981f51b8e 0x1ddc22f85410f66))) (q (q (w 0x70c03187bf0f8a 0x1584283849b0e7e 0x1f143db80630f7e 0x1c0444e87208a0f) (w 0x3ec36b47218a0e 0x1c8410f82ab01ae 0x211c2a087b316c2 0x1cfc30c85c90b22)) (q (w 0x158422f87bb0936 0x18c3df85690f8a 0x1eea30cc5070e02 0xb642e488470e42) (w 0x126c39f85d711f2 0x15a43ad85610c32 0x210a36bc0630f7e 0x1394463848d0052))))) (q (q (q (q (w 0x2d8426384c3069e 0x1b5c2a087b31c0e 0x23e416c85c9108e 0x186424d873f0bae) (w 0x15a43ad87c50ac2 0x141c38080630f7e 0x1f1430687c50f6e 0x126e1a589e480c7)) (q (w 0xa32272c34b1471 0x1402283cc9b0466 0x60c68a460d873a 0x134c19f84c48c33) (w 0x134c1a184c48daf 0x1c860298d348e03 0x1dde5cb80291745 0x1eee28186ef073d))) (q (q (w 0x15ba44ec1711161 0x845d7456f812a 0xb4641182d091f3 0x26361a48b4f0e1d) (w 0x22c22b7c08f0add 0x18b428645bf8b7e 0x18b66f686ac8a1b 0x131251ccc8104b9)) (q (w 0x7742624b4f8372 0x33ec5ed4baf83aa 0x6345f9825b1132 0x2ad60d58ab4979f) (w 0x2fd611a823b04b5 0x1d62595c2211655 0x15043e74c47988e 0x15043ae47cf8a7e)))) (q (q (q (w 0x19ea68ac76f19f3 0xf8c6704d2384da 0x34be29e87d299c3 0x1f526a5caf30e31) (w 0x14926aac817084a 0x157631982d50aba 0x16645794d678b92 0x2c1e0e08b069b67)) (q (w 0x113270ac3831021 0x75c1664ce199c2 0x7aa715c2a50556 0x38be0908e2d9126) (w 0x38c62e4859115e5 0x38ce17682f10791 0x23ce04c88f314f9 0x312a204c4091491))) (q (q (w 0x12c4ea4a49855a 0x135e26b84c49897 0x201a697c5411a5d 0x26c271ac53f0a7a) (w 0x124c3484e37862a 0x135e0de84d69c73 0x329a71dc05103f1 0x33866708d370862)) (q (w 0x1e9a42fc56910bd 0x151c40a4e3d86fe 0x2932697cd2f0fae 0xf8c4074a4d81ba) (w 0x14fc3ef4e3f8706 0x390e25584909c83 0x273266fc42519bd 0x1132722c26b011a)))))))))) (q (q (q (q (q (w 0x2e143284cdf99be 0x278c32a4b859352 0x23432449e39352 0x376a723c3bf1bda) (w 0x40a6edc16f001e 0x2bc2724c013001e 0x109c5264e4b8312 0x29364ae87f0884f)) (q (w 0x7aa726c54b0fbd 0x23b45794e4f8b5a 0x31863f88c609ca3 0x394e3cf854b0f51) (w 0xaac72ac2ad0b6d 0xdf44074e57854a 0x396e2a2880c9cb3 0x1d6272ec14f04b5))) (q (q (w 0x343c35f4e5f93da 0x1a5415e88109a1f 0x133c6ed82aa9cc3 0x1fe03f80d09cc7) (w 0x1772732c9bd102d 0x150c3eb4e6787be 0x8a60c382289cd3 0x11b623684690a41)) (q (w 0x122a157c2af1059 0x1022735c2fb05ea 0x154c47044098816 0x23c4206440b8ab2) (w 0x103630385ff0b32 0x102620684090899 0x103600280070205 0x39b607f80fd0da9)))) (q (q (q (w 0x1d3211cc239099d 0x3972737c8110a86 0xabc08f4e5d82a6 0x39a62a78e68855f) (w 0x35d2738c37d1019 0x47a739c27b042e 0x39c43d64e75943e 0x39de1be874c9ce3)) (q (w 0x39e6311819102a9 0x201223fc17908fd 0x202a73dc8110a7e 0x1f3e3e787d70a96) (w 0x39f613683e30a4d 0x1f4273fc2190549 0x1ec2740c8110a82 0x348c34c4e8386fa))) (q (q (w 0x1c7c13687ae9a47 0x2e041368d5e9d0b 0x2400986049d0f 0x39dc39e4e89801e) (w 0x2400985fc9d17 0xbdc3874e8d801e 0x93a747c2fb0022 0x150c39b4e91841a)) (q (w 0x3a560ea8dda9d27 0x3a5e3a3854d1bad 0x2b0c3a7854d100d 0x3a662a2880a9587) (w 0x3a6e26780130f75 0x1d243a68d910ea1 0x1d442a688089d3b 0x20242a587d49d3f))))) (q (q (q (q (w 0x3a8e26787ba9d43 0x1d4a3a5c5430e95 0x1cb2752c54d0a7e 0x1afa753c7170a9a) (w 0x2342754c6b70a7e 0x11cc6ed48d19cd2 0x5e44ce4eab9ab2 0x150c653499d8b2a)) (q (w 0x150c3794c7198e2 0x150c40a47478e8e 0x14f43a74ead8a92 0x2042757cead0ea6) (w 0x3ac62a187b10702 0x572759c5410f99 0x102275ac2f7069e 0x3ade045840987ca))) (q (q (w 0x3a8e0098d891d45 0x4c00780090db9 0x35fe0368d7e9d73 0x1ff2746c7ef1d19) (w 0xdf45ce8ebb862a 0x196c1f587ae9d7b 0x1f2c75c4ebf86fe 0x3b061f587509d73)) (q (w 0x2b5a75fcebf0899 0x205a761cb8b03b2 0x194a762c67107d6 0x1b9c35f4ec19d82) (w 0x10c434c4ec78ce2 0x1a1421887b09d93 0x11342128ca69d97 0x3afc2128ec49d9b)))) (q (q (w 0x19c41f287c49d7f 0x3b2676488169d9f 0x1f1275fcebf1d99 0x14f46304ec79d8e) (w 0x9740c880bc9d9b 0x1cf2768ca3b04b6 0x338a769c37f0a86 0x3a943a54ce38aca)) (w 0x106c55888ce8e97 0x101c2a1874b0692 0x769ced3083e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(14,103375185313602399407587406),(34,1094498417932353582),(47,1425454),(49,1753174),(51,116560246309013),(63,7969952807728763314326),(113,824246703410618515),(131,113812742332551),(140,2066283061724846440470),(165,11289920815357093109778),(166,194621209395299),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(172,932341891634380939),(173,14905419600110310195234),(174,873791246241448070),(175,873793445264703622),(176,873797843311214726),(183,107214464712872),(186,1040455772629491847),(190,10847144907794660253702),(201,819750800968704134),(202,1026942225236975816),(203,1035927981128999046),(204,1035927981531652230),(217,10994736881380184383498),(219,4929100957977402469016370397888576),(223,127004197232670),(228,837765199746654346),(229,1053937981860438154),(230,8633913992245169733770),(231,1053944579064422538),(259,131954281685166),(260,1013431422864801934),(264,12470512453668838203410),(266,828762948898046099),(274,837769598330101906),(275,1089971177462849682),(276,73148535320217816925634729),(277,123617277192009961460531234),(281,102816753819818),(283,133056142303399),(284,1103507265045233832),(296,56826413437437686773571754),(313,1085494518957334697),(343,292766413452714010),(345,7084252354570109820987),(360,2398346976348290105366),(382,1805998431794724930),(395,1468229558850871302),(405,963883583378350214),(406,1035941177416278150),(407,8486466158039662133442),(410,8966167083895043580058),(413,12175328519691929477130),(416,68916594069877852527411339),(424,981897982156300426),(425,1053955576194228362),(426,4746653365566915461945481910894726),(427,986403780672577675),(432,129207784546474),(433,66498484158208914712928410),(440,968389382498762887),(451,12618090910408166268950),(452,8670811985642087702675),(455,995413729444282515),(463,981902380739747986),(464,1089992620221554834),(465,1089990971155439762),(466,1089990970954113170),(470,4464634531777360658457),(471,133605831155925),(473,12483543070),(496,122408203798455938494070850),(502,869297544366366874),(503,9187505488733838868674),(505,68917073748282960992985282),(511,616567287988934789903635005634),(512,8707921672962785788108),(513,1040450275608486035),(516,3579078225696580116502),(517,4612231005115496538168),(518,981871590655615111),(531,3579078226246335963158),(532,123159933321309),(533,15053106169082507141186),(534,14942425704640249831490),(540,8412710713539151020189),(545,123160135155868),(546,1094495120471548054),(552,68010157995616555272192150),(557,100616656593031),(558,15089733908562725388294),(560,68613440138143526198296711),(561,16242229475),(562,16242262243),(563,125903880405126),(565,309521584144435491191057088546),(566,206716307021912),(575,108202698242195238399959087),(576,463924642386927654),(588,1040432681274515591),(589,8080624277619236724887),(590,1621357445551800360),(591,1621361843598311464),(592,297139463225707137219013656616),(593,1121528813870399654),(598,1117024664621465800),(599,1080992019110232231),(600,1117020816129196200),(601,1117024664621220008),(613,8633787863964255625246),(614,74962256293718159898493070),(615,1026919683100868776),(616,1639378441399517228),(619,1058458625931436205),(620,1085495067303870637),(621,131957302050988),(622,130307833176236),(623,131957301805228),(626,120410416210059),(636,1008923974476701785),(643,74960485208106160188899480),(645,91282754876530051863863343),(646,14757953769650516557876),(647,1117015867252736089),(650,134706416484532),(651,136355885252788),(654,131956429144110),(663,1026942225639629000),(664,7896134288640320413774),(685,931042135330241528719900909624),(686,1020159311048953521966351392824),(695,117570471175457090184601610),(696,120410415939723),(697,14499438098204019736582),(698,14315123789751604543522),(699,2312442300355490579888528234397714),(700,14499591230488700059682),(701,15089887040847405711394),(702,3449143),(703,3481969),(704,3514655),(705,3547439),(706,170978420686904),(708,3318025),(709,3449113),(710,3514649),(711,175926222970905),(712,3383583),(715,2810177),(716,3547423),(717,14647165183078376472610),(718,14794739135668052885538),(719,3187043),(720,3187015),(721,2150183023526277184971203076702218),(722,990912328437547147),(724,2908499),(726,11179569179659203969055),(728,3481903),(730,463924642386993199),(731,94012606742575),(733,1058466321573306507),(734,2892087),(735,36572404367797585227104294),(738,3547447),(739,80273610948675),(745,3547457),(746,136355885252793),(747,9150679564477173031095),(748,1824012830304206914),(749,711649014735487006),(750,1837523629186318402),(751,1035908187906162790),(754,3383631),(755,3481935),(756,3514703),(758,1526775254897754178),(760,1089951383434608754),(761,11437373169657520209951),(762,837771247731761298),(764,3514711),(766,1080944184179867760),(769,1040450275608510671),(770,702641815480746012),(772,1116972981198831736),(773,842270998598623371),(774,1099011914439475347),(775,74962256293718161173700783),(776,3449191),(777,1094495670428213395),(780,1121523315976298665),(783,297137347494842329581366870050),(785,15705358563),(788,1044962121035858055),(789,977398780709625990),(790,7896026205551489368087),(791,307044495029306091031446962228),(792,136355885326525),(794,6752183951195412414550),(795,1094493471136465043),(797,222109000089699),(798,69823509818040105039192202),(799,3416445),(800,9150593972441799458873),(801,837771247530205330),(802,569520428081687583222958457026),(806,684627416971264024),(814,1094495670428459155),(827,133605831188693),(846,8929066404873044705419),(847,972895727415115923),(857,11437373169657520111647),(864,1441187618846343197),(866,819735405792378934),(868,837749804301860922),(870,864771402066083904),(872,252231819058208793),(873,1053937981860438171),(874,927821796849270862),(875,1085496716705767594),(876,963869287847886934),(878,981864992377716826),(879,1008886590141939808),(880,1035943925054292115),(881,8633918497494601515146),(882,1053958323832209555),(883,157236001497113),(885,8486488679886425268418),(887,133605831123122),(889,98967590600828),(890,391843957598208031),(891,1040449725315375251),(894,74962256293719262833090758),(895,972895731106570441),(896,1085496717511073962),(898,15033229408),(899,581901340074542263977404547243),(900,113812943519879),(901,355825057190371354),(902,824246703410585742),(903,8670987639222433071242),(905,1117024664621359281),(906,614091710584585833374241325254),(912,1058466322848276639),(931,102266662387880),(933,15704998013),(955,569514986697843049748151656590),(963,1053962174002225353),(986,1058466873409659027),(987,133055269281878),(988,8523413693231168536719),(989,8966135553199758000274),(999,1917146),(1004,1441187618913443865),(1036,1094495120471548102),(1037,1117024664017289336),(1038,3383655),(1039,31435871780648044347195430),(1040,2629919),(1041,176473696845846),(1042,121508719665298),(1043,8375290240453386256422),(1044,113813010866315),(1045,932333094467485835),(1046,19260776508),(1047,9150666047626010296409),(1048,783720354011013254),(1049,29058670648),(1050,24092614712),(1051,19260776504),(1052,157233854013465),(1053,3449209),(1054,4464621029226359300121),(1055,5030631862748276222620604833480872),(1056,113812742267015),(1057,1094503917638443206),(1058,8412692696941886718105),(1059,3383599),(1060,25300426794),(1061,25300295702),(1062,188572754477144),(1063,207264452149336),(1064,36574286196931022469922886),(1065,2892063),(1066,436899747295649814),(1067,8634085116382599127127),(1068,4464580488031405129753),(1069,1896081971361808440),(1070,123623216985055448724135946),(1071,106113476075550),(1072,28186255416),(1073,25300574264),(1074,544999332492353592),(1075,3481959),(1076,7158183480144327598234),(1077,176474770718758),(1078,1058466873409683663),(1079,968389932254576791),(1080,127008023109834),(1081,74962256293719262832951494),(1082,113813078196363),(1083,1094475876802961555),(1084,131957099675745),(1085,73450766883216111613165715),(1086,13892804747),(1087,120960977592459),(1088,601710194387062244390360170690),(1089,129758144356491),(1090,1058448728514674830),(1091,1360143716006092842),(1092,1094477526137757846),(1093,1094503367748239538),(1094,113812742398087),(1095,103366643761179),(1096,8855419025868775497821),(1097,2482463),(1098,13892698183),(1099,1094478076094701715),(1100,96768768655499),(1101,131953878376506),(1102,11437733493362508881970),(1103,101167352135703),(1104,108205613165563492789141574),(1105,8412683683694915035271),(1106,15705260218),(1107,990912328638914707),(1108,1040440377856114857),(1109,1044962120431952007),(1110,8965991420966902775942),(1111,968374535870169230),(1112,11437526296992653131814),(1113,1094498968695120022),(1114,1441220604597854264),(1115,9150688574425945243852),(1116,1062978716488294539),(1117,73449401725068866288173190),(1118,869295345343127687),(1119,1013416029701980302),(1120,1044962122311065775),(1121,21542199318),(1122,35738154688534),(1123,963850593868234838),(1124,12215115830),(1125,3514721),(1126,2892097),(1127,707150362641645626),(1128,1786042),(1129,80273610948732),(1130,8855495625552529318092),(1131,35737886384166),(1132,878304192523108507),(1133,64080595611984007657504902),(1134,14765744323),(1135,3383607),(1136,4464634531777360658488),(1137,2629943),(1138,292764214899187734),(1139,2810167),(1140,1292563883072208918),(1141,3449175),(1142,2810143),(1143,3247018808625449877526),(1144,3383639),(1145,3209985700644520189978),(1146,1292563332980850710),(1147,28186107942),(1148,1049465169229701263),(1149,1040432131183337622),(1150,9150593984536427307062),(1151,2892119),(1152,932347937941610635),(1153,869293696008290350),(1154,1747451636638908482),(1155,788217906391629963),(1156,986376289995923603),(1157,842261101920067731),(1158,932353986396545191),(1159,133606032556210),(1160,16309330098),(1161,846779546229497995),(1162,103366643826827),(1163,842270997189091467),(1164,23689961532),(1165,986391133402873998),(1166,986407080079573139),(1167,7084265876919165763648),(1168,7932924192900087103622),(1169,842260551895662682),(1170,1058448728581857446),(1171,788217356300238987),(1172,842269348257251467),(1173,14430003350),(1174,1062978718233223343),(1175,932341340804694166),(1176,69521204589670402503540930),(1177,1094504467595583658),(1178,35738154819622),(1179,986406526632845459),(1180,1094503917571162290),(1181,1121524408642306150),(1182,127008023109774),(1183,2744607),(1184,1085494517078286505),(1185,932353986195079302),(1186,113810930253963),(1187,396364600662286358),(1188,990912328639307915),(1189,1044962120432017583),(1190,1040432130981970062),(1191,100617327722526),(1192,85766269542459),(1193,842269348726947979),(1194,824246703410593939),(1195,15503745190),(1196,35737886253078),(1197,1094477525197996179),(1198,16309330130),(1199,25841073643542),(1200,1035923583082487942),(1201,869297544702107818),(1202,842274297670262931),(1203,842274297670213779),(1204,1085494518286459078),(1205,129206173802669),(1206,127007485706375),(1207,120406858686539),(1208,20871389240),(1209,118211392684167),(1210,113812742463623),(1211,118211392954503),(1212,968361341596418201),(1213,1116998273120780461),(1214,1695939),(1215,8486484158686758821927),(1216,968387732895285383),(1217,1544801199621603384),(1218,117660696977494),(1219,130307833036972),(1220,113809588076679),(1221,102816753819802),(1222,8670987648569691291822),(1223,16616688737389691836617105506075492358),(1224,13872496542762679066649),(1225,1400686012351053880),(1226,9150639008432972570679),(1227,35738154819626),(1228,113810661818503),(1229,932332544376029319),(1230,1292589721595535402),(1231,932341341542793351),(1232,1008927826727501980),(1233,292764765796057110),(1234,175934544551992),(1235,8265136746105329164440),(1236,1116976274834137143),(1237,8966104026902922125513),(1238,990912328639144095),(1239,13872496542762075086873),(1240,13208332681418425950255),(1241,932333094467453063),(1242,129207784136843),(1243,1058466322848465038),(1244,16107962574),(1245,129207784038539),(1246,175929981149239),(1247,16107815009),(1248,131951596675096),(1249,7084261359569871495198),(1250,131956429406286),(1251,986406529451647123),(1252,8634062628074900676755),(1253,118211393175753),(1254,2398346976349900914710),(1255,4464359791307088150553),(1256,990912328639144083),(1257,103915594293390),(1258,96218677321870),(1259,133057014022241),(1260,14698438810),(1261,1013416029702013078),(1262,1022417731398590602),(1263,1058466323049865370),(1264,1693481561116835896),(1265,1116998270905163831),(1266,116009685147786),(1267,932336942758183047),(1268,972895730905194646),(1269,8080624275417260540046),(1270,131954280882240),(1271,1094495120404332698),(1272,69519986937908557633470598),(1273,1040449725315760270),(1274,1058469622188712090),(1275,824246153117778006),(1276,1058469622188753101),(1277,118211594215559),(1278,8412710711340798935190),(1279,113813010899103),(1280,972895728220422279),(1281,118211594494102),(1282,986406526565638286),(1283,1080969475833340072),(1284,8412728726839155589314),(1285,968389382498336903),(1286,8080646800015419990166),(1287,1116998273120706712),(1288,968361341394993287),(1289,123707943673920),(1290,123708884123712),(1291,8412728729038447247554),(1292,986402131606552718),(1293,1693488158186733624),(1294,9003105606939157643476),(1295,19260629034),(1296,113812541137055),(1297,1035929630799093894),(1298,8486326530506415587462),(1299,70729281732942006387622062),(1300,8539496118570289373311757392994342),(1301,131956025802831),(1302,1094477526070509718),(1303,1094477526070542490),(1304,869297544030929050),(1305,2029367053930761338902),(1306,1053937981860438159),(1307,436899747295928380),(1308,9150679559526484951190),(1309,8486331036855090659496),(1310,21542199322),(1311,1094498968963555482),(1312,1013412731167121555),(1313,129207314800838),(1314,1121502422369616022),(1315,1585320401323089945),(1316,851228162691358751),(1317,292766964886265882),(1318,15369650290),(1319,120410617782426),(1320,1288077324264357913),(1321,1094498968359362743),(1322,1094475876803010707),(1323,8634067138824709456076),(1324,252231819058208790),(1325,1441220604597829661),(1326,986391685037965471),(1327,123159128227894),(1328,8670992143371883397274),(1329,13208413754460270772294),(1330,134702725243050),(1331,3579060201952221806617),(1332,1040449725517127830),(1333,1013413832088191132),(1334,1099011914909311159),(1335,986376289995956366),(1336,3247018815222519644185),(1337,1040449725516931207),(1338,238048629981240),(1339,102815746965565),(1340,4464548965583463874585),(1341,396364601467592726),(1342,1288077325875011610),(1343,3247018808627060531226),(1344,157784281153592),(1345,8966176068551893532811),(1346,932347939149660299),(1347,1085494518957400233),(1348,23018872888),(1349,972895730904776839),(1350,824256049930616982),(1351,3579082729849721864214),(1352,73450914556265487358607560),(1353,932348489509453963),(1354,932332544376094859),(1355,1080993118353596618),(1356,869295345343209638),(1357,73450914385104509913620614),(1358,8966198612941531087050),(1359,950360688727310483),(1360,1288114711418036255),(1361,127008761307271),(1362,12618009843415447429145),(1363,131956429209654),(1364,4612122915974116999197),(1365,614085967264501865862003212471),(1366,7158129430352400441490),(1367,118761685926023),(1368,13893189767),(1369,932356735510749238),(1370,1040455771153162409),(1371,1121529913046130869),(1372,70126220951341723301773506),(1373,8301908634863651774621),(1374,73450582312183786861117594),(1375,1117026313418997970),(1376,1441218405574606873),(1377,16242262202),(1378,544983389170819097),(1379,12214558774),(1380,12214689846),(1381,118211594018951),(1382,113652309244507547402813528),(1383,8929264583050610270409),(1384,8966203116541158547657),(1385,1121523315976626377),(1386,74962366992199753001500882),(1387,1094504467595583690),(1388,972895730301067417),(1389,12214755382),(1390,1085496717980950733),(1391,14631223350),(1392,176478126571608),(1393,21542330410),(1394,8892389100502855794830),(1395,8966104026352293486731),(1396,1058466873409224843),(1397,1058466873409495179),(1398,1062978718233125003),(1399,1058470172011749515),(1400,127008761258150),(1401,157236001693727),(1402,74962440756647601322213550),(1403,3579082729848245280797),(1404,136355885252797),(1405,1585335794821431325),(1406,1040450275608019079),(1407,73146911988722182323912850),(1408,8929066404872709161106),(1409,11437508310082001494038),(1410,1058472370967634059),(1411,846779546028187787),(1412,1058449279075721355),(1413,8929215044004330766538),(1414,1540347076943732806),(1415,8855495625551522644155),(1416,1058452027854921882),(1417,1094478076094898315),(1418,1094477526137757862),(1419,1040450275608092807),(1420,972895730502123655),(1421,8560329705972183711912),(1422,8929061901822569136274),(1423,1085496717980852429),(1424,1040450275608289415),(1425,15053020595190619529226),(1426,846779546028163211),(1427,8929070911221921120426),(1428,842273746773524627),(1429,1094498968963309715),(1430,23689961528),(1431,1288059732078313497),(1432,130306826453197),(1433,1094478076094898330),(1434,1121529911972421813),(1435,73450729886136926427529384),(1436,1058470171944239243),(1437,129206509478086),(1438,73148867582310617599099087),(1439,1044962122311327951),(1440,123707272585270),(1441,1058466323519676623),(1442,1040451924875927757),(1443,118761685901447),(1444,120410416398475),(1445,1103511116020621519),(1446,68916852301775236653883546),(1447,1062978718233125037),(1448,129207784562827),(1449,127007486197961),(1450,1058472920723677391),(1451,8412728729037172129949),(1452,13825916982),(1453,13208413748962376736809),(1454,986403780672577695),(1455,65894353330339971014918343),(1456,20268277807),(1457,1013430326238896275),(1458,1013428126947156118),(1459,127006881923177),(1460,8966176086144348250251),(1461,129206508961931),(1462,1094493471136735379),(1463,1121529913046376658),(1464,1121529913046393045),(1465,1094495119531794579),(1466,851283146058317978),(1467,123157516771382),(1468,102816485294234),(1469,563003285641371677),(1470,1117015867454570701),(1471,968374537145409671),(1472,819754099772031030),(1473,1058449279075868826),(1474,1116992773347090489),(1475,1090000317876617386),(1476,1058448728716075162),(1477,1094503917571096746),(1478,1058448728715903115),(1479,1094503917571219669),(1480,554655172828305338993608933524),(1481,102266796220470),(1482,1085463729074946190),(1483,8486322025257252274310),(1484,896312544523829383),(1485,120960977551507),(1486,396364600662286361),(1487,1044962122311000233),(1488,1013412731167154318),(1489,113812742463647),(1490,227054453342278),(1491,1094478076094881962),(1492,71032730812578762820239498),(1493,71032730812578761746538634),(1494,1094478076094660755),(1495,129206173704365),(1496,601707171482019217629267410998),(1497,1121529913046163637),(1498,7969961801734012715143),(1499,1040428282691272873),(1500,103366643761299),(1501,129207784317098),(1502,7637771786870221488182),(1503,157236269932573),(1504,869295344068018311),(1505,67707852753721205614714937),(1506,131956429013022),(1507,7637861869308599156870),(1508,986403780672282771),(1509,7969961822627082592394),(1510,571996609764109550677930729494),(1511,8523269561548874842287),(1512,69823878784448976383066262),(1513,864795044317855900),(1514,864795044317896860),(1515,292764215704494102),(1516,4908875494824631247585896018624655),(1517,873796744135131270),(1518,8966135548799832473746),(1519,8265118731706551247004),(1520,8486470663288824971407),(1521,8486470663288824971398),(1522,69521315270132641979064454),(1523,1896081971361939512),(1524,123159127662688),(1525,1094498968963571890),(1526,1094498968963571893),(1527,73450582456316567458594962),(1528,74962440815199344548593811),(1529,1040432681274695830),(1530,103916131229862),(1531,7158124910807975280774),(1532,968387731083485319),(1533,16443449524),(1534,8043748777478558138458),(1535,8523413684433464967302),(1536,127007485845639),(1537,73147133372170714242826386),(1538,131957301944492),(1539,968376734960574611),(1540,7932816107608877383704),(1541,1040455773166624934),(1542,69823878766432928203858114),(1543,69823804979453883109982342),(1544,1058470171944542378),(1545,559615094083333523927737614442),(1546,125908511481958),(1547,977399330532155534),(1548,1445686270402904102),(1549,8855495625552529277082),(1550,131957301805245),(1551,127008760782983),(1552,1040450275608436886),(1553,1080987065670254726),(1554,118210788769881),(1555,986404327542382734),(1556,72846525446946367144100034),(1557,1040455769877831815),(1558,599229175598864247485581377675),(1559,963870386017198219),(1560,58639691477383589835980938),(1561,4746626127560582752351983150293134),(1562,8486511180284925698087),(1563,73753440987893553203069062),(1564,35737886384170),(1565,1099011912090706067),(1566,9039449580055466311736),(1567,56524034363536096271450254),(1568,131955221282874),(1569,1008919579114479680),(1570,131956428636239),(1571,1080977173152276544),(1572,69521499588903459315114023),(1573,932341341543014539),(1574,12617969311018801094687),(1575,8264843975289668640829),(1576,125907906732129),(1577,1080987069697146934),(1578,1085496717980573866),(1579,1008919576832778270),(1580,1080987069696950302),(1581,1080987069697228864),(1582,131956429291584),(1583,8855495625550381531290),(1584,1089970077414260850),(1585,8412584591307564245127),(1586,564559297937638673671957897362),(1587,1117026313418735794),(1588,986391134678106271),(1589,788217906391597191),(1590,788217906391621767),(1591,8412526042313250930856),(1592,13825949793),(1593,846779545692659851),(1594,7158183480145401471146),(1595,1058472916629209118),(1596,131955221053470),(1597,810742502202261534),(1598,864790096045736000),(1599,113262583488576),(1600,1117026313418776754),(1601,601696894284332867983982583872),(1602,113262583357504),(1603,123159128309824),(1604,4464634536726975152184),(1605,7084391984856363483200),(1606,1116998273120755879),(1607,986399381686542483),(1608,8523413693231168536710),(1609,1094503917571063974),(1610,8486466149785069477952),(1611,1094503917638443174),(1612,833262149740863630),(1613,101716571013289),(1614,995415378779332754),(1615,8080642281020750913695),(1616,123159128260666),(1617,6862977020473640075402),(1618,16108003425),(1619,13825441889),(1620,133054732320865),(1621,136355548954703),(1622,788217356300238983),(1623,842269349196808334),(1624,131951865110556),(1625,119857237205085),(1626,824254950485901447),(1627,8264857502583775559738),(1628,1013397337601654926),(1629,1080944184179867727),(1630,986391685037899935),(1631,1080983763846643791),(1632,1080983771161567322),(1633,9150287705671201398812),(1634,9150566928848098377817),(1635,13826007137),(1636,73450730012249808406995078),(1637,73148055835466941607329927),(1638,8634062630277010899082),(1639,968370137823658119),(1640,15034073212),(1641,15033983055),(1642,7932924197847889428614),(1643,9150688559029829476539),(1644,6936818038314403881103),(1645,8855301933930013384768),(1646,968383331963191431),(1647,12987489725868378169432),(1648,12987624833859279659095),(1649,131954348327009),(1650,8966104026349072146571),(1651,7600878270131204579382),(1652,995412079573213340),(1653,113259899133976),(1654,113259899002904),(1655,1058470170803527855),(1656,8670811983991209574535),(1657,121510666248348),(1658,65289927304997658451706002),(1659,1040455770549117063),(1660,119859653353536),(1661,96768768532615),(1662,8892141388779454971934),(1663,1085496717980590253),(1664,1058466873409249419),(1665,129758144512139),(1666,846779546229629067),(1667,1013431425616298014),(1668,1657391190910009447),(1669,113260301656094),(1670,990912328639144093),(1671,981871586695684126),(1672,1094503917571219657),(1673,128104850071694),(1674,14631305280),(1675,131951999180830),(1676,14631026718),(1677,614090803558139179633424580776),(1678,5030631863957386563715866889134251),(1679,56221839824645732097507474),(1680,981901830581215370),(1681,9150404801458388541468),(1682,837756402579759239),(1683,64986662710816038026526806),(1684,52896666536813259746492494),(1685,58639839069350577686372486),(1686,1008921775722152029),(1687,1982682),(1688,7969822201690503487641),(1689,120406858768467),(1690,129207314800782),(1691,113260167438364),(1692,68613661539609205741576364),(1693,7158129430351393734795),(1694,8671001163217602461900),(1695,1035941172315086919),(1696,851281496925184150),(1697,1094475325906346131),(1698,9150666051479267508390),(1699,1035951073422876774),(1700,1117019159747502185),(1701,10552402401351715782687),(1702,824246703410593945),(1703,8707921672960638042284),(1704,58639654547857848767987850),(1705,7637740263321761865758),(1706,1117012562409168989),(1707,113811198763143),(1708,1080993118353195178),(1709,4624869764775942602002249773301894),(1710,8412584591307564245134),(1711,1116991675178483832),(1712,136902083346496),(1713,8634098664021563957402),(1714,7195054434899507363926),(1715,124523971651311920491274296),(1716,129207314800775),(1717,8043492070650799120522),(1718,1058442681200779430),(1719,927828395059961990),(1720,68915893012529460567990440),(1721,846779546229465235),(1722,968375087236792473),(1723,9150679559526753444023),(1724,614091710362990689268201234599),(1725,614091710363008705866069606569),(1726,68917073748281861346967709),(1727,7896102778290429952151),(1728,9150675030637351862389),(1729,133054732320881),(1730,133057014775922),(1731,13825441905),(1732,124806650757288),(1733,8412557571359201657000),(1734,564559297457987292910505246854),(1735,8412526040113757872262),(1736,13872496542763753201720),(1737,8670843516337842946223),(1738,131957167513787),(1739,113811198918791),(1740,1099011914909573335),(1741,1094495120471548039),(1742,990912328102273181),(1743,1058466323049701515),(1744,68915671624569631903293594),(1745,1094478076094898346),(1746,896317493198766215),(1747,1094477526137757831),(1748,68915671629080378624761991),(1749,5829869268257387700254),(1750,102815746203699),(1751,101167351849095),(1752,1103498469489172659),(1753,238050106335263),(1754,842270998262898835),(1755,8670987630975357599883),(1756,1080993118353236138),(1757,968375087236792467),(1758,1040432681274720431),(1759,69823878640316744065187990),(1760,69823804974949733793865862),(1761,13208413754460270772262),(1762,1040437628540108969),(1763,66195846802871445708161179),(1764,7600770183740147687454),(1765,8671010152272834715817),(1766,11437499272096421175318),(1767,8375664084311025746090),(1768,1121521114201645228),(1769,1094495120404078731),(1770,123705259589656),(1771,1053941280395296874),(1772,846779546028318867),(1773,1026919682631098536),(1774,9150679534237381918888),(1775,73449364818067722708861100),(1776,927840490828922958),(1777,8486430115490425069607),(1778,3837386691972967030826),(1779,963853886832238615),(1780,1008905284121591904),(1781,7896044219949998620695),(1782,963870386016215063),(1783,1035926881885814886),(1784,463901001343295510),(1785,9150620988537844391975),(1786,8966144560948835467414),(1787,65289927305004256930644102),(1788,15033172027),(1789,15705309280),(1790,837769598330101899),(1791,15034171488),(1792,16644989123),(1793,8265127744950032482400),(1794,1008917926290366560),(1795,1094498968963342483),(1796,8965986917367544127627),(1797,73450914497694500866375827),(1798,1094498966815842487),(1799,1099011913835569335),(1800,8966176069101918019757),(1801,73450914380600910689001650),(1802,16107143265),(1803,68613513974664914764382374),(1804,73450914497709894297575559),(1805,4611978783191573176346),(1806,972895731106341011),(1807,87971601793159),(1808,463918594066341919),(1809,118761685672083),(1810,391848905400434713),(1811,792729753027199111),(1812,1013416029702013070),(1813,7084391996402779259034),(1814,157783073046566),(1815,211692274780987414),(1816,176477455179807),(1817,188022327369750),(1818,16242262141),(1819,108202661326189092844003375),(1820,8338820125312871612444),(1821,932341341542989959),(1822,126457662455905),(1823,1117024655493505111),(1824,128657893859424),(1825,1121523314097201318),(1826,3210026235790281293849),(1827,6715326495140123959319),(1828,564566551012904980684949651611),(1829,1040455772226789511),(1830,128657893621851),(1831,463043374290034030813263478815),(1832,188572083085343),(1833,128657491869774),(1834,103915324973103),(1835,842270997188452399),(1836,1117024657037074511),(1837,133057014005867),(1838,7158165463545855164550),(1839,131955221332032),(1840,1080949679992610877),(1841,8412557569709464420506),(1842,1441288228522434615),(1843,123314123386405015691821122),(1844,1785915),(1845,15571148995),(1846,8080601748622762098766),(1847,16107651184),(1848,1090003065044353121),(1849,1094492919233421465),(1850,25841342079002),(1851,1080966171660509242),(1852,8634098644228005576842),(1853,16108044400),(1854,113643491624268673533354039),(1855,1094478076094881946),(1856,16107913328),(1857,113258020085857),(1858,9150512902143969075257),(1859,74960116241692341310070841),(1860,8412526040113757782044),(1861,1080977172749623354),(1862,1080962878159519856),(1863,129205704016046),(1864,1396214294466838550),(1865,105565599539264),(1866,1026919682966642856),(1867,1053944579467083944),(1868,15704490099),(1869,601707776203323071159241900200),(1870,931005871798895159290219675704),(1871,136355146842232),(1872,136355147104376),(1873,73450656238788712510881960),(1874,1523819),(1875,128655344189494),(1876,15704768542),(1877,72544293992038858136846504),(1878,1982523),(1879,1982650),(1880,16107814971),(1881,126458467950694),(1882,8670956114573656211590),(1883,436899197472727065),(1884,981883686357368922),(1885,8855473044873370263623),(1886,594280735670675088030044512281),(1887,12987624833859011223643),(1888,9150422813660022513722),(1889,1094503917571096749),(1890,1116976278793887833),(1891,1288147151776579708),(1892,1116978477548707933),(1893,927827291655610446),(1894,1089970077414260861),(1895,963853891463290969),(1896,4340891272430838562644104739750034),(1897,8080511660135526703197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b4c76ac5430cf9 0x150c3514ed38862 0x181c2cc86e69daf 0x3b4e76b8ed3089a) (w 0x204276bce831021 0x3b663d8837d0ad2 0x106c558803711a5 0x202c1a48d351736)) (q (w 0x107c42a4edb9d4a 0x22c76c8edb10ab 0x30da769ced30d7e 0x3407e865d17e2) (w 0x87c6d3825d1da2 0xf9476988d097e3 0x3b6e18a8b9c9da7 0x175a75ec3e51d79))) (q (q (w 0xb047084edd88be 0x3af413c8de11dbf 0x78c2b48edd166e 0x1ea41be8e7a9d7b) (w 0x15a476c853f1d7a 0x87c7098bf09d7b 0x28b25f8c5651c02 0x6444b68ee1803e)) (q (w 0xa9407e815512db 0x188c6c482c11c12 0x3af45f88a2718ce 0xefc7698565043e) (w 0x28ea5f8c1e30186 0x1f3c10f8edd1c26 0x3b4c0f1856517e2 0x15a429e8e7097e3)))) (q (q (q (w 0x3a6440a4e139db2 0x35cc7684e359c6a 0x36246c58dbf057e 0x5041744e7188de) (w 0xb045888baf01e2 0x5061a4844b1ce2 0x3fc1518ab102a5 0x323c6c48b11037a)) (q (w 0x118c0a0827905ba 0x38d41a48b3d1b2a 0x30c0f18e130ad2 0x34bc5f88ed3077e) (w 0x3adc660414197e2 0x15a42a18e8a97e3 0x35fc2494cc19db2 0x61c22f826104b6))) (q (q (w 0x2f43708bc89aff 0x9fc54c825d030a 0x107427d8a969793 0xc4c5214e718836) (w 0x2f2473880d714ce 0xefc06183491afe 0x202a533c56904fe 0x299c5e4cea50e96)) (q (w 0x23440a081e31982 0x594114846294cf 0x15a459e8ac28453 0x299c11483bf1c26) (w 0x8a6468814104fe 0x2fc466b8307065d 0x382c61b8d73097e 0x35ec006806b12b6))))) (q (q (q (q (w 0x61c05e8e0118ce 0x2c546d385690aca 0xefc061821f1112 0x8a40a0827f02ca) (w 0xc9c6d789b6865f 0x36fc12d806d017a 0x58c59e8463030e 0x30c2b48e3502ce)) (q (w 0x384c697827f077e 0x5061148141065e 0x2b54459825717d5 0xe5c4ae845f1a8a) (w 0xf6c0148be28453 0xebc55f432f84c2 0x98443e8bda94cf 0x1752561c9611476))) (q (q (w 0x21f40af4b3d9696 0x2cf4280822117e3 0x380456182791b12 0x27bc2b28229152e) (w 0x15a41a4886d06e2 0x55437e4229872e 0xc8c30180b11692 0x2faa539ca7314d2)) (q (w 0x19dc6cd894917b6 0x188c55f83af1166 0x15947008a731167 0xe5c4ae85690452) (w 0x2b0e5a585168453 0x2b0c61d887d02a9 0x21b44f78371152e 0x29cc45983970692)))) (q (q (q (w 0x59413f85651c02 0x26141cb895d0452 0x5040f18cc70ad2 0x1f5c6628cde8453) (w 0x133c6ef48b39d7e 0x1bf41ec495d84f2 0x8a611488d0930b 0x29ce0b28d791531)) (q (w 0x26fa54cc2791bbd 0x2d26541803716d6 0x15942eb8dbb02aa 0x3b7c54c8da700c6) (w 0x5522ebc21f0ad2 0x18d25a5c0b10172 0x12240c883db0736 0x36247048b4b145a))) (q (q (w 0x18c2b28c670c46 0x330610f85d7144e 0x330413f85651af5 0x8a410f85d7144e) (w 0x1bca0a0c14103c6 0x14f440642299d9a 0x30544c245d79022 0xe0c2eb49858646)) (q (w 0x331e2a187b09983 0x126c4384cd78e7a 0x1bf44398603159e 0x351423b8323182a) (w 0x2b3e2a086dc8937 0x261260ac37d0f59 0x34140b0498588ee 0x258e1098963057e)))))) (q (q (q (q (q (w 0x337e5888d8918bd 0x2c3a682c4710915 0x1bca588cb11082a 0x15a46604d798a7a) (w 0x14f43d841418282 0xc8c1ec4cc18f5a 0x377e0e384c69aff 0x3c0b780091b19)) (q (w 0xf6c19884049b1b 0x5c44af4e1387ae 0x5060a0885e9d33 0x3a9670886231aed) (w 0x3af601383cf0c55 0x5044e0c5691381 0xc14739883e9d7f 0x380426f800f16a2))) (q (q (w 0x26fa41fc47308be 0x340c41f8ec3069a 0x15a422f8d45029e 0x2f2424c88771c02) (w 0x370241fc5651d7e 0x2ac5e4845f16a2 0x397441f818704c2 0x380475f88770932)) (q (w 0x3aac6a7483f8aca 0xb2e16482cb1b12 0x85241fc83f1d5d 0xc944b04215813a) (w 0x2ac19783db04c2 0x3a2c2a18ed6865f 0x8145d788d10692 0x4f40f182cb05d2)))) (q (q (q (w 0x27bc1e280628597 0x113404285ff11e2 0x39c420f838504ba 0xd3c077841b083a) (w 0xb2c22d815d11a2 0x3afc2b488771c02 0x38fc03142cb8aca 0xb2c1ee80d30156)) (q (w 0x15942b48ebf027a 0x40401b8b6a8597 0x28ec46883491ce2 0x78c16589bf10ee) (w 0xb2e41f8ebf0ad2 0xdc2628c050835 0xd3446883731062 0xb2c0b1845b02ba))) (q (q (w 0x15a475f89bf10ee 0xb2e2b28e0103c6 0x1d4241fc02912c1 0x3aba681c8170a86) (w 0x2702165cbc90596 0x5060a082cb0502 0xb2e40685470fa1 0xb2a4e0c56919c5)) (q (w 0x38246c442cb8706 0x29cc513814f18ce 0x87c76e8b151c02 0x61c0d4848c944f) (w 0x337c07f82ca99c7 0x36544b18e5d038e 0x78c28c8967144e 0x3afc2b482810932))))) (q (q (q (q (w 0x289c71a81411382 0x12640f1851912ce 0x5044e08ebf0502 0x2bac1d08d9e8597) (w 0x39744b1cd2f1c6a 0x61c6df89570156 0x289c165816302ce 0x5040f189670932)) (q (w 0x3afc14089c10a32 0x337e0a884c68597 0x10726dfc68f1d11 0xd244d0c41b1342) (w 0x47c1bf80d70f5a 0x10c422686070b32 0x34bc225853d0d2e 0x10c61f18ca71c6a))) (q (q (w 0x2c2a6e0c53d0f89 0x2c2e1858343152e 0x38045398b491cb9 0x146410f8b371b4e) (w 0x2d262b4828112ce 0x8165dd81bd0409 0x38fe161813d05d1 0x3564744c1c71cb9)) (q (w 0xcbc0314e8b9b2a 0xd8446a8b110862 0x84c71f8229037a 0x15a41408a3b040a) (w 0x2d2471a8d2f08c6 0x5044e08ebf0596 0x116c745420583c6 0x38d4102896702c6)))) (q (q (q (w 0xb2c2b48b4908c6 0xa044e0814103c6 0x1efa0a0c85f1d7e 0x26fa102c66b07ca) (w 0x215c3de422986ea 0xb2e02489be8503 0x2daa197c5431135 0xcbc70a44318092)) (q (w 0x215e1cb8aca865f 0x257242fc569065d 0x9fc1418e0102be 0x14f4469446788ce) (w 0x354a4aec5f11137 0x49c6d549c180a6 0x28ee0528c08824f 0x391a19ac4710669))) (q (q (w 0x446b24b11848e 0x30261df8d269693 0x35ca375c3010dd5 0x84c55e4d2780da) (w 0x354e1118e0a957b 0x258a61bc007186d 0x8ec6a04963801a 0x187e234861e9a83)) (q (w 0x35ea5a6c9d91699 0x117c27e4d6582ca 0x49e03581269ae7 0x30da5a4c0151691) (w 0x258c7574c37802a 0x2c2e56e8b0a92c7 0x4b26bdc03b1859 0x2f66603812917b2))))))) (q (q (q (q (q (q (w 0x97409182e10549 0x3a22091c2e5043e 0x2b40a84dab9b2a 0x36ac71a4e0b8166) (w 0xa9410e8bc1054e 0x217c2b4812305c2 0x3ec6974bc18282 0x50442f81231782)) (q (w 0x54c155412385ca 0x255400f8d7b1c16 0x3ec4ec812b0252 0x50442f81231a5e) (w 0x3dc5418a7292ab 0x38045138e5d166e 0x159452a8da7043e 0x217c0a081e312aa))) (q (q (w 0x3cc45e8150944f 0xb0470488691b46 0x255410f8a991c02 0x5040918a270506) (w 0xb2c0a7412390be 0x98412e821d1b5e 0x22bc1df8b49016e 0x3ec6658c088597)) (q (w 0x87416580b7024a 0xb9405b826104ba 0x48c2b4885f0282 0x48c05b885f17b2) (w 0x3cc23342cb8282 0x382475282a50322 0x97454c82830582 0x2dc165821f145a)))) (q (q (q (w 0x48e0a0885f0246 0x376a0a0cd090fa1 0xdfc3d542cb83b2 0x1f9c29e87e285cb) (w 0x22f62b5812308cf 0x3b744aac7050fb9 0x14fc2a187df0e86 0x22f609188bd0fce)) (q (w 0x1ad2513c0851d31 0xc5439e4a739b92 0x15ac45e4b498e92 0x2f0618a87ae917b) (w 0x22f25ecc2f909f9 0xafc6af48bd8aca 0xafc6304ccb8582 0x38cc3ba4c618582))) (q (q (w 0x36ae1608a989af7 0x35626e4cdf90e85 0xf9c3344df983c2 0x275c3f14e098f7a) (w 0x24960bf89249c67 0x351271fc21d02a5 0xf8c3a14e47831a 0x365463a473f8e7e)) (q (w 0x70c6ac4d958386 0x255c5e74e898582 0x2e6c2f84e8b831a 0x3aae0258b6a9d33) (w 0x3afe3f383e30f89 0x205a766c53d1021 0x3b4e4098ed18a7a 0x2aaa76bc5410f8d))))) (q (q (q (q (w 0x1f9a555c2f50606 0x28244984ed98706 0x126a76fc39713f2 0x2cfc6058985034a) (w 0x26161cb84168937 0x1f5259fccbb0da9 0xf8c6f441418282 0x1d42771c6d91abe)) (q (w 0x1cfc3a84ee58a92 0x2b161c28ac49dcf 0x15ac2b488bd0a39 0x22f66ca8e348a3b) (w 0xb9e2b482e705c2 0x2f400a806b1a55 0x70c6dc82e89dd3 0x118c1738e351d12))) (q (q (w 0x376a173c5690a3a 0xb7445e4e89836a 0x14742b482e705c6 0x24540358e5c85cf) (w 0xb046ee48bd854a 0x369c0bf88bd057e 0x380410f8889162a 0xb747528a98917b)) (q (w 0x2aaa45ec21f117a 0xb9a54cc2ff05f2 0x3192173c51d117a 0x96c5e7821d0426) (w 0x6d412848bd831a 0x22f417182dd1a72 0x6344ab860f08de 0x94628e856905ce)))) (q (q (q (w 0x5fc44c42e390be 0x217e1108dba85cf 0x374c0fa8aad19c9 0x15ac1718dc8917b) (w 0x5446ac425184a2 0x2476058891c85c7 0x2aae3118abd18cd 0x28b25e7c21f1506)) (q (w 0x15b2672c21f13e2 0x258269cc2510896 0x2cf4561825f02ca 0x8740588a2484bf) (w 0x259c5118b289587 0x2ac31a4967813a 0x5546bb8e5c9b77 0x2a5c5cd4ddd9c02))) (q (q (w 0x27c45944eeb8692 0x3bb65108bf693e3 0x21a2777c54b0eb9 0x8740a8486981ca) (w 0x1eea778c2a7054a 0x15144024ef3843e 0x21ae43582d68a8b 0x106c1c2841f151d)) (q (w 0x153c36e4a8f883a 0xf5c0314ef58d92 0x248277bc3dd07c6 0x2ce2490c0f513ee) (w 0x36ec32649f7838a 0x3be610e82aa9b77 0x3bcc2f84efb8386 0x3bce0aa86dd0a8e)))))) (q (q (q (q (q (w 0x27640a981510555 0x30c1464ef39de6 0x36ec72e815d02c2 0x1d7254cc3bf1532) (w 0x11c4574dbb8a9e 0x8f4064828c915f 0x2db4131807702fe 0x2c4110839b10be)) (q (w 0x3cc07b86088193 0x3bf618a87ac90bf 0x7d2414c0411051 0x27c277fc9bb1776) (w 0x2b0c54c49f1843a 0x131c17b81529e03 0x3c0e77d81c30556 0x87c15581c31555))) (q (q (w 0x3bf677e87fe9557 0x3bfa173c20105cd 0x54c6334eff838a 0x234a782c15502c2) (w 0x13542754f078a82 0xb643b74f0983fa 0x3260648a989e17 0x3c36100817f03e5)) (q (w 0x99413b88770cbd 0x1afc20486709e1f 0x3c0470589670f8a 0x9445e788d30f36) (w 0x87c15585410896 0x23445558ce5010a 0x331461e44099a5e 0x1b744b38f0f186e)))) (q (q (q (w 0xab45558ce5179e 0x34bc468821f054a 0x102612884090eba 0x2ce24b3cb251de1) (w 0x1932555cf030386 0x3bdc20e80ab069e 0xf8c031891d07d6 0x1d454f4b2587ba)) (q (w 0x249c4978352953f 0x249e5e78ddc86a7 0x383a59ccc950eb1 0x249c152839d0c62) (w 0x1b847794bcf843e 0x3abc20c8aeb1e02 0x29e43364c959c6a 0xf1c7638b390a7a))) (q (q (w 0x3c3e0428e0b013a 0x1dc6a081110599 0x3c4610e82ab03ae 0x23c478787b71d8d) (w 0x113430385ff0b32 0x274287809d1c16 0xab410e82ab1e22 0x3bc47808ef30692)) (q (w 0x38d44ec8d9f083a 0x102464a841f1d5e 0x3bf2763c2510896 0xc4c1b78d3f0a7a) (w 0x1edc3e24ef38786 0xf8c4268ef28f6f 0x131c0e38f010f6e 0x107c7638385081e))))) (q (q (q (q (w 0x3abc2258251192a 0x2aac23184091c6a 0x118c2048eaf1c6a 0x2afc1ce89268f6f) (w 0x102451f86231792 0x1972426c6230f6e 0x2bd2555c927179e 0x3c1411085010776)) (q (w 0x276420c841d069e 0x2f3e20487b7109a 0x2d2669f85431691 0x23c41e1831306de) (w 0x106c20f844d0bfe 0x3c14031834f07c6 0x27641c2839d072e 0xeec2ea889e992b))) (q (q (w 0x2d244788501078e 0x3c1403185ff0442 0xd3c1a4844d0192 0x10745928bcf083e) (w 0x9445558c950832 0x1edc20489d90896 0x3f44ae40c9909a 0x118c06489b51a5e)) (q (w 0x337a204ceaf1c6a 0x3e449047b791ba 0x2994633484d877e 0x1cc1cf8a99007a) (w 0x87c5298a6d0dde 0x1024064844b04a2 0x140a44fc8a50c46 0x105a490c07100e6)))) (q (q (q (w 0x11344aec385083e 0x164447585ff0786 0x377254cc11f0b26 0x188c4908bc901fe) (w 0x227e44f84090192 0xb340b28233166d 0xf4076891512d6 0x2aae10f8ddd007e)) (q (w 0x227c064825111a2 0x27c44684b258812 0x27c60648b2500d6 0xfc01b803d15c9) (w 0x36242588f0895cb 0x8fc2ea817f060e 0x248412e82630a02 0x3c14038806b00e6))) (q (q (w 0x27c4592ce0115ca 0x102444f8d390192 0x2d2454c83b293e3 0x2a660318b6b07c6) (w 0xc1c1da8d351261 0x2a641cb84170892 0x3e407784c509a6 0x3c1401f8037007a)) (q (w 0x112c1288aab1d1e 0x227c69c80c901ae 0x17b254cc9f10812 0xbc41d4821106b6) (w 0x17fc23683c3089a 0x164c2c8883b11d6 0x97c5a483b3023e 0x97c5f18063080e)))))))) (q (q (q (q (q (q (q (w 0x3f407a85011dee 0x174038806b00e6 0x13b406480d71532 0x2c944f88409113e) (w 0x34e40648409113e 0x97e33b84408193 0x205a204c541102d 0x2c46fa446d8a86)) (q (w 0x102620487d48bdb 0x8ec12c489f8192 0x2a666bb8da693e3 0x7dc0fc81a71d11) (w 0x2c960298eec9557 0xdba5e7c1c10555 0x156c1694c9590ea 0x20742e986250c66))) (q (q (w 0x3fc616455b8c2e 0xd1420b4c2d801a 0xbe417a83d299bf 0x98c051828c9d13) (w 0x5740a781531cba 0x1242b84e8f82c2 0x2f960588be49d8f 0x3bb61a280ff0835)) (q (w 0x302a37ecd050df9 0xc8c2018bcb02aa 0x27461cc89d09a0b 0x245a66fccdf14ad) (w 0x245e604821f01ee 0x295e52b834f082d 0x18b2616c34b1859 0xfd4744462d9622)))) (q (q (q (w 0x2afc0ca8a969623 0xab447041958cee 0x2bc31b4ef38a0a 0xb8e0af82e29dfb) (w 0x26ca784cc2f025d 0x5746a249b38142 0x13c4cd4f0f829e 0xb8e0aa82e29337)) (q (w 0xb8a574c0f915d1 0x3c4e1a48f119562 0x303640c8e891819 0x3c5607980f70bf9) (w 0x2ed278bc1c1172d 0x28465c4bb5816a 0xbe400a8bdc9e33 0x11cc2604f1b85f6))) (q (q (w 0x8f40404f1d88de 0x1c62067c0cf01a6 0x37c438c423d93c6 0xf6278fc6a50eca) (w 0xcb4790c023003e 0x2d45ed4f2387b2 0x3c9e1378bcc9e4b 0x117c1b28677088d)) (q (w 0x2244114f299102 0x11bc69e4f2b8fb2 0xc1418384409a7b 0x3cbe79080589e5b) (w 0x220422f836504bd 0x22062b38c8684bf 0x319a798c37f0fcd 0x26e2799c16d08de))))) (q (q (q (q (w 0x1b43214f358ac6 0x132e26586b88c87 0x1f1a79bc37d0fcd 0x228a65fc561197e) (w 0x2e1416c48a38642 0x59c2388b1a9e73 0x1b42814f3b88de 0x47279ec3d717ba)) (q (w 0x2e458c4f3f91d2 0xf640128bfe9633 0x3d0622f831f15e2 0x34c27a1ca630d69) (w 0x11022fac2250bea 0xc041818e011622 0x29b410f8af49623 0x234c29f801695eb))) (q (q (w 0x3d1622984429a63 0x3392322c3b10c89 0x542500ca2d1402 0x301c26281c7176a) (w 0xfdc41e8670976b 0x6bc73a4f4787ba 0x341c26280dd1e93 0x1dbc4018f47176a)) (q (w 0x1504740869b102e 0x234449680450ace 0x1914223836506be 0x33cc22187cf1e52) (w 0x159c51540459e8a 0x15ac22180450f3e 0x9ac39740458886 0xaf416b44478cd6)))) (q (q (q (w 0x110c2b180448c8b 0x8640da84ce808b 0x28ae70e8cf48887 0xa9245dcb071175) (w 0x1b8a221c2a70886 0x2e45164bb5915a 0x3a40a84cf38322 0xf66d18b33007a)) (q (w 0x21a24bcc0e512f1 0x552099c2c30266 0xca4455486981d2 0x38760c18e429a0f) (w 0x390e194818f0925 0x22b407481510545 0x163a45dcb071176 0x1c7c32d8ae195c2))) (q (q (w 0x21a2794c7a10eb2 0x394508486981da 0x3d1e0728cce9e8b 0x5427a5c8ad0555) (w 0x42c1558f4d8382 0x3d3e10f8b7f007a 0x3d461d883b51261 0x3947a389071e95)) (q (w 0x2abc27d8baa9e97 0x70c45d8b070546 0x13ec06a8a2a960f 0x256c1558dcf1e9e) (w 0x42c08882c718be 0x28242298f4b160e 0x11421f85671a7a 0x24b206ac7cf0386)))))) (q (q (q (q (q (w 0x1102088c36506be 0x3cb412f81111ea2 0x10fe46887cf01aa 0x3cec0ca8d7d1e81) (w 0x9b45144a2b88be 0x35240bc88f71453 0x1dbc4018735102e 0x28ac02f85411d02)) (q (w 0x1143e7843f0ace 0x21a449348f78ad6 0x35f45ab8b6d1632 0x87c76e8f3315ea) (w 0x1f3c022843d11ee 0x1afa21ec43f11a2 0x3c147908f451c9e 0x23de498839b09f6))) (q (q (w 0x7ac2df820d0b59 0x10144bc86bf0b5b 0x205c0bc826d11ee 0x15043b788030e6a) (w 0x131426081af038e 0x3d44220836506be 0x17c79688d1008a 0x1f3c21e825f087e)) (q (w 0x3cdc3d848f78ad2 0x23dc493c5411d02 0x39cc6c448f7887a 0x28045168405030a) (w 0x13140e38f011696 0x2bd41b2835f09ae 0x97c7968f510882 0xeec70749318f9e)))) (q (q (q (w 0x147449843b18762 0x234421f843d11ee 0x349a21fc563087b 0x4ac0978151021e) (w 0x1cba28ec0e51e8a 0x249a3fec7fd02f2 0x10f621f843d0ac2 0x50221fc08911c9)) (q (w 0x173431382d30aae 0x1f340bc84971452 0x159c7a087030fa2 0x1146be8b5701aa) (w 0x39a43a087cb0f9e 0x1c8c3ae826d0fae 0x3c8a06ac43d0faa 0x25e45fe851d080a))) (q (q (w 0x16b435741419ea2 0x6bc0e381790282 0xd7c08884c50e06 0x1f347a8844106ca) (w 0x9b406a8f2d04be 0x1d043e780450eba 0x10f43ea87231cd2 0x1c0c0d78de481ab)) (q (w 0xd941af8111098a 0x3d4424b84590882 0x97c3e881950f9a 0x3542b585691e5a) (w 0x1d043e587cf0faa 0x35621e87231cd2 0x15843e841418ac6 0x50465f419586fa))))) (q (q (q (q (w 0x35606a843d0f3e 0x2c644678a830db9 0x1f2c6be8b5716da 0x65449841418e82) (w 0x1104088879f0f8e 0x3541d880450282 0x10f43e78e690e82 0x110408887030246)) (q (w 0x3541d881410f8e 0x1143e7843d0e82 0x23a409040459cd2 0x446044895881ab) (w 0x9b4091c17911ad 0x65672687c68283 0x97e30385d31379 0x542022cb110089))) (q (q (w 0xd7e1318b7f0162 0x95c0a9801f03f1 0x7c65a43b1843a 0x10f62b187e2880b) (w 0x1a82220c2fb17b1 0x369228ecded0c5a 0x5e451945ad8052 0x28742888e9a8c5b)) (q (w 0x1c0e2cc81208a23 0xf2231bc09f0c6d 0xc541e4474191da 0x23de010819691d3) (w 0x23e60f988f903e9 0x20e2493ce491cc5 0x9ac088493190a6 0x25e615e88c48223)))) (q (q (q (w 0x2032500c08512b1 0xaba515cd830ace 0x3c46d042af81b6 0x287e50f81209467) (w 0x2bd6002800d0179 0xbc00d819d131d 0x47c0f481e700c2 0x8c42cc85830242)) (q (w 0x1c3708be2805f 0x263e1328aa88dc3 0x187e271819f0c3d 0x174c16c802f05ad) (w 0x2c1e24a8e7c805f 0x2c46050809b0be1 0x34ea5abc0f71719 0x2644af4b8d801a))) (q (q (w 0x164c2be86b297b3 0x32fe1988a42996b 0x34ee1c185610ed1 0x1db269ec0fb0835) (w 0x35261f383e51ac2 0x3586707823f1555 0x1d726bec8f10789 0x22541e34387870e)) (q (w 0x38ec0258152912b 0x36d610e8db49b4b 0x1db26f2c1ef06e9 0x70c5cb4e4d8192) (w 0x2754657800e9cc7 0xdfc509875e9cd3 0x39a274dc7591427 0xa1c12e4e698382))))))) (q (q (q (q (q (q (w 0x3c060c684929dbb 0x317a69dcd3b0ebd 0x472791c4c309aa 0x39441e447418e82) (w 0x3cee2cc811e9e5b 0x356a7a0ccfb025d 0x2c9a6adc00f0012 0x2e1411e4f458466)) (q (w 0x3d2e476811c847b 0x2ae27a7c06b0d99 0x24fc1b54ab99cd6 0x3acc401493f8242) (w 0x3a1674287589d67 0x2147a9c82d0239 0x3d5e212844c9eab 0xa9a7acc8c305a9))) (q (q (w 0x28d47844f5b8586 0x7ec63a4f098396 0x25627aec1b50582 0x23dc0f94f5f8a3a) (w 0x13b45c348f783ea 0x3d8603a8226970f 0x125c68485510a45 0x8b611685769ec7)) (q (w 0x281a7b2c18f1c75 0x83444e4a0782ca 0xa9436982a2913b 0x2ab407980568da7) (w 0x31ba7b3c1f5171a 0x1a82637c2c7058a 0x298c3b24f698242 0xe641cb82269ed7)))) (q (q (q (w 0x3dbe6ab892e9edb 0x14ba7b8c23d1ebd 0x3dce1b983750662 0x9727bac14d08f5) (w 0x1fbc6c58e8d0476 0x99470d4f7782fe 0xa7478a86b904ba 0x1da4408818b01ae)) (q (w 0x3ddc16386950582 0x386c51785d69c37 0x259a70dcf7703ae 0x3dde70d818b0f1e) (w 0x3de670d8da30bad 0x3dee07480ed0bf9 0x3a027bcc1b51ef1 0x362c48985fd01fa))) (q (q (w 0x386c0bf87ef1ef2 0x984489c18b1eee 0x326c0ed8e8c9c37 0x9427bbc23b03e6) (w 0x244c7bb42838506 0x259a7bcce1b0382 0x143c781f9006e 0x3de648981c11ef2)) (q (w 0x9427bec56504a1 0x47a128c913148a 0xb642e48591111e 0x13435c82651eee) (w 0x386c10989131556 0x3de410e85fd0fde 0x1512128c2510ed2 0x28b440682510386))))) (q (q (q (q (w 0xa1474642519226 0x944131454584f6 0x3c545e742519226 0x94405680b30bfa) (w 0x244e0d38898911f 0x3ba409082ad1501 0x1e3c64d8cfb06be 0x223c35c8265010a)) (q (w 0x244c13f8769034e 0x3a34128825504a6 0x280435c45458a8a 0x2a061058898948b) (w 0x9943c78d511489 0x2b45224e1b84a2 0x2a0470d801f0bfa 0x594128825504ca))) (q (q (w 0x9e62a282790ed2 0xa8a2a2c38514e1 0x94c13c81b51eee 0x96c13cc25104aa) (w 0xafc7a98768948b 0x1fbc3c789d31ab6 0xdc06b86b9055a 0x29140bf818b0bfa)) (q (w 0x36d4042888f0556 0x231435c488f84a2 0xec463280470ed2 0x84c12b81f903e6) (w 0x1fbc3c782ad111e 0x223e1288db5010a 0x95c0fc80370761 0x223c15182a70763)))) (q (q (q (w 0x294a447c2510f1e 0x2c540c689e50c46 0x396c522c1c10386 0x70c402825104f2) (w 0x35c4114251911e 0x9b439b427985ae 0x2bcc35d48058ea2 0x24e43f148238e62)) (q (w 0x1f7c382853d0fba 0x1bc03687e70a7e 0xa9c0e38e408e0b 0x2d5c720488f8dbe) (w 0x14fc7014c658dbe 0xa6c5e981df0086 0x223c170810f18ca 0x10e36f812b0fce))) (q (q (w 0x1f9c0218e051a79 0x71c57f40438dbe 0x78426e41df96ae 0x223e1008bb689bb) (w 0x2bfe6e688e31169 0x35c1c283130e81 0x319620d841706ee 0x37361a681c5098d)) (q (w 0x265a701c3691951 0xb5a702ce75052a 0xa4c14c8e1b947a 0x333272dce050533) (w 0x1b9600680fd0dca 0x20f2411c0531045 0x684442483d87ce 0x22c2774c1c303ea)))))) (q (q (q (q (q (w 0x1b424b8c26d12e2 0x2345eb4f7784d6 0x3d2606b8f489ef3 0x386a7bfce570546) (w 0x395c7bf80d7055a 0x31ce0e38c729eff 0x168a7c0c8530239 0x25640ce81d30462)) (q (w 0x67650f895f118a 0x3e0e13d821304b9 0x38d2796c0991e59 0x95c10f84631b6e) (w 0x36c418584de9b6f 0x119475e853b098a 0x36dc30c8e1d0956 0x94c10f81631e1a))) (q (q (w 0x36c6025803b0382 0x259c44c81db1501 0x36c42b0801104ae 0x259e7be8037003e) (w 0x7cc540c1fd099d 0x1e6a6d8c2131e1a 0x54c10f85f10a7a 0x14f43364db7843a)) (q (w 0xdf46604ebd8ce2 0x158471a85d7136e 0x9c1298daf043e 0x87c23345d79b6e) (w 0x175e10f8d2f0bae 0x1ae435f84cb09c5 0x1dac1c3875a8997 0x175e2b185d6870f)))) (q (q (q (w 0x1f824a9c04912a5 0x398416b4205840a 0x172427189b78ed2 0x33062ca85910afe) (w 0x1e7a687cd0f0d61 0x39863d88db78a82 0x95c0e0896703f1 0x313c3af49678bae)) (q (w 0x3e162b089b8989f 0x20a42eb4f878ac6 0x7841534f899f0e 0x12ac1bb84cf006e) (w 0x13146ef84630906 0x11c47c48e35069a 0x3e1c2eb8213043e 0x2a4e0e38a929f13))) (q (q (w 0x25ac26782070359 0xd3426284731526 0x95c1298213038e 0x259c7c385610bae) (w 0x87c71a8f890aca 0x94e0e184c2840f 0x175e3a485431005 0x1c2a4b3c97d0ee5)) (q (w 0x182c6b5497d8626 0x47c3504a9391f6 0x175476e85109f13 0x1bbc23a806f153e) (w 0x87c5368a530f76 0x68c4c58dda9f17 0x3e3e04683c69f1b 0x20a45174f9187ca))))) (q (q (q (q (w 0x3e560c38b289f27 0x5427cbc9d30415 0x20fc4464f9980e2 0x121c257483f92c2) (w 0x12be1038260890f 0x319c54c8e6d1579 0x104547488d843e 0x8ec10a80851cba)) (q (w 0x1e741f18e011f06 0x15843d785670f42 0x8567368b33145e 0x8546c482851ac9) (w 0x117c5178b3303ae 0x159c3d080c91cda 0x8562b0888d0f5e 0x64434282c71d49))) (q (q (w 0x9ec1318aa91b12 0x369c4b0c0a704ca 0x87c446821508b6 0xf8c3d88f7d0eb2) (w 0x1ebc2b387a10f3a 0x258454c42158ac2 0x1d6410f845b1b4e 0xf2446c7b11efa)) (q (w 0x2aa46c48685058e 0x3df43ac8265050a 0x117c29f87a892c3 0x1ec410f8c67157b) (w 0x5a455e8f8a9acb 0x85444680c91aca 0x1e843ce83e30f62 0x8562b087af0ace)))) (q (q (q (w 0x23c470783131619 0x37842e485051152 0xb1c1628ac111c2 0x87c064803d055a) (w 0x9dc55486851c02 0x1e741f182150cb6 0x15843d785670f42 0x22367be87590f62)) (q (w 0x3c451784bf151d 0x1aac3118eb70f3e 0x21401380b30922 0x369c0c281ab145a) (w 0x262c0788db6957b 0x369c54c8abd051a 0x9dc5548685111a 0x1e741f182150cb6))) (q (q (w 0x3df43ac85670f42 0x8562b087af0f62 0x98c4fd83971b6d 0x8543d8821f0172) (w 0x1e7c1cb8d0c911b 0xab453c841f084a 0x9dc5548685007a 0x2af67be875907d6)) (q (w 0x98c4b084891849 0x39cc6ba80ab18ce 0x22340648abd0cb6 0x1e843d887af042a) (w 0x15847008567043e 0x22361918c94842b 0xa14007860b1449 0x19bc7398d750156))))))))) (q (q (q (q (q (q (q (q (w 0x2db46ee888d0192 0x3e4a305c21f1e66 0x15043ea488d90fa 0x21dc70686231aa6) (w 0x258640b888d1bba 0x383422f853f1011 0x21de40b8ddd10ee 0x143c1f18961111a)) (q (w 0x15841ee860b00c6 0x28964148a848c17 0x8fc1468c8910ed 0x383c0c382650a0a) (w 0x1cc131825d1966 0x1ac07e892110d2 0x1952146cddd043e 0x27461b8265187a))) (q (q (w 0x87c0c688fb162a 0x3e2a542cb33055a 0x1b8c6a98abd88be 0x75c10f83bf150a) (w 0xf6a542ca2f1666 0x2b06191839b0162 0x18c54288770cdd 0x22346ee828d1582)) (q (w 0x19ba305c60b0ac2 0x158430580c912c2 0x27444686de8c17 0x2586305895490ef) (w 0x21dc51c845f1c81 0x182c3f3866112c2 0x37a2305c561043e 0x383c0c38a0f047e)))) (q (q (q (w 0x1cc131825d19ca 0x339243bc21f00d6 0x2b0455e49618e0a 0x2ed40eb8d5312c2) (w 0x380443b8a2f1666 0x3bcc69348779bba 0x2b0447d850f186e 0x1f9413b80c3043e)) (q (w 0x188c0e1850692c3 0x25843828a3904ba 0x30c10f8ddd10ee 0x158410f8a250ebe) (w 0x28946ee45078c16 0x98a382c21f1582 0x21de61b8c3b1f1a 0x75c15688e10a0a))) (q (q (w 0x37741468a2f1666 0x3ccc1f58277111a 0x87c43b4961843e 0x21de5998a2f03ae) (w 0x18c42a0865d0fa9 0xa345998877141f 0x205c10f8f331bba 0x158410f8961144a)) (q (w 0x18c432e8cf892c3 0x37741468b3310ee 0x143c4b0876f144a 0x158410f8f330e0a) (w 0xa36283860b0186 0x1c16707807310ed 0x349c34c898f04b9 0xf610f8a0f007a))))) (q (q (q (q (w 0xf41ee8b6d0a1d 0x87c7998ddd0e0a 0x32451288171c02 0x30c283828d1c9a) (w 0xf62b0821f0c16 0xa3601480271459 0x141e0c2818b107d 0x98a305c28d1081)) (q (w 0x25b410f860b0a0e 0x159c10a803d0a0f 0x84770403d9efa 0x1e9c41e87ae842b) (w 0x75c6f088a9050e 0x35c5178b331316 0xb642e4859114a2 0x2cc32d879d0d56))) (q (q (w 0x87c51680a70172 0x1eac6d38265051a 0x29b2305cf7d0eb2 0x8cc11f81af104e) (w 0xab422c881e904f 0x209c6f08ea51c1a 0x1e9c13287af092e 0x1a123d3cf7d0eb2)) (q (w 0x14c45548e11058e 0x1e846f08bcb0f62 0x158c13e85390512 0xa3400580050f4e) (w 0x1d643d58da704ca 0x62c02f818502e2 0x3df4283860b0322 0x188c7064539807a)))) (q (q (q (w 0x182c0c885390f4f 0xf601e8da70a0e 0x188c5c48e6d1b6d 0xf410f8e0d0f62) (w 0x1ec2283c03d1446 0x117c29cc7a90a7e 0x24cc29c460b94da 0x6ee58981bb03c2)) (q (w 0x87c47d86e51ca5 0x24ca372c03d0daa 0x1b940de8e1103c2 0x182c11f8d8f0376) (w 0xf412a81a30a0e 0x75c69341bb8f4a 0x3d4c35545079b6a 0xaac36a80d701ee))) (q (q (w 0x3df43ac821f1b6a 0x21ac02f460b810a 0x182c0d78a450d57 0x3df43ac803d055a) (w 0x87c0dd825d02e2 0x245469386d48dcb 0x6ec12e86e50f53 0x23820ddc03d043e)) (q (w 0x2c4282879d07ce 0x1d643d286d50e0a 0x87c3d482ad1efa 0x265c02f46e58f5e) (w 0xa1c32d86e51226 0x6bc0eb8de1050a 0x1ea4156823b0c16 0x6ec5168b1504ca)))))) (q (q (q (q (q (w 0xf410f8f7d0eb2 0x182e6c4890e8377 0x87c51781d71f1a 0x152372c23b0346) (w 0x47c68c479d91f6 0x1dba3d4c5c90b22 0xb5468a481f8a82 0x3f407987a98f52)) (q (w 0x99415686e501ae 0x98c12e888d02aa 0x1e741ba4827843e 0x376444b8ce50912) (w 0x1c1411f8d89104e 0x68c446846f02aa 0x383410f826304ba 0x294a0d1c21f04ba))) (q (q (w 0x1e760a8815505f2 0x2c52413cda31a4e 0x20f65298e0d13ca 0x29140e584bf178d) (w 0x5542838db5015a 0x20fe44681a3107a 0xbec0e5845f0e0d 0x1c1c0e187ce8e0f)) (q (w 0x18c428b865d060e 0x141c121883f0a5a 0x2d2c0aa87051b6a 0x68c413883d08de) (w 0x3df401e81bb111a 0x98c3728b32807b 0x371a0d1c21f04ba 0x3fc2f841bb853e)))) (q (q (q (w 0x306416c452d81fa 0x1c1e1f1844c8dcb 0x4ba257c4af04b5 0x2cc097483d809e) (w 0x12ba41fc0fb009a 0x2562420c185050e 0x8344b848778132 0x291412e488d82f2)) (q (w 0x2cc53886b6912f 0x33cc47d80631c12 0x1c143118155070a 0x20243348a6d1c1e) (w 0x225c13e827b047e 0x2c4c6d186d301ae 0x5a43f58e351666 0x17c2db8a2e8da7))) (q (q (w 0xe740aa818d01fe 0x29b47078da70c46 0x8ec5fa87670f9e 0x1b4c15682bf0486) (w 0x43c53746d39c6a 0xb341cb80bd1a7a 0xf12382ce350f9e 0x1d9a454c7bd1c12)) (q (w 0x3df414f805f1cae 0x292c6d58766921f 0x5c35b8da704ca 0xab407f80fd01f6) (w 0x38d44878a2f01ae 0x3fc3e7490f8f9e 0x9746da80171227 0x245614f8e351b4e))))) (q (q (q (q (w 0x3cc3118a931b9d 0x38d407e892101d2 0x7c40ed8dd692c3 0x5c10a818b1932) (w 0xa7c48a891312c2 0x7c648786d31c6a 0x23c470783851151 0xb5447085c90a0a)) (q (w 0xd7c3b388091c12 0x3e3413f8287050a 0x7045228dd704ca 0x68c5178085036a) (w 0x38d4156890f03e2 0x7c6369878b0fd6 0x1adc10a85451ac1 0x382c41387bd1c12))) (q (q (w 0x28b41af88090cd2 0x375c0bf8287050a 0x1e2c3f581b5112e 0x35c6d18b130da6) (w 0x151671a81f11666 0x17240788a5b0d25 0x29442c8880b0f9e 0x19a413280d70ece)) (q (w 0x2e405387bd1efa 0x1e2c70588270d6e 0x38d46d18b131666 0x6bc716811e8da7) (w 0x28b40b88b3301ae 0x151402f8da30da6 0x1f3a2a2ce3503e2 0x2ccc2a286b701f6)))) (q (q (q (w 0x9722a2ce3503e2 0x2c4c2a28da7104e 0x209a0f8ce3503e2 0x141c0e545459626) (w 0x188c0aa818d1b6a 0x141e71a89e514a6 0x8243f38ecf151d 0x1f1471786bf0146)) (q (w 0x5c43e78dd30836 0x151414f81af010a 0x17c02080391c6a 0x7c429f85070382) (w 0x38d46d3825d162a 0x1b4c4898a2e8da7 0x369c58a825d0a0e 0xb443ae45079c6a))) (q (q (w 0x3fc46946d38d5e 0x36ac3b747bd8f9e 0x29442c885c905aa 0x38d475487c50ce2) (w 0x141c13281f10a7e 0x2e405380b3055a 0x28bc6da80d70f7a 0x7c429f8e351b46)) (q (w 0xa0c1328f0a8f7b 0x19c452885910b92 0x7c429f8ea90f8a 0x2cc05380b90a0e) (w 0x182c555428381ae 0xb2a413c1f7034e 0x75c41342cb88e6 0xa0c599898b0dc6))))))) (q (q (q (q (q (q (w 0x95471a8005042a 0x376a12ac7bd0a0e 0x35f42e442838c16 0x10438283568c17) (w 0x75c0568e0b0072 0x1c163e78e350a8a 0x1dbc3828f591d51 0xa1c142827f1c02)) (q (w 0xab411d81d70506 0x2143de82550a8a 0x9940f8853f1c6a 0x6443d342558a0e) (w 0x1f3c07f80fd029e 0x141c0f8853f0f36 0x38d412a81a3145a 0x15343b341f19792))) (q (q (w 0x235c02f42558e6e 0xa0e49a805e84ff 0x375a283cb2d0899 0x78c48181ff0a7e) (w 0x1e9e0068c368e0b 0x2b0a3dec1bd18a9 0x1c5f24827800e 0x240e0088b8c912f)) (q (w 0x337a487ce891795 0x252452b49139292 0x245e0028916922b 0x3d42451c3051145) (w 0x5bc6ad4949860e 0xec615083b082df 0x22f24b0c0051285 0x3dc73448bd8022)))) (q (q (q (w 0x77e00681de92db 0x7d24c7cc3314b9 0x14640644a0f8386 0x228e18488a28193) (w 0x22f24a4c3031291 0x2c437048bd801a 0x25b6023896c8dc3 0x366a511c1c31e45)) (q (w 0xca43114a2587ee 0x2141cb8beb07b6 0x38d453e811d00c6 0x29461fe8d9a9497) (w 0x292a52bc05118c9 0x1a4c39682bd105a 0x35c0f887671016 0x3fc07e8d3101e2))) (q (q (w 0x39d2416c7cf1792 0x1f9a25bccc1096e 0x1946268e670ac6 0xd740be824f0296) (w 0x158424f8cc1096e 0xa3c71a84ed08ee 0x3f4698801901ae 0x23ac2be879901fe)) (q (w 0x15ec04c85190b26 0x186c2d3859d0b72 0xb5c15c82b50af2 0x1f3c5e480f10d36) (w 0xb6413486f10fee 0x14fc3b785910b92 0x295c6f8805e8297 0x105420883c91a7e))))) (q (q (q (q (w 0x188c4018503070a 0x292c2c988eb1c6a 0x2f2407f80fd1a62 0x1cd404c87cf01ae) (w 0x2944031814b03e2 0x20b429f87351496 0x3fc07e8d3103e2 0x38d43e780d71792)) (q (w 0x52c2c786708297 0x292c2c885c90ede 0x7c4416853f0e6a 0x2f2407f80fd1a62) (w 0x172473287cf01ae 0x1dbc39a8a4b0b22 0x35c0f8882d0a7e 0x2f2407f80fd1a62))) (q (q (w 0x15ac75f414b8f9e 0xc5a0bec817077e 0x93c23c849d06fa 0x17bc2d0821100ca) (w 0x176417e89050c3a 0x196226842f0752 0x19418bc56b0fcd 0x14142908525033e)) (q (w 0xf1447783850a02 0x38d4276881702fa 0x20ec0a58019080e 0x35ec2c885ff0afa) (w 0x34c4525859311d6 0x26406b80ff01fa 0x2f24078869b077e 0x52c2b287f70f9e)))) (q (q (q (w 0x1961c08e7a8033 0x1f7a0bec5650295 0x20241f1835d8ad6 0xd7657d835c8753) (w 0x14fc349817d0752 0x292c2c885ff0032 0x3f469880f101ae 0x2f240a587cf01fe)) (q (w 0x5f6564872c8033 0xea615286310831 0x1f3c5e48e350a02 0x12761368958885f) (w 0x3afc2b580990ede 0xe1472883bf189a 0x5f400c8817085e 0x29243b7442f83e2))) (q (q (w 0x64152842f0aca 0x10be5e481f102fa 0x287a24fc31b1c39 0x7844c344b7835e) (w 0x6452482a48af3 0x1d9c5e481f102fa 0x3cb22cec42f0a7e 0x14471345a7862a)) (q (w 0xf8c2b288088b73 0x17fc2b587df15f6 0xfb434981210b22 0x264217853f0b3a) (w 0x7c40be8bc90032 0x341c38981f68033 0x34c40c78acb1b36 0x15941d480ff01fa)))))) (q (q (q (q (q (w 0x188c1cb85010ad2 0x2f2471a87cf17d6 0xaac02086e28753 0x2f243e78e3513de) (w 0x17fc1ae43a98752 0x366c52583dd0b22 0x3c407e86931a62 0x2f241d480d701fe)) (q (w 0x6403187cf02fa 0xd764058e3503e2 0x20244f18c890fbd 0xf7442283ef1412) (w 0x106420f83bb181a 0x5f41ae814b149e 0x2fac31182fb1222 0x1f3c1cb85010a0a))) (q (q (w 0x38d40f8801900c6 0x278c64487e686bb 0x21141f78a09102e 0x107c1dd8c0d07ba) (w 0x5f40a58a4f0832 0x2fac31182fb1222 0x1f3c1cb85010a0a 0x38d40f8801900c6)) (q (w 0x205a0a5c35d0a7e 0x20ec33889af0aca 0xf741ed85930152 0x34c46cd83291496) (w 0xea406b80ff01fa 0x14141ae853f0296 0xe5c5f585010c46 0x2f2471a801900c6)))) (q (q (q (w 0x660f8817d0f9e 0x38d464f8dd30dc5 0x6475480fb0556 0xb520a5cbc90f9e) (w 0x2343b7826b0c16 0x284656435d8ce2 0x3ec0e08d310753 0x10a217cbc90f9e)) (q (w 0xc1419585610452 0x4e4098898f1342 0x28d400280410256 0x75c0a5842f0dc6) (w 0x3aa407d82ab14ba 0x10e5e487cf0032 0x2dcc3718a4f06a5 0x10c006839d0136))) (q (q (w 0x3aa43e780fb1c6a 0x376a021cbc90032 0xeec3118311093e 0x14045278b35199a) (w 0x24444ec89ad0a06 0x10c78481c11c6a 0x52c52e81d703e2 0x6475480fb0556)) (q (w 0xd7204dcbc90f9e 0x9ac55443539d9e 0x19a43b386930502 0xb146fd83530a7e) (w 0x38742b285630012 0x9c0eb82ad0c46 0x2f2407d804d025e 0x8a2140cea90f9e))))) (q (q (q (q (w 0x13409780270ac2 0x3aa43e78bc901f6 0x26fc6fd43539bf6 0xe741a98d30893f) (w 0x3c2404d81c11c6a 0x29740eb81f10086 0x3aa407d814b0556 0xd4e5e487cf0032)) (q (w 0xd4c09d8ba11c55 0x13409582811766 0x26c1c2839d1a62 0x24440218f090382) (w 0x29740eb817d1c6a 0x6475480fb0556 0x52c0318bc90f9e 0xf9c40b404383e2))) (q (q (w 0x22a204dc67106ba 0x202404682d50b2e 0x26c29f86690ece 0x2724698409b93c6) (w 0x4ec4ed8053003e 0x2f243e780fb1c52 0x26b431885008503 0x3aa45e48a5d1c6a)) (q (w 0xd4e02187cf0032 0x1b8c140842f0135 0xab407d82ab02fa 0x2f2400c8ea914ba) (w 0x10c0f8814b00c6 0x38d41a9839d070a 0x4e409542818f9e 0xa040e080391e12)))) (q (q (q (w 0xaac52e81d703e2 0x1f3c00c8ea901f6 0x205a140c14b1792 0x2a3a1aec8090a7e) (w 0x28d4020812f010a 0xaac52e81d70dc6 0x1f3c00c8ea901f6 0x10c1ae83e31792)) (q (w 0xa046fd814b00c6 0xafc3828f408503 0x10bc698809b009a 0xe141ce82810382) (w 0x52c031804306a6 0x297415582ad03ae 0x5f400c8ea901f6 0x7c471a8bc90f9e))) (q (q (w 0x10e77787668033 0x5a04dc37f1ca5 0x5e07989230a96 0x387a0a5c1ab0921) (w 0x153439c428181ce 0x3222217c78906a7 0x152c3c5459787c6 0x3fc5e7459d8ef6)) (q (w 0x17be19389748bb3 0x1a82305cdf312bd 0x2334383461b9386 0x1a9435882d50e0b) (w 0x1dee04c88e88e5b 0x1abe35b854b0d5d 0x322235bca3d05b1 0x307c49e478b84de)))))))) (q (q (q (q (q (q (q (w 0x87c4524809981e 0xccc24341f183e2 0x2eac4dd8ee88667 0x202e26f8400890f) (w 0x1c8a416cdb903e9 0x1d42452c65f0112 0x2eda454c65304ee 0x47a466cb9f0352)) (q (w 0x23da449c1e91126 0x37f40e448e98372 0xe6c111850291df 0x25d60d08a8c9247) (w 0x261e003800d00ad 0x1c5a4c7c61b0d79 0x9b44074805900a 0x196a4e1c72f0ed2))) (q (q (w 0x2c524edc71f1072 0x24960bf8925034e 0xa8a51ec08901a9 0x1ec24d2c5c9134a) (w 0xaf43a94a49884a 0x25fa4a8c9510cfa 0x25fe7598179158e 0x2a02524ca490f3d)) (q (w 0x88c3064a4b8402 0x295e18a83c28c1b 0x1072538cda503f1 0x131a1d0c41b0742) (w 0x1d7a165c4c10596 0x3d43664a819c9a 0x355c4f54a8581f2 0x7324f5c05306e6)))) (q (q (q (w 0x3dbc07d80531332 0x62546c0531a6a 0x1b3449789df00da 0x1b32542ca8d150a) (w 0x2a140298c2713d6 0xa469449eb9d8e 0x1eaa542c88501e6 0x26435a4a8d9d76)) (q (w 0x15243c94a938e56 0x15243b54aab8e76 0x2e4c39a4abd8e6e 0x2b262a1876e9587) (w 0xf14395808d0ccd 0x150c3294b0d94ae 0x3ac46204b138ce2 0x1fdc2a18744966b))) (q (q (w 0x117c23d85d69697 0x2b9a23dcbc908b2 0x23fc1e14ae7869e 0x1e6c2a1873a971b) (w 0x2f1e1c08cd69727 0x158c6e48561065d 0x1d1e0b587469797 0x37225e7c16d02ce)) (q (w 0x5542814be598e2 0xf5c20c8bdb00d6 0x26141cb8aaf069e 0x19f42a1869a981f) (w 0x31346738a929833 0xf0c53983c50786 0x10ae215844c9527 0x2dc32482770d79))))) (q (q (q (q (w 0x30ce132825d1aea 0x21d618c88751395 0xf741f18d9b00c5 0xe6c560888a986f) (w 0x834368488b8442 0x30ee10680189583 0x2c5261ec28d0655 0x3d0a0a5c1870296)) (q (w 0x319635c86bd14e6 0x21c41ba803b1a09 0x3df433f4c95968e 0x326613782770cf6) (w 0x332264fc9ef0089 0x32643234cad800e 0x38d410c80189933 0x88403588fa9983))) (q (q (w 0x337e22f89209993 0xf5a55acab51a89 0x37da673c38d07e2 0xe3418186ef075e) (w 0x7e44cc8b9699e7 0x32fc1884d0580a6 0x14f43b74b439686 0xe7407a89de997f)) (q (w 0x34a65098759123e 0x247a564cac90e6d 0x290a48fc0071426 0x3214509cd150046) (w 0x166410a8d4a990b 0xdac2a185eb0e6e 0x1d6c20e83390ede 0x28b45644d4b90ae)))) (q (q (q (w 0x34926adcf2d0e32 0x1c6420b8a2d086e 0x35c3858a7f0672 0x7c6ad83851a96) (w 0x215c3ad86a50042 0x167c7ba4a7f8ebe 0x285c19b8905092a 0x184419c841706b2)) (q (w 0x48406b85930e16 0xe141e083a71a96 0x1d5c3b184b509da 0x1d6c35287550ec2) (w 0x29fc1ee875f0eca 0x1d6442b8b39190a 0x324c48f8d151426 0x2ce46ad80210046))) (q (q (w 0x247c352801f1426 0x324c68a88570eb6 0x1b3219bc0210046 0x2e221d3c03701d6) (w 0x16c74983c1915a 0x1d6419b875706d2 0xec20bc76f13be 0xcdc1d38d29083a)) (q (w 0x39345418bca8ec3 0xcdc59c8f2d0e32 0x1d7c23b83bf0d4a 0xf45e58e4c923f) (w 0x290c1898f2d0e32 0x10dc3af891f06d2 0xe141ce86cd1a02 0x1a9419b83a70ec2)))))) (q (q (q (q (q (w 0x2b221d3c4771a52 0xc4c7968719007a 0x34a435283691486 0x1d8601d841d070a) (w 0x36c38583590675 0x24404b845d0bc6 0x1b2c3aa80db0e82 0x178e33f86a5080e)) (q (w 0x1cdc5178f2d0e31 0x1d843ac8b390bc6 0xe401d841d070a 0x34a435284b5005a) (w 0xe9e1d38477077e 0xe9c366839d082d 0x2b221d3cd29066e 0x105e01b86cd01fa))) (q (q (w 0x2b221d3c337074e 0x1b341ce85030446 0xe9c3b2845f1376 0xcdc20b43a7866e) (w 0x16c1e08ac8882f 0x105c4f789df0076 0x34a41d3875b072e 0xa9a1d3c3370eae)) (q (w 0xd9426f84bb12d6 0xafc73f4417952e 0x178e15f8ba68977 0x1b2e24585350df9) (w 0x1d065c78d110621 0x1d861b4803d1a5d 0x247e1b4803d1c69 0x247a509c3690079)))) (q (q (q (w 0x14dc257491f9ad2 0x1d8648f876094ff 0x262248fc3e30785 0x7c46974989803e) (w 0x98c0d58d8a83e3 0x1c3a5c7c47104c2 0xc940834ba7867e 0x32162b18d3a820f)) (q (w 0x5243a28739005d 0x160c51b81e7052a 0x11343038599023e 0x1d4470286bc9a23) (w 0x79c2d988cb0e0e 0x1d4414c86bc9a53 0x344414986a29a77 0x34a469d83e3146e))) (q (q (w 0x38d401e8bc88527 0xf446846a386d2 0x1a8c1b48d691a5e 0x6410f8bc89a23) (w 0x2e45054d299c6a 0x1cc03781a29a77 0x294e10f8a530f76 0x352e32f85410ce1)) (q (w 0xd5a1d6c4f90759 0x13e61a48c2d10de 0x21be2638db502a9 0x276420e806f02a1) (w 0x344427c886f053e 0x284c71a8d2f0692 0x259e4b3815089f3 0xd24688836910de))))) (q (q (q (q (w 0x349c5098e351a5e 0x38d427c85bb09f2 0x118a27cca131a5e 0xd246168ddf10e2) (w 0x55407e8ef88b77 0x3e54231486f898e 0x10dc0648466985b 0x2c3c1668ed3150e)) (q (w 0x4c76e8c2d1616 0x5441cc80751a82 0x276420e841b1de2 0x21bc0de8f1d1efa) (w 0x34bc1a484f90b76 0x119e5098e351a22 0x21bc23380fd12cd 0x38d469783490b76))) (q (q (w 0x119e68883691426 0x2cf412e44f99d5e 0x16ee5e5839d0a02 0x13e4110801908ce) (w 0x542437c46711a2 0x344427c886f1c02 0x304a437c4671796 0x3bd40aa86c90a9a)) (q (w 0x8842dd80189427 0x3444233886f1426 0x21be23388d08b77 0x3abc23385bb11a1) (w 0x146c2af45bb88ce 0x207431f83c308f6 0x1d4c2e485cb11e2 0x254415782d70ea2)))) (q (q (q (w 0x290c21b83131832 0x13241d982931b92 0x37d4262838500c6 0xe41d3805f083a) (w 0x2f2c024804b006e 0x34d45a8841f0696 0x119c7be887f0d46 0x3a5a149c4f90b76)) (q (w 0x59c0b584730982 0xd2c149816d08de 0x119c46885bb08ce 0xabe1a68aec8527) (w 0x11ee037806b13bd 0x3444364854311a5 0xa4c437847b08ce 0x52414c819c89f3))) (q (q (w 0x1241d383b3143e 0x12d47558b6b00be 0x119c7be8b4b005a 0x13e44378293010a) (w 0x2d5443e83a08293 0x13e45a8814908c6 0x21bc149834908f6 0x12c78b41498d46)) (q (w 0xd94275419d800a 0x6d40fe81f28527 0xe0c34542998316 0x119e2b086950ac6) (w 0x2e0a27cccb10d15 0x2c1228dcb8917a6 0x1a5c34481c71716 0x1a6c29e85411832))))))) (q (q (q (w 0x157e34d853f0d26 0x32c22ddc0ab17e5 0x15ac27c45cb89c2 0x1a8e29f86928c7f) (w 0x15042af8689069e 0x2abc031455f8d36 0x284e1898f2c90df 0x7dc576c4e90919)) (q (w 0x2afa585c18f183e 0x2c3e490839d147e 0x2cf634485410d35 0x21925a5c467161e) (w 0x181433f8a991a46 0xf8c2b4855f1696 0x119c34c85670d16 0x38e2609c69b1daa))) (q (q (w 0x39f40b884790626 0x23c441d88b10786 0x19fc2e485cd11be 0x159c34583e30ad2) (w 0x348c16c84670d32 0xe1460c8a990cf6 0x141427f84fd041a 0x181433f84671826)) (w 0x11e62b4855f1696 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,8633918487047965851782),(12,1917106),(14,103375185313602399407587406),(23,130869909619371662761017375),(30,133603213631566),(33,128657491755072),(34,1094496220117393614),(47,1425454),(49,1753174),(50,16108044367),(51,116560246309013),(63,7969952807728763314326),(77,128657491869793),(100,1035928528602734689),(103,65289816399338940839149714),(106,252231818252902422),(113,824246703410618515),(131,118211392823431),(136,35737819144217),(140,2066283061724846440470),(145,463906499505610799),(147,85222285762590),(153,873804443132616861),(160,544992184123187247),(164,1695927),(165,8966158060200966676649),(166,194621209395299),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(172,932341891634380939),(173,14905419600110310195234),(174,873791246241448070),(175,873793445264703622),(176,873797843311214726),(183,8412526041763293757582),(186,1040455772629491847),(190,15704965174),(201,819750800968704134),(202,128657894621280),(203,1035927981128999046),(204,1035927981531652230),(206,8486434621845811880075),(209,1094477526070411414),(217,10994736881380184383498),(219,4929100957977402469016370397888576),(221,66195846811884692344004763),(223,127004197232670),(228,837765199746654346),(229,1053937981860438154),(230,8633913992245169733770),(231,1053944579064422538),(239,73148682898672905106964619),(248,15705260215),(258,8855446079355061403737),(259,1121499123834839191),(260,1013431422864801934),(264,12470512453668838203410),(266,1094477526070321287),(274,837769598330101906),(275,1089971177462849682),(276,131954684051553),(277,123617277192009961460531234),(278,2312442301262406305528384630046738),(281,102816753819818),(283,133056142303399),(284,1103507265045233832),(286,1116998272919207993),(296,1080966727188471920),(297,1062978719843836079),(298,128655746875456),(303,194071923007543),(313,1085494518957334697),(316,698093680397115414),(319,95661874151462),(320,986376289995956359),(321,95661874184230),(326,1094484123408851079),(329,1085495068377850032),(332,8892172917275381571719),(343,1062978718568669323),(345,7084252354570109820987),(357,1058470170803470504),(360,2398346976348290105366),(369,8855495607955443761286),(370,131955220676705),(371,1085468127255666827),(382,1805998431794724930),(395,12953026656),(405,963883583378350214),(406,1035941177416278150),(407,16107651169),(409,131957033328807),(410,1094502817254269082),(411,8966176071297988091968),(413,12175328519691929477130),(416,68916594069877852527411339),(424,981897982156300426),(425,12483125315),(426,4746653365566915461945481910894726),(427,986403780672577675),(430,16644915320),(431,532372856547274895651708911754),(432,129207784546474),(433,66498484158208914712928410),(440,968389382498762887),(451,846824134927031085112714854422),(452,8670811985642087702675),(455,995413729444282515),(463,981902380739747986),(464,8929210537655118545042),(465,1089990971155439762),(466,1089990970954113170),(467,8966176086144683466816),(468,788217356300263559),(470,554661820739554943554306932761),(471,133605831155925),(472,58639802157850232190361751),(473,12483543070),(480,601709890642776143012215996550),(496,122408203798455938494070850),(502,869297544366366874),(503,9187505488733838868674),(505,68917073748282960992985282),(511,616567287988934789903635005634),(512,8707921672962785788108),(513,1040450275608486035),(514,824254950485975175),(516,16644784248),(517,4612231005115496538168),(518,981871590655615111),(523,72544293992036110834294938),(531,3579078226246335963158),(532,123159933321309),(533,123323420671525002857349186),(534,14942425704640249831490),(535,15704997955),(536,129206509101195),(540,8412710713539151020189),(542,136905438937184),(543,292764214899236889),(544,16376553667),(545,73450656103665879947215002),(546,1094495120471548054),(547,8855256894083166642233),(552,68010157995616555272192150),(557,100616656593031),(558,15089733908562725388294),(560,68613440138143526198296711),(561,16242229475),(562,16242262243),(563,16711385116),(565,309521584144435491191057088546),(566,16643981371),(572,8966203111588322009116),(573,1058466322848080019),(575,108202698242195238399959087),(576,463924642386927654),(579,71032730812578761746538665),(588,1040432681274515591),(589,74962330121229603585056975),(590,544971292730974230),(591,131957100642510),(592,297139463225707137219013656616),(593,1121528813870399654),(598,1117024664621465800),(599,1121499123901980838),(600,1117020816129196200),(601,1117024664621220008),(603,94011398545430),(605,1094480824873951386),(613,13577884630814263410718),(614,74962256293718159898493070),(615,1026919683100868776),(616,1639378441399517228),(619,1058458625931436205),(620,1085495067303870637),(621,131957302050988),(622,130307833176253),(623,131957301805228),(626,120410416210059),(636,131956428996636),(643,436899747295928376),(645,91282754876530051863863343),(646,14757953769650516557876),(647,1117015867252736089),(648,5050921699085469258634026959601832),(650,134706416484532),(651,136355885252788),(653,71031476294353117611524250),(654,963870386419859479),(662,8929210522808557289586),(663,1026942225639629000),(664,7896134288640320413774),(668,15705161806),(674,8965964399369407094918),(685,108505704541429080116437048),(686,1020159311048953521966351392824),(687,10470121500),(695,117570471175457090184601610),(696,120410415939723),(697,14499438098204019736582),(698,14315123789751604543522),(699,2312442300355490579888528234397714),(700,130307833036989),(701,15089887040847405711394),(702,3449143),(703,3481969),(704,3514655),(705,3547439),(706,170978420686904),(708,3318025),(709,3449113),(710,3514649),(711,175926222970905),(712,3383583),(715,4464634536726975143992),(716,3547423),(717,14647165183078376472610),(718,15705260227),(719,3187043),(720,3187015),(721,2150183023526277184971203076702218),(722,990912328437547147),(723,3800421137437027655711),(724,2908499),(726,109413756493959),(728,3481903),(730,463924642386993199),(731,94012606742575),(732,932341891634372743),(733,8523364137141049614489),(734,2892087),(735,36572404367797585227104294),(738,3547447),(739,80273610948675),(741,85769491062812),(745,3547457),(746,136355885252793),(747,15436562534),(748,986391134678147211),(749,711649014735487006),(750,1837523629186318402),(751,1035908187906162790),(753,1094480824873951402),(754,3383631),(755,3481935),(756,3514703),(758,73450656243292862095245459),(759,127007485976711),(760,1089951383434608754),(761,11437373169657520209951),(762,534846318737317434148089176210),(764,3514711),(766,1080944184179867760),(769,1040450275608510671),(770,702641815480746012),(772,1116972981198831736),(773,74961887138102021258993686),(774,1099011914439549075),(775,74962256293718161173700783),(776,3449191),(777,1094495670428213395),(780,1121523315976298665),(781,7084369466306188484638),(783,7464223873909382567510261274869794),(785,15705358563),(788,1044962121035858055),(789,977398780709625990),(790,3800277004654618165270),(791,307044495029306091031446962228),(792,136355885326525),(794,6752183951195412414550),(795,1094493471136489619),(797,222109000089699),(798,69823509818040105039192202),(799,131954348621852),(800,9150593972441799458873),(801,102266997989527),(802,175930249584669),(806,684627416971264024),(814,1094495670428459155),(827,133605831188693),(846,8929066404873044705419),(847,972895727415115923),(849,128653330456604),(853,783662073317244966),(855,128657491476510),(857,11437373169657520111647),(859,35737886253082),(864,1441187618846343197),(866,819735405792378934),(868,837749804301860922),(869,1080990919330308294),(870,864771402066083904),(872,252231819058208793),(873,539799891397343786304192856086),(874,927821796849270862),(875,1085496716705767594),(876,963869287847886934),(878,981864992377716826),(879,1008886590141939808),(880,8486470661088258408595),(881,8633918497494601515146),(882,292764765796057126),(883,157236001497113),(885,1035948325181448397),(887,133605831123122),(889,98967590600828),(890,391843957598208031),(891,1040449725315375251),(894,9150666051479267909830),(895,972895731106570441),(896,1085496717511073962),(897,29058392086),(898,1445722007349723223),(899,1585333595798208599),(900,113812943519879),(901,355825057190371354),(902,824246703410585742),(903,8670987639222433071242),(905,1117024664621359281),(906,614091710584585833374241325254),(912,1058466322848276639),(918,4543735167950094162212434165039134),(927,8265105217604838694970),(928,73450914551760238665105602),(931,125906565103784),(933,15704998013),(944,113812004331655),(955,569514986697843049748151656590),(957,103366957998188231465033759),(963,1053962174002225353),(965,36574286124867380446683161),(974,73449143448125039587704966),(979,134156727279763),(980,8043645194131265224730),(986,1058466873409659027),(987,581900130890490747562029564038),(988,8523413693231168536719),(989,8966135553199758000274),(990,1085496717980688557),(999,1917146),(1004,1441187618913443865),(1022,8855473083357954695207),(1026,9150449853955188408377),(1028,8523413693780991590574),(1029,72544220164525770350887084),(1036,1094495120471548102),(1037,1117024664017289336),(1038,3383655),(1039,12885647424),(1040,2629919),(1041,708174850121096000172169510999),(1042,121508719665298),(1043,8486470650642897944723),(1044,13892935819),(1045,932333094467485835),(1046,8855495625549576224910),(1047,9150666047626010296409),(1048,783720354011013254),(1049,29058670648),(1050,24092614712),(1051,19260776504),(1052,157233854013465),(1053,3449209),(1054,932332544376094855),(1055,8080516178032161185927),(1056,1121499123834757255),(1057,1094503917638443206),(1058,8412692696941886718105),(1059,3383599),(1060,25300426794),(1061,25300295702),(1062,8080642278820653785222),(1063,207264452149336),(1064,36574286196931022469922886),(1065,2892063),(1066,995348849868660758),(1067,1094495120403849351),(1068,4464580488031405129753),(1069,1896081971361808440),(1070,123623216985055448724135946),(1071,9150427321111833264248),(1072,28186255416),(1073,25300574264),(1074,544999332492353592),(1075,3481959),(1076,1022419930287661190),(1077,292766964282376230),(1078,1058466873409683663),(1079,118761349767254),(1080,127008023109834),(1081,74962256293719262832951494),(1082,118211393167499),(1083,391848905467682847),(1084,131957099675745),(1085,73450766883216111613165715),(1086,13892804747),(1087,120960977592459),(1088,132504977145920),(1089,129758144356491),(1090,1058448728514674830),(1091,1360143716006092842),(1092,1094477526137757846),(1093,8966171580347039801491),(1094,6604479370572142665775),(1095,1085494515534741673),(1096,8855419025868775497821),(1097,25841073643546),(1098,12618505269611430862870),(1099,8486488680436113793171),(1100,96768768655499),(1101,80273610948723),(1102,11437787561850562945079),(1103,9150621008333282263137),(1104,108205613165563492789141574),(1105,118210990121095),(1106,8043600154838469697559),(1107,990912328638914707),(1108,9150422813657874776121),(1109,1044962120431952007),(1110,8965991420966902775942),(1111,7932924206644854997131),(1112,11437526296992653131814),(1113,12987624840459705319521),(1114,1441220604597854264),(1115,9150688574425945243852),(1116,1062978716488294539),(1117,73449401725068867697614982),(1118,8966104026350548803723),(1119,1013416029701980302),(1120,1044962122311065775),(1121,21542199318),(1122,35738154688534),(1123,963850593868234838),(1124,12215115830),(1125,3514721),(1126,1040455770481967273),(1127,707150362641645626),(1128,1786042),(1129,80273610948732),(1130,8855495625552529318092),(1131,35737886384166),(1132,878304192523108507),(1133,64080595611984007657504902),(1134,14765744323),(1135,3383607),(1136,4464634531777360658488),(1137,2629943),(1138,292764214899187734),(1139,2810167),(1140,71032878224385271357874344),(1141,3449175),(1142,2810143),(1143,56221766037669437796352171),(1144,3383639),(1145,3209985700644520189978),(1146,1292563332980850710),(1147,8486322025807343861928),(1148,8597218666330316988586),(1149,1040432131183337622),(1150,9150593984536427307062),(1151,2892119),(1152,932347937941610635),(1153,96768768565387),(1154,1747451636638908482),(1155,788217906391629963),(1156,986376289995923603),(1157,842261101920067731),(1158,932353986396545191),(1159,972895730300936330),(1160,16309330098),(1161,1053963273782313099),(1162,990912328639283339),(1163,8966085996559346163851),(1164,23689961532),(1165,986391133402873998),(1166,986407080079843475),(1167,12618117935304398225478),(1168,133605830647955),(1169,1094498968694907027),(1170,8966176068551893704873),(1171,564566551271195428713596698780),(1172,842269348257251467),(1173,14430003350),(1174,1062978718233223343),(1175,932341340804694166),(1176,194067493543961),(1177,1094504467595583658),(1178,35738154819622),(1179,986406526632845459),(1180,1094503917571162290),(1181,1121524408642306150),(1182,127008023109774),(1183,355825057190371350),(1184,1085494517078286505),(1185,932353986195079302),(1186,113810930253963),(1187,396364600662286358),(1188,1035949424760234190),(1189,1044962120432017583),(1190,1040432130981970062),(1191,100617327722526),(1192,102265050898493),(1193,7637794315864481456267),(1194,15436873824),(1195,15503745190),(1196,35737886253078),(1197,1094477525197996179),(1198,120410079993939),(1199,25841073643542),(1200,932353986195079307),(1201,16242098315),(1202,842274297670262931),(1203,770195809891303502),(1204,1085494518286459078),(1205,129206173802669),(1206,8412557569709665673355),(1207,120406858686539),(1208,544971292731129894),(1209,118211392684167),(1210,100617193595030),(1211,118211392954503),(1212,562985689629827094),(1213,1116998273120780461),(1214,896259761522335770),(1215,1035947773276839975),(1216,968387732895285383),(1217,1544801199621603384),(1218,1094495670428688586),(1219,113260302065807),(1220,13892771975),(1221,102816753819802),(1222,8670987648569691291822),(1223,9150449851754554531870),(1224,13872496542762679066649),(1225,1400686012351053880),(1226,9150639008432972570679),(1227,35738154819626),(1228,113810661818503),(1229,113810125045895),(1230,1292589721595535402),(1231,932341341542793351),(1232,8265127745504016564378),(1233,292764765796057110),(1234,15200959387734932725816),(1235,8265136746105329164440),(1236,1116976274834137143),(1237,8966104026902922125513),(1238,990912328639144095),(1239,13872496542762075086873),(1240,13208332681418425950255),(1241,932333094467477639),(1242,129207784136843),(1243,1441283835040071792),(1244,16107962574),(1245,129207784038539),(1246,175929981149239),(1247,16107815009),(1248,932341339932188702),(1249,9150666030035837517881),(1250,131956429406286),(1251,986406529451647123),(1252,8634062628074900676755),(1253,118211393175753),(1254,2398346976349900914710),(1255,4464359791307088150553),(1256,990912328974688403),(1257,103915594293390),(1258,96218677321870),(1259,133057014022241),(1260,14698438810),(1261,10552465451750861160479),(1262,1022417731398590602),(1263,1058466323049865370),(1264,1693481561116835896),(1265,1116998270905163831),(1266,116009685147786),(1267,932336942758183047),(1268,972895730905194646),(1269,8080606254972510920768),(1270,131954280882240),(1271,1094495120404332698),(1272,6973693518111768363158),(1273,1040449725315760270),(1274,1058469622188712090),(1275,1058470171944280203),(1276,1058469622188753101),(1277,118211594215559),(1278,8412710711340798935190),(1279,113813010899103),(1280,83017490432031),(1281,118211594494102),(1282,986406526565638286),(1283,131954281717937),(1284,8412728726839155589314),(1285,968389382498336903),(1286,8080646800015419990166),(1287,1058448728581857422),(1288,968361341394993287),(1289,896264160105914399),(1290,123708884123712),(1291,8412728729038447247554),(1292,986402131606552718),(1293,1693488158186733624),(1294,9003105606939157643476),(1295,25841342078998),(1296,113812541137055),(1297,8670987630975357657242),(1298,8966131050149953347719),(1299,91819354742815),(1300,1042418959786412277015595376678),(1301,133056008142962),(1302,1094477526070509718),(1303,1094477526070542490),(1304,869297544030929050),(1305,68916852234211894783967389),(1306,1053937981860438159),(1307,436899747295928380),(1308,9150679559526484951190),(1309,968361341193633816),(1310,252231818252902425),(1311,1094498968963555482),(1312,1013412731167121555),(1313,129207314800838),(1314,73449143452635238231269527),(1315,1585320401323089945),(1316,981897974974750798),(1317,8892357563211104788655),(1318,15369650290),(1319,120410617782426),(1320,9187573043827760636039),(1321,8966135553199758074039),(1322,1094475876803010707),(1323,12618036865563303231567),(1324,252231819058208790),(1325,1441220604597829661),(1326,986391685037965471),(1327,123159128227894),(1328,8670992143371883397274),(1329,13208413754460270772294),(1330,134702725243050),(1331,1117026313419038930),(1332,1040449725517127830),(1333,1013413832088191132),(1334,1099011914909311159),(1335,986376289995956366),(1336,62569069307998211073687698),(1337,8486430102296889712670),(1338,238048629981240),(1339,102815746965565),(1340,4464548965583463874585),(1341,396364601467592726),(1342,1288077325875011610),(1343,1121524412870746278),(1344,74961887327292797154803776),(1345,8966176068551893532811),(1346,4766859013517517274544288597885006),(1347,1085494518957400233),(1348,23018872888),(1349,972895730904776839),(1350,8855473096552094556231),(1351,66196141802114400809312278),(1352,73450914556265487358607560),(1353,846820507706706249576388157522),(1354,932332544376094859),(1355,1080993118353596618),(1356,9150679559526753427591),(1357,73450914385104509913620614),(1358,8966198612941531087050),(1359,116010826260627),(1360,1288114711418036255),(1361,127008761307271),(1362,12618009843415447429145),(1363,131956429209654),(1364,4612122915974116999197),(1365,16241942714),(1366,7158129430352400441490),(1367,118761685926023),(1368,13893189767),(1369,932356735510749238),(1370,74962256293718160569720998),(1371,1121529913046130869),(1372,8560329705974331457736),(1373,8301908634863651774621),(1374,133053793386560),(1375,1117026313418997970),(1376,806175123316138009),(1377,12483739702),(1378,950326047667380249),(1379,12214558774),(1380,12886425664),(1381,118211594018951),(1382,113652309244507547402813528),(1383,981864992377716861),(1384,8966203116541158547657),(1385,1121523315976626377),(1386,74962366992199753001500882),(1387,1094504467595583690),(1388,972895730301067417),(1389,12214755382),(1390,1085496717980950733),(1391,14631223350),(1392,3579082729848245248025),(1393,21542330410),(1394,1085496714557874315),(1395,8966176086146227085451),(1396,1058466873409265803),(1397,1058466873409495179),(1398,1085494518957351078),(1399,1058470172011749515),(1400,127008761258150),(1401,157236001693727),(1402,963857191877664907),(1403,3579082729848245280797),(1404,136355885252797),(1405,1585335794821431325),(1406,1040450275608019079),(1407,37783174906860530037088278),(1408,8929066404872709161106),(1409,11437508310082001494038),(1410,1058472370967634059),(1411,113647623771502378138214455),(1412,1058449279075721355),(1413,1085494518957334663),(1414,846820506821127387566534443087),(1415,1117026313419055251),(1416,8928940288138948984946),(1417,12483493912),(1418,1094477526137757862),(1419,1040450275608092807),(1420,972895730502393991),(1421,8560329705972183711912),(1422,8929061901822569136274),(1423,1085496717980852429),(1424,1040450275608289415),(1425,15053020595190619529226),(1426,7637740263871517638790),(1427,8929070911221921120426),(1428,842273746773524627),(1429,1094498968963309715),(1430,23689961528),(1431,1288059732078313497),(1432,130306826453197),(1433,1094478076094898330),(1434,16107815098),(1435,73450729886136926427529384),(1436,8486466157489234174016),(1437,129206509478086),(1438,14631010332),(1439,1080977170065604742),(1440,123707272585270),(1441,71032804604064704868483266),(1442,1040451924875927757),(1443,118761685901447),(1444,1035941176475836487),(1445,1094498964735156252),(1446,8412701696994047139994),(1447,1062978718233125037),(1448,129207784562827),(1449,127007486197961),(1450,1058472920723677391),(1451,1058448728715944075),(1452,13825916982),(1453,13208413748962376736809),(1454,986403780672577695),(1455,65894353330339971014918343),(1456,20268277807),(1457,1013430326238896275),(1458,1013428126947156118),(1459,127006881923177),(1460,8966176086144348250251),(1461,129206508961931),(1462,1094493471136735379),(1463,1121529913046376658),(1464,1121529913046393045),(1465,1094495119531794579),(1466,851283146058317978),(1467,123157516771382),(1468,102816485294234),(1469,563003285641371677),(1470,1117015867454570701),(1471,968374537145409671),(1472,819754099772031030),(1473,1058449279075868826),(1474,1116992773347090489),(1475,1058472369826644083),(1476,1058448728716075162),(1477,1094503917571096746),(1478,1589819052812550214),(1479,8597025012095827361942),(1480,554655172828305338993608933524),(1481,1597626),(1482,1085463729074946190),(1483,8486322025257252274310),(1484,896312544523829383),(1485,120960977551507),(1486,396364600662286361),(1487,1044962122311000233),(1488,1013412731167154318),(1489,113812742463647),(1490,227054453342278),(1491,71032730763038616022532234),(1492,71032730812578762820239498),(1493,71032730812578761746538634),(1494,1094478076094660755),(1495,129206173704365),(1496,601707171482019217629267410998),(1497,1121529913046163637),(1498,601709588411321238805166506118),(1499,1040428282691272873),(1500,103366643761299),(1501,129207784317098),(1502,7637771786870221488182),(1503,157236269932573),(1504,9150512868060786516039),(1505,67707852753721205614714937),(1506,131956429013022),(1507,13825949809),(1508,1917114),(1509,2039994),(1510,571996609764109550677930729494),(1511,1876154),(1512,69823878784448976383066262),(1513,864795044317855900),(1514,864795044317896860),(1515,292764215704494102),(1516,391843407305424927),(1517,873796744135131270),(1518,8966135548799832473746),(1519,8265118731706551247004),(1520,8486470663288824971407),(1521,8486470663288824971398),(1522,15034073274),(1523,1896081971361939512),(1524,123159127662688),(1525,1094498968963571890),(1526,1094498968963571893),(1527,73450582456316567458594962),(1528,7637825839961623117958),(1529,1040432681274695830),(1530,103916131229862),(1531,7158124910807975280774),(1532,968387731083485319),(1533,16443449524),(1534,8043748777478558138458),(1535,8523413684433464967302),(1536,127007485845639),(1537,73147133372170714242826386),(1538,131957301944492),(1539,968376734960574611),(1540,7932942225441410891910),(1541,1040455773166624934),(1542,601708682971479263127449272524),(1543,73450914502215694894686402),(1544,1058470171944542378),(1546,1089984367172657249),(1547,977399330532155534),(1548,12483526684),(1549,8855495625552529277082),(1550,131957301805245),(1551,127008760782983),(1552,1040450275608436886),(1553,1080987065670254726),(1554,118210788769881),(1555,986404327542382734),(1556,72846525446946367144100034),(1557,1040455769877831815),(1559,963870386017198219),(1560,58639691477383589835980938),(1561,74961333740315296645193758),(1562,8486511180284925698087),(1563,8966103982366392066137),(1564,35737886384170),(1565,1916979),(1566,73450139675903757808787639),(1567,56524034363536096271450254),(1568,131955221282874),(1569,1008919579114479680),(1570,131956428636239),(1571,1080977173152276544),(1572,69521499588903459315114023),(1573,932341341543014539),(1574,12617969311018801094687),(1575,8265006121920630620221),(1576,125907906732129),(1577,1080987069697146934),(1578,1085496717980573866),(1579,1008919576832778270),(1580,1080987069696950302),(1581,1080987069697228864),(1582,131956429291584),(1583,8855495625550381531290),(1584,8929093430319905046642),(1585,8412584591307564245127),(1586,7261716728910819167369514036420638),(1587,1117026313418735794),(1588,986391134678106271),(1589,788217906391597191),(1590,788217906391621767),(1591,68915745429563624255717533),(1592,13825949793),(1593,1058449279075737739),(1594,7158183480145401471146),(1595,1058472916629209118),(1596,131955221053470),(1597,810742502202261534),(1598,864790096045736000),(1599,113262583488576),(1600,1117026313418776754),(1601,601696894284332867983982583872),(1602,16711680064),(1603,123159128309824),(1604,4464634536726975152184),(1605,7084391984856363483200),(1606,1116998273120755879),(1607,986399381686542483),(1608,8523413693231168536710),(1609,1094503917571063974),(1610,8523368657784718016706),(1611,1094503917638443174),(1612,702645112874147868),(1613,101716571013289),(1614,995415378779332754),(1615,8966113033551817031834),(1616,123159128260666),(1617,6862977020473640075402),(1618,16108003425),(1619,13825441889),(1620,133054732320865),(1621,136355548954703),(1622,8966153565948462940307),(1623,842269349196808334),(1625,119857237205085),(1626,10588822942266880737311),(1627,8264857502583775559738),(1628,1013397337601654926),(1629,1080944184179867727),(1630,986391685037899935),(1631,12885844032),(1632,15705006261),(1633,9150287705671201398812),(1634,9150566928848098377817),(1635,13825065019),(1636,8966158051953823932563),(1637,9150454359204419666040),(1638,8634062630277010899082),(1639,968370137823658119),(1640,15034073212),(1641,15033983055),(1642,7932924197847889428614),(1643,13825949774),(1644,6936818038314403881103),(1645,8855301933930013384768),(1646,968383331963191431),(1647,1094503917570711699),(1648,12987624833859279659095),(1649,1040455771018895529),(1650,73450729886136376067539078),(1651,1094492921246458006),(1652,995412079573213340),(1653,113259899133976),(1654,113259899002904),(1655,1058470170803527855),(1656,8670811983991209574535),(1657,8966135551550423122054),(1658,65289927304997658451706002),(1659,1040455770549117063),(1660,119859653353536),(1661,96768768532615),(1662,8892141388779454971934),(1663,1085496717980590253),(1664,1058466873409249419),(1665,16644522104),(1666,8486434619096563007647),(1667,1044962121572802695),(1668,1657391190910009447),(1669,113260301656094),(1670,990912328639144093),(1671,1008926173902381086),(1672,13893034119),(1673,128104850071694),(1674,14631305280),(1675,131951999180830),(1676,14631026718),(1677,614090803558139179633424580776),(1678,5030631863957386563715866889134251),(1679,56221839824645732097507474),(1680,981901830581215370),(1681,9150404801458388541468),(1682,837756402579759239),(1683,103366643605651),(1684,1917111),(1685,58639839069350577686372486),(1686,1008921775722152029),(1687,1982682),(1688,128652659474566),(1689,120406858768467),(1690,129207314800782),(1691,113260167438364),(1692,136355549470817),(1693,968389382498607239),(1694,990912328102273183),(1695,1035941172315086919),(1696,103916131229846),(1697,1094475325906346131),(1698,9150666051479267508390),(1699,1035951073422876774),(1700,864740062561566745),(1701,14630977560),(1702,824246703410593945),(1703,8707921672960638042284),(1704,58639654547857848767987850),(1705,8966176086144348250259),(1706,1117012562409168989),(1707,113811198763143),(1708,1080993118353195178),(1710,8412584591307564245134),(1711,1116991675178483832),(1713,8634098664021563957402),(1715,124523971651311920491274296),(1716,129207314800775),(1717,8043492070650799120522),(1718,1058442681200779430),(1719,927828395059961990),(1720,68915893012529460567990440),(1721,1099011915513651410),(1723,9150679559526753444023),(1724,98967590600819),(1727,1040450275608486038),(1728,9150675030637351862389),(1729,133054732320881),(1730,133057014775922),(1731,13825441905),(1732,124806650757288),(1733,8412557571359201657000),(1734,1026919682631073959),(1736,13872496542763753201720),(1737,8670843516337842946223),(1738,8855495604659660652719),(1739,113811198918791),(1740,1099011914909573335),(1741,1094495120471548039),(1742,990912328102273181),(1743,1058466323049701515),(1744,68915671624569631903293594),(1745,1094478076094898346),(1747,1094477526137757831),(1748,68915671629080378624761991),(1750,102815746203699),(1751,101167351849095),(1752,596756014607177867081553363110),(1753,238050106335263),(1755,119860592877646),(1756,1080993118353236138),(1757,119859652853819),(1758,1040432681274720431),(1759,810742502202245148),(1760,14362239062),(1761,13208413754460270772262),(1762,1040437628540108969),(1763,66195846802871445708161179),(1764,15033909344),(1765,8671010152272834715817),(1766,1058470171138973835),(1767,8375664084311025746090),(1768,1121521114201645228),(1769,1094495120404078731),(1770,123705259589656),(1772,846779546028318867),(1773,1026919682631098536),(1775,1058470170803527819),(1776,927840490828922958),(1777,8486430115490425069607),(1778,932353986262294695),(1779,963853886832238615),(1781,7896044219949998620695),(1782,963870386016215063),(1783,1035926881885814886),(1785,9150620988537844391975),(1786,8966144560948835467414),(1788,8855504637700055998634),(1789,15705309280),(1791,15034171488),(1792,16644989123),(1793,133048558166095),(1795,1094498968963342483),(1797,7158160953350030549130),(1798,1094498966815842487),(1799,1099011913835569335),(1800,8966176069101918019757),(1801,74961665925842512922214550),(1802,16107143265),(1803,68613513974664914764382374),(1804,73450914497709894297575559),(1805,35738154688538),(1806,1121523314097250473),(1808,463918594066341919),(1809,118761685672083),(1810,391848905400434713),(1812,1013416029702013070),(1813,7084391996402779259034),(1816,176477455179807),(1817,133057014923378),(1818,1982698),(1819,108202661326189092844003375),(1821,932341341542989959),(1822,126457662455905),(1823,7158178974346951868550),(1825,1040455773166362759),(1826,3210026235790281293849),(1827,74962256293718160435437736),(1828,564566551012904980684949651611),(1829,1040455772226789511),(1831,463043374290034030813263478815),(1834,103915324973103),(1835,842270997188452399),(1836,1117024657037074511),(1837,35738087710751),(1839,131955221332032),(1840,14631419982),(1841,71032878246906568029356166),(1843,123314123386405015691821122),(1845,15571148995),(1847,16107651184),(1848,73451099037210425460940954),(1849,1094492919233421465),(1850,25841342079002),(1851,1080966171660509242),(1852,8634098644228005576842),(1853,16108044400),(1854,113643491624268673533354039),(1856,16107913328),(1857,113258020085857),(1858,9150512907648506642489),(1859,74960116241692341310070841),(1861,1040432681274704047),(1862,1080962878159519856),(1863,614076899472173896322188918918),(1864,1396214294466838550),(1866,1026919682966642856),(1868,73148129640476875603099762),(1869,13825998912),(1870,931005871798895159290219675704),(1871,136355146842232),(1872,136355147104376),(1873,73450656238788712510881960),(1875,128655344189494),(1876,15704768542),(1878,1982523),(1879,1982650),(1881,15436824678),(1882,8670956114573656211590),(1883,436899197472727065),(1884,981883686357368922),(1886,16241590296),(1887,1008923972597653593),(1888,9150422813660022513722),(1889,1094503917571096749),(1890,1116976278793887833),(1892,1116978477548707933),(1893,927827291655610446),(1894,16107069552),(1896,16643981427),(1897,16644980856),(1899,123159933067360),(1900,15033401457),(1901,3800425643785433899033),(1903,40380067307745012927016967075641491650),(1905,74961665921321318558793817),(1906,136351925076083),(1907,9150593984536695742522),(1908,1058448728514699406),(1909,8855495625552529318035),(1910,990912328303599755),(1911,119859653206080),(1912,58639839069354975732777094),(1914,981886983147176070),(1915,945838393240854617),(1917,8670811988390866796691),(1918,1094493471136538771),(1919,129207784300683),(1920,1040455772025577647),(1921,581900129672843494267743715462),(1922,9150679541931815551110),(1923,80273610948699),(1926,1085468127255675049),(1927,614090803558139176332473483398),(1928,72544220078948580532043914),(1929,72544220132994524839559306),(1930,8855279415932480438384),(1932,1013397337601589383),(1933,133603750527158),(1935,69520318997307479908802582),(1936,118761685377159),(1938,7932973748439779303562),(1939,571996609764109550677863374870),(1940,554659404363929979563012718670),(1941,2398346975798534291481),(1942,391858252256043039),(1943,7969961827023786729610),(1944,15033401423),(1946,16712073422),(1947,123153624735823),(1948,1441288232415461441),(1949,29058392090),(1950,73450582442805770187129014),(1951,2066283055127776673814),(1954,8929070911222122463402),(1955,7932942221043364503687),(1956,94018646433823),(1957,188568324751382),(1958,7158178969948368552070),(1959,7084247865269100265536),(1962,680079281887633434),(1963,1585335794821455960),(1965,869297543829495962),(1966,873804443132747949),(1967,64684246675877799494352927),(1968,1089987120515678387),(1969,113652604410429874111307832),(1970,1040445325121503367),(1971,510089935987702996093879148678),(1972,1288129559589732374),(1973,886434588447054839993682411584),(1974,8080642294215360282803),(1976,614082944101267465319081320479),(1977,1026942225639661710),(1979,292764215704543257),(1980,391848905400533017),(1981,8855279414832968810608),(1982,1581239),(1983,842270991215616031),(1984,194065882890262),(1986,16711942350),(1987,2040014),(1988,1288129559589732378),(1991,12617969311017995788313),(1992,12618009843414642122777),(1995,72542633577879703047700622),(1996,7158142938951252525190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577747 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a22533ca67155d 0x299c609c3970a82 0x119c2af8b4b0c0a 0x11e634d847900c6) (w 0x18942a184d11a11 0x18840a6847d103a 0x7442ba859b0b3e 0x125c10b8dbf0a9a)) (q (w 0x19f4348825d02e2 0x1264053845b04c2 0x9c413a8d231b4e 0x19d434682651932) (w 0x181427684670d32 0x11e434a855f1696 0x126623c84f883a3 0x2bf419489e50925))) (q (q (w 0x9461544d194ce 0x148c23584e289f3 0x12346a284950336 0x119c34c86810cea) (w 0x15fc2e6883b0d2a 0x1acc33d419b8b9e 0x19cc0cd81710322 0x1a1c1f386471972)) (q (w 0x119c34c83dd09a2 0x13e460f869b08f2 0x237c2af8b4b0c0a 0x2784245419b8b92) (w 0x11ae23386990052 0x66c23589e10919 0x119c34c85cd1076 0x66e2af8b4b0c0a)))) (q (q (q (w 0x11ae24c81d105a6 0x173c41d857f1ec5 0x11e434a869b0b9a 0x1a4416984670d32) (w 0x25420e8c1d108d6 0x2d2c30284671532 0x1332235c1d10abe 0x1a8a24ccc1f031e)) (q (w 0x155c68444d1910a 0x1a642abc6270a9b 0x15d634d869508ce 0x83434385f30ce5) (w 0x134427f8f21009a 0x149c0b8850507ba 0x20ec2be8a291b22 0x126434884970aea))) (q (q (w 0x19ec691869b12a2 0x1814233869908d6 0x11e434a855f1696 0x28a42ab446b83a2) (w 0x254454c867b02f2 0x157c5a586050d36 0x125c235805f03a2 0x119c34c84790d2a)) (q (w 0x64455a826083a3 0x12340d58d4488d7 0x13446468c8089a3 0x19c12284fe8aaf) (w 0x216432380d10102 0xc1c57e84950d0e 0xa443986fd0916 0x19ec34c868f02e2))))) (q (q (q (q (w 0x1a4427c846b0aae 0x181423c82cf03a2 0x916233855f1696 0x39f4345819b05b1) (w 0xca424a868710c6 0x348c1228493091a 0x1a4427c846b0cf6 0x1814233869903a2)) (q (w 0x66e23c855f1696 0x66c33f84790c7d 0x20644fc8a088337 0x1a1418a8063072e) (w 0x1a0c34783131486 0x7460cd845f0d22 0x10cc25f8af90545 0x19745b982230c1a))) (q (q (w 0x9946d38d22848b 0x298c12286050ab6 0x117c348849703a2 0x14fc2a086930d12) (w 0x1a2c2b5867f1832 0x157c23386990b96 0x74634d819b08b2 0xf8c661863700c5)) (q (w 0x916233869907ba 0x11ae1cd887b07b5 0x306223cca2d1831 0x16444d24557843e) (w 0x19cc727811f035e 0x35c2a0868901f6 0x9741328c190346 0x5c40c586790aae)))) (q (q (q (w 0x15a433f869b08f2 0x19ca23cc1d10d2a 0x29c0598c9912b2 0x119c34c8479010a) (w 0x74434a85690cfe 0x88422f801888f3 0x1a6423c86050192 0x159c345819b08ce)) (q (w 0x11e62af81d10d2a 0x107c214865d12a1 0x14042828c8911c2 0x1a2c34c824500e6) (w 0x119c23c8d230ace 0x74434a85690cfe 0x32242ac88e08aaf 0x1a6c2b3868b0d32))) (q (q (w 0x19fc23384791a46 0x14140e886950ad2 0xf8c43745758a02 0x1a642ba859b87ba) (w 0x1a5423385670d16 0x17ec626459f83a2 0x19cc34385cb9066 0x19ec59e80fb072e)) (q (w 0x19fc23384791a46 0xe140e886950ad2 0xf8c60980628be7 0x167c60c85f30c1b) (w 0x1a2c34c85570c0a 0x74434a869b0ace 0x1a622abc4670abe 0x1a6c2b3868b0c1a)))))) (q (q (q (q (q (w 0x18360e8869508ce 0x174446585530899 0xa9415682d511c2 0x1a6c2b3868b0d32) (w 0x19fc23384791a46 0x30640e886950ad2 0x3222306c5570c1a 0x34b42828605048a)) (q (w 0x155c30685010b3e 0x159c345855f0d32 0x19fc23384791a46 0x155e0e886950ad2) (w 0x11e46918d2d0a0d 0x13ec77b85690cfe 0x159c345819b0aae 0x119c34c81d10d2a))) (q (q (w 0x10a407d8c188b3f 0x35c47986730a0e 0x11e4691867b0b3e 0x3bdc10685690cfe) (w 0x1a2c0cd855709f6 0x1a640e886950ace 0x282c69b459f88ce 0x157c69680710c0a)) (q (w 0x74434a85670d16 0x155c27d859f00c6 0x13ec77b85070336 0x1a2c0cd86990aae) (w 0x119c23c8d230ace 0x74434a85690cfe 0x237c6b385068337 0x1a2c34c820d0496)))) (q (q (q (w 0x348c33d869b0ace 0x15a433f846708f2 0x66c04281d10d2a 0x23c42e9855c8a0f) (w 0x17cc2ba45578bf6 0x19fc1568951054a 0x141c0e886950ad2 0xe5c1e286868abb)) (q (w 0x1a6c2b384290aae 0x14041c2819b010a 0x1a642ae88e10a0a 0x19fc23384791a46) (w 0x141c0e886950ad2 0xb542e888cb089a 0x348c2b3868b0aba 0x15a433f846708f2))) (q (q (w 0x181216ac1d10d2a 0x330c12280630152 0x1a2c0cd82d507c6 0x1a640e886950ace) (w 0x1a6a0cdc55f08ce 0x30fc09741d18a7a 0x1a5a122c04d0316 0x285a0cdc19b03a2)) (q (w 0x37e426141d18636 0x119e275856c85ab 0x11e65ff83d117b9 0x34ac4b681c116e9) (w 0x155e2958d728a0f 0x128e6c68d890945 0x5541cd80af14d1 0x157649e804f0092))))) (q (q (q (q (w 0x3532071c13501c5 0x85c3dd455f8272 0x20b42f184628aeb 0x70c50782031aba) (w 0x17ce02586088b3f 0x2b02302c26f1479 0x12e4247460d84de 0xb546dc8d94891f)) (q (w 0xaf470d44b98386 0x32f407886bb0d2e 0xa9c06b88151a5e 0x3d946c146218386) (w 0x70c1538d2f0a5a 0x118c4068dcb18c2 0x2cc12246258972 0x38d44ef8d2e8c4f))) (q (q (w 0x18fe1f18afa8c6f 0x19762b585691c65 0x24242f880f91055 0x35a474c46759366) (w 0xc8c3ff46798692 0x3e440f487c102f2 0x211c4788a430626 0x1cc413582d90b92)) (q (w 0x1eb471a8d2f0292 0x1c4432e876b0cda 0x5ce0b981e88cff 0xdba33fc37f0cfd) (w 0x1f8a247c31b091e 0x158c40946838ace 0x19743b5866d04ee 0x19e2343c67f0fc6)))) (q (q (q (w 0x5e421887ff03a2 0x1cc408881e90d76 0x1fc469781491486 0x211c33f87e30f26) (w 0x19b434382d90b92 0x28ac388865d0ed6 0x74671a867f0fc6 0x161c0d981570055)) (q (w 0x36400185730b56 0x386c141801b00c2 0x360a00dc1e7118a 0x2bac2b3880d0cf2) (w 0x3667578d2f1c6a 0x114c0e886751b05 0x34bc2b3880d01b2 0x1e44374801a82af))) (q (q (w 0x38d425a81d10186 0x172442382bd1d5a 0x36421b86970c8a 0x19743b58711102a) (w 0x6e0ab86bb1a5e 0x3d5c20f86790fa5 0x6c3f183e30e0e 0xc541f183c681b3)) (q (w 0x123c5a689a082af 0x21f42318483046e 0x15438084c7098a 0xd246b48a431062) (w 0xe0c4068ca91a6a 0x45c00d87e30fe2 0x32a20d9cd2f1c6a 0x4a40958b110092))))))) (q (q (q (q (q (q (w 0x1d3c34b80e50262 0x1dac3f182b1057a 0x1aec0e8801b0cba 0x36440942838366) (w 0x277c1cc85610f82 0x34d46b481250be2 0x32a440684310cea 0x17444658e350706)) (q (w 0x74432e876b05ae 0x1f8c14181b30d76 0x6e40a8d2f0036 0x3660cf851f0941) (w 0x17c45ed80f31711 0x33c2092c01b0f26 0x38d400d8125009a 0x1e4c0028506824b))) (q (q (w 0x49407b801b0fe2 0x3df4462876a824b 0x2145c18b01055a 0x67e00d81c1001a) (w 0x1aec0cf852d1a5d 0x49671a8005024a 0x67e012801f1109 0x67c2f88bdb0711)) (q (w 0x6c3c981251c6a 0x6ce756874e824b 0x9bc12641d1824a 0xe261f38f8e8507) (w 0x972241c56913ad 0x2e0c75742898512 0x634594448f9c6a 0x62c0c680c88943)))) (q (q (q (w 0x15ce411801a8a3f 0x38d40a48f6113bd 0x8d460a85879a5e 0x364c0e18dc71712) (w 0x38d469787931d5e 0x9b42c245ab8036 0x83439885859162 0x7cc5c481710a3e)) (q (w 0x364c0e18dc7055a 0x6c71a8d2f0f26 0x20342b088131d5e 0x120e241876b0b56) (w 0x76c0b282bf0415 0x2e2411a85868a3f 0x33bc2318f650a5a 0x34bc70187ad0692))) (q (q (w 0x16ae00d8e350386 0x292c5938761137d 0x14b415184830fe2 0x38d40e185ab1706) (w 0x32a2241cd2f0036 0x15f4127817114e2 0x1cc404c8a7d0b26 0x2ee43c984830426)) (q (w 0x1aec151820d01ae 0x16ac5c181c3197a 0x84e697801b1c6a 0xd24192805106ed) (w 0x84c3e08ca90907 0x6c2d58b830a5a 0x84e0d98d2f1c6a 0x2252296c5350e25))))) (q (q (q (q (w 0x19b229ac59311d6 0x9b413b87310b76 0x1a0a2d5c2650036 0x68424845bb8426) (w 0x16ec6c2466d8352 0xfd438984908ceb 0xc8c49e8d7f03da 0x1f8c0d981250cea)) (q (w 0x16ec3e0801b0426 0x70c11b81f28ceb 0x6cc11bc3d90972 0x84c3f1844f03a2) (w 0x16ec33a87c10036 0x84c21e41d19c6a 0x126e24d8d82887b 0x1f0425a8465087a))) (q (q (w 0x8da21ec5bb101a 0x1d3a11bc01b024a 0x10f440382370a86 0x16ec40a86750f82) (w 0x274477685f0846f 0x12546978d070366 0x296c2e6883b0a4e 0x74440a801b0d2e)) (q (w 0x1fc43c98a0907ba 0x204c32e876b0b56 0x84c3f1823707ea 0x119424d41d18f82) (w 0x8dc1fa85bb101a 0x8de10987e30f82 0x70c6c98bb718dd 0x1e4c33a801b046e)))) (q (q (q (w 0x7460d981d10fe2 0x3e5a11bc5731b05 0x164411b8a0f1dd2 0x158c40989bd0b92) (w 0x74410987e30e62 0x6c312876b101a 0x76c6e741d18366 0x63470b8bf2846f)) (q (w 0x12e40e1812503a2 0x1dac310801b0366 0x159c00d81b30c4a 0x49671a82130fc6) (w 0x12e20d9c0531921 0x6c71a8eaf0ace 0x49423182130fc6 0x36f41198c7c8037))) (q (q (w 0x1d8c6d8888f03fa 0x4960c681f31efa 0x7cc6de82370545 0x29c463f41d1831a) (w 0x1da40c6821d0eae 0x4967be81c3024a 0x1ac20289b50d99 0x49447d8b8903a2)) (q (w 0x3d3a092cf7d0386 0x139c1054213806e 0x7cc7be84c5175e 0xec6de8c9b031a) (w 0x8de7be86cd129a 0x3402b847b1b75 0xe1c0708f4a880b 0x2b420240e18eba)))))) (q (q (q (q (q (w 0x49439b894d046e 0x107211bc8fb1efa 0xd7c4ef8c91097e 0x1b34035806f031a) (w 0x23ec11b8757038a 0x35243ad43879efa 0x24e407044059efa 0x49439b8387080a)) (q (w 0x1bc0c6835f010a 0x19543ab8e0b0d4a 0x8dc0e286cd013a 0x149a04ecf7d11f6) (w 0x1db41f380e19096 0x19543ad84951ba2 0x328c24884930d4a 0x2cc00f80a716fe))) (q (q (w 0x99404e8005004e 0x3df447d8dbd010a 0x6da04ec125031a 0x3a2c0f98cf70356) (w 0x24ca0dbc18d1efa 0x6a474a8c7d03ba 0x325c22f8217036e 0x2740c68f7d0ec6)) (q (w 0x3df437c8125157a 0x3bba092ce35013b 0x3c13d8af5066a 0x1d8c02b889903fa) (w 0x6de7be801f0426 0x9520eecf7d1905 0x1d9c0d581b7145a 0x4940ee8149013a)))) (q (q (q (w 0x6ae7be86f9031a 0x23ec57a89ef0085 0x7f4007821704f6 0xb9c44c803b006e) (w 0x6ac4a5802300ae 0x4940ee809d0ec6 0x3df40a486f9031a 0x3a2c10b8a4a8087)) (q (w 0x1d8c02181ab9b7a 0x27b47be81250df2 0x10e7be81490eb2 0x2f6c1c088290eb1) (w 0x69c4a58dbd0b5a 0x1da410589750352 0x7dc4a681d50eae 0x3df437c818d0086))) (q (q (w 0x27cc4ff80bc836f 0x2204020800d000a 0x23ec3b181ab04f6 0x6dc1008c7d042e) (w 0x10c0fb894d03aa 0x3df437c8125031a 0x1a94562875a817b 0x734705835f1c1e)) (q (w 0x23ec3b68655017a 0x85c2b0823f04f6 0x6dc0d5820118fa 0x10c4a681f703aa) (w 0x1be40c687630eae 0x10e7be8125013a 0x3df405c80b10d99 0xf2c4fc8d4a813b))))) (q (q (q (q (w 0x199432c8a091676 0x14fc33440bd8cb6 0x2f40dbc671024b 0x325205ecdd50702) (w 0x14c67541cd8646 0x194405b82451812 0x4920eac5670cd6 0xc4c53184590972)) (q (w 0x19542ad80bd07b2 0x19bc24b81d513c6 0x159c33586710ac6 0x2d407b8506824b) (w 0x35fc67541d59476 0x19940ea81250cce 0x159c33580bd0cb2 0xf641928cea824b))) (q (q (w 0x193405e85670cd6 0x209a0eaca3b01e6 0x3c8431a80590806 0x14f433841dd877e) (w 0x2f477e8ebc8427 0x8dc790864c846f 0x28ec05e81d5025e 0xaac2be8e9083ab)) (q (w 0x199c0bc81e90b5e 0x12467542378ca2 0x8dc4f98cea847f 0x1f3a11bc5670cd6) (w 0x8dc675834b069a 0x38d211bc5670cd6 0x8dc0e387cf1ba6 0x8fc0978c09010a)))) (q (q (q (w 0x193c0ea800501ee 0x2c4c2b3866b024a 0x2f47aa8444824b 0x352c09286490caa) (w 0x10dc6a541d59d7a 0xce449f865a846f 0x27bc1898319010a 0x197c40c8445142e)) (q (w 0x1964332864701ba 0x2f406b81250c92 0x4960ea8ebd046e 0x49415e82370c8d) (w 0x19a2092c6550ce2 0x14fc75e8d4b181e 0x2f409286710cb2 0x6a092c56b017b))) (q (q (w 0x108c48241d59926 0x2fac00d42378842 0x9563a08c0e847f 0x33ba173ccd30ee5) (w 0x2a3217dc2fb05ee 0x234397438786fa 0x323c1d043cb8cd6 0x16c40b9440381f6)) (q (w 0x22409241738b2a 0x4ba21ec51d080b 0x11d411c449b97c2 0x140e281801a8473) (w 0x13d61c2845909ea 0xbb41788f2d0d4d 0x10162028de68ae7 0x10222d5c0f9120d)))))))) (q (q (q (q (q (q (q (w 0x21f430445bb81fa 0x365c30445f19eca 0x267c42f462190fa 0x16ec08e86bd1382) (w 0x17242c882ab01ae 0x274c6af82d7046a 0x8d6665876d055a 0x8d402988c50d79)) (q (w 0xa9c665876d055a 0x16ec4868aac846b 0x2e5c11a80290f2e 0x2ab40a481ed0be2) (w 0x17c63cb82350b76 0x17c471d85f303f1 0xaaa11ac2350b76 0x16ec4ad81650b0e))) (q (q (w 0x275462580510c12 0x1f0c04c82348be3 0x76c35e88f714d2 0x1d46af8733125e) (w 0xaac5bc821d17b6 0x1c00685bb1772 0x57a11ac5f10f2e 0x76c4e9815900a2)) (q (w 0x1e5c5bc82a71abe 0x18820acc2350be2 0x32aa0acc159046a 0x292c6554235911e) (w 0x5643d781f30b77 0x17c63fa8b790556 0x2f8c27d84871d41 0x121e0028159010a)))) (q (q (q (w 0x121a2f9c8f50241 0x17cc04c87c313de 0x25b435e82ab041a 0x5c439987f516f2) (w 0x65c0d081f50076 0x65e2f88a2f000a 0x7cc0108a0f06b9 0x5643d787f50b76)) (q (w 0x65c4568b790556 0x65e76987970556 0x65c0ac82350f5d 0x114c23341a18386) (w 0x15c7b089ad0252 0x840c6848517b6 0x76c4e981e103e6 0x5643cb8d5f1996))) (q (q (w 0x10245bc82ab054e 0x6840e1819708be 0x3ba46578d5e8343 0x682233c1c316f2) (w 0x357c4b58a230076 0x119c0e18b79054e 0x68411a81968343 0x6860e181590f5e)) (q (w 0x1fd452582191da5 0x1e5c0d0829d1b26 0x70c0ac87af1956 0x119e70d876c846b) (w 0x261c556851f18c6 0x1e5c3fa86bd00ae 0x68401b80d702b2 0x70c11a82a3055a))))) (q (q (q (q (w 0x121e026885e890b 0x119a242c1a1090a 0x12144c38aad0406 0xab406b81590f2e) (w 0x1af40e182350546 0x1f9211ac1a1090e 0xe041bf880f0ace 0x22b471a44678f5e)) (q (w 0x121600680070032 0x6a243c95b0035 0x2be45d6451f995a 0x88c49084ff0dde) (w 0x14424286088b77 0x1e5c11a84670096 0x39ec1c18dfa846b 0x17c65798ea888cf))) (q (q (w 0x1fea310c6d1036d 0xc5469f86258a7e 0x22c4ac464f8a72 0x19667b587688117) (w 0x19763a68a630e91 0x144e56a85131ae5 0x6a334c1fd1ad9 0xe5c00d46759266)) (q (w 0x85e10b801a872f 0x6a10cc2190035 0x13fc00d421b8436 0x13f627e801a89ff) (w 0x6a280c5010035 0x13b428a445f88be 0x19e6456801a8a2b 0x6a232c4ed08c9)))) (q (q (q (w 0x13ec00d44f789ee 0x89e276822689f7 0x6a1c6c38d0035 0xe5400d43918722) (w 0xe9627683a4872b 0x6a1cec39d0035 0x87c00d439b8736 0x88e111801a843f)) (q (w 0x6a110c2210035 0x13b4231467f93de 0x1a0e51f801a88c7 0x6a343cabf0035) (w 0x2a0c00d468b9536 0x1a46516801a8d1b 0x6a349cad50035 0x210c00d469795a2))) (q (q (w 0x1a8e52a801a8d33 0x6a33bc6770035 0x2dc400d46b38dde 0x1b4656b801a8d77) (w 0x6a374c8190035 0x2db400d46ef943a 0x1c4659b801a8df3 0x6a389cb730035)) (q (w 0xebc00d47158e2a 0x1cc64d5801a875f 0x6a1ffc4ed07fd 0x2fbc00d46138c26) (w 0x1d3e5f6801a8e9b 0x6a3abc4ed1639 0x2ecc00d4763953a 0x1e462768c028ed7)))))) (q (q (q (q (q (w 0x6a34ec4ed0d39 0x2eb400d47939762 0x1eb6640801a8f2f 0x6a3e0cd770035) (w 0x2a4400d47c398ce 0x1f8e6cd801a8fa7 0x6a3f8cd990035 0x13b46c047fb9b4e)) (q (w 0x201e536801a8fff 0x6a406cda30035 0x380400d4813962a 0x2066707801a902b) (w 0x6a411cbdd0035 0x222400d48279ba6 0x20ae70c801a9053 0x6a416ce110035))) (q (q (w 0xcd400d4445888a 0x20c66fa801a866b 0x6a421ce0d0035 0x381c00d484b9aa6) (w 0x1e9e3d3801a90b3 0x6a42fcab70035 0x2e2c00d47bb8f76 0x21be51c801a90c7)) (q (w 0x6a439ce730035 0x35cc00d487b9d86 0x22262768eae9103 0x6a44acedf0035) (w 0x13b44b148999ce2 0x23ee672801a915b 0x6a483cb2b0035 0x2a6400d490d9e0a)))) (q (q (q (w 0x22f645e801a9267 0x6a2f6c5ed0035 0x248400d4917922e 0x116022801a9243) (w 0x6a45dc8bb0035 0x261400d495b9e7a 0x110e221801a92c7 0x6a4c2cc0d0035)) (q (w 0x3c6c00d499f9452 0x26ae5da801a934b 0x6a4deca2f0035 0x13b47a249c19d46) (w 0x27862768b2693af 0x6a288c5110035 0x291400d44418882 0x27be64b801a93c7))) (q (q (w 0x77a4f9cb330035 0xf400d41df89da 0x1e763ce801a807b 0x6a0d1c1a30035) (w 0x13b458045458a8a 0xe8e27683a293ff 0x38d250ec4ed1a5d 0x294400d4a2989da)) (q (w 0x85610a801a9457 0x6a488c9110035 0x2dbc00d428d851a 0xe8627683a0945b) (w 0x6a0a5c14b0035 0x327c00d4a2f981e 0x28ee61b801a9473 0x6a51ecae70035))))) (q (q (q (q (w 0x248c00d488b9116 0x28fe2768aaa9247 0x6a522cc3d0035 0x12ec00d4925924a) (w 0x178e2f1801a8977 0x6a2bac5750035 0x11ac00d4a5199be 0x1d063a0801a88d7)) (q (w 0x6a2aec55d0035 0x11e400d43a7874e 0x2896512801a88f3 0x6a1e0c3c10035) (w 0x2da400d4a5599e6 0x29b6673801a94b7 0x3d82541ccc90035 0x299c00d4a8d89da))) (q (q (w 0x18de276863694cf 0x6a529ca530035 0x155c00d4a91961e 0x2a666a1801a8aaf) (w 0x6a19bc3370035 0x13b4247485790ae 0x161e2768586891f 0x6a0d5c1ab0035)) (q (w 0x95400d49399272 0x100e276840284ab 0x6a276c5bb0035 0x2d4122401b8a26) (w 0x144e44287ce848b 0x16ee66780fb009a 0xa448783fd0289 0x3d1c00285630b76)))) (q (q (q (w 0x16ee02680b5025a 0xa8c0ac84fb1755 0x28dc16c82ad04da 0x113430385d30386) (w 0x144aa87cf1a2a 0x63c12288c90b76 0x2d4096845507ba 0x1c4fd83a3009a)) (q (w 0xa44878ccf01f6 0x243c22a8429000a 0x3ec7a380050052 0x13405a812d199e) (w 0x13466780fb0a26 0x2fe44dc8569048b 0x13405a8245117e 0x55410184b8848b))) (q (q (w 0x70c07980f7155a 0x118c1e0445585f6 0x11bc6c4896d1b96 0x11545bc82fb1eba) (w 0x3b143f344558386 0x1e5c7a682a68a27 0x2c945d580168b77 0x3dc122815501f6)) (q (w 0xe5c666401781e6 0xbec4ff83c09537 0xe3c2244a9d8386 0x27440878a4f08a2) (w 0x4341208082871f 0xf5c03b80c70772 0x301c11187970736 0x33543624077815e))))))) (q (q (q (q (q (q (w 0x121477d88c88107 0x5c1228083002a 0x287403a838e8107 0x12141e08b891706) (w 0x91400a80af180e 0x28a454d40c7802e 0x31c5928a9d0f9e 0x5c1228083048e)) (q (w 0xe5c52685068107 0x1a744948011048a 0x31e00b8083115e 0x3ba46578d891dfd) (w 0x7045bc80c70f9e 0x5e00b8083008e 0x1402381c5172d 0x19ac1be86608107))) (q (q (w 0x4ec09c823c818f 0x37e06f811e821b 0x2c6a09dc23b0515 0x10dc56f41c58972) (w 0x2acc6ce87228483 0x117c25c42458a82 0x1c7c1228734871f 0x90656182411682)) (q (w 0x9160b181b511ed 0x8fc490806d1061 0xfbc34343b98e9a 0x188c34187290e3a) (w 0x1a1a228c397149e 0x1c7c1bf87250ac6 0x293c18884510e62 0x188c1cb871d0d06)))) (q (q (q (w 0xfd434344518e52 0x2bea1d7c3af072e 0x35c35087351f02 0x343420c89ad0cf6) (w 0xf741cb83db010a 0xee437483af0e4a 0x367c228474d8e52 0xfbc3f189850d8a)) (q (w 0x88c1cb871d149e 0x114639483b9047e 0x17fc07d85911f11 0x1e4c3f183dd089a) (w 0x1a1c22880d701fe 0x107c39483b9072e 0x1f8c1d787250cee 0x1ca41dc80ff0f26))) (q (q (w 0x19dc2288686915f 0x297a228c8af072e 0x1e4c3f18325075e 0x114420c874d01fe) (w 0x11461cb87290772 0x1d364b1834302f9 0x16442ff8afb0e69 0x19ec1ee80850242)) (q (w 0xe5c4d686a11a1a 0x1ca43a68a090e4a 0x1c7a3a6c7e30e3a 0x282c18987938e16) (w 0x26b4350874d07b6 0x106406b89630672 0x1e4a3a6cac3072e 0xcc41db8311067a))))) (q (q (q (q (w 0xf6c22285010626 0x3d403580710d42 0x35c01f874d0d8a 0x1c744b184190672) (w 0x2dda198c3970e52 0xcc438e872907e6 0x2bc7b443b78e3e 0xd2c4188155010a)) (q (w 0x181c2cc84510826 0x1ca41f98725089a 0xcc420f83dd0e3a 0x1a82209c857076e) (w 0x21f408f815501ea 0x215c209867f01ae 0x181c2cc84511ee6 0x1ca41f98725089a))) (q (q (w 0xcc420f83dd0e3a 0x2ef44ef4331876e 0x11441cb86030c46 0xede19884450fc6) (w 0x1ac3628d9f1585 0xe5c19884450fc6 0x2bc49f86a08827 0x19fc19c834f02aa)) (q (w 0xc4c3f184510826 0xcc422280850dd2 0xcc60be83b70e3e 0x2b321dbc339127d) (w 0x344c0b744138c3a 0xc242388ab888a3 0x16f62de87068c3b 0x32423a6c0f70d39)))) (q (q (q (w 0x11bc30e479382aa 0x1340c781f88c3b 0x14c629887a0915f 0x133254ecd550fc9) (w 0x9b416941b38366 0x1d9c29f876e85a7 0x36240798b78899b 0x1d344578bbb17ee)) (q (w 0x28a40e18a0f1dd2 0x3d323a6c0531442 0x25344a98e0b0942 0x14c510818d0ec2) (w 0xe04746474d8e9a 0x15ac4dc47619bc2 0x2aae3a6820312a7 0x2aae5558a0f1451))) (q (q (w 0x372c0c184650365 0x1d343b0804d0aca 0x6ce55582bf0ad2 0xba215fc45508c9) (w 0x7b466c8f7d13ae 0x13415f8c9103de 0x6ce3a68aab0366 0xafe0e184651921)) (q (w 0x15b418385150a75 0x19b409a862b0656 0x362452581290352 0x2e245bc851b17b6) (w 0x11940aa80f31b9e 0x1d3430e8c9112ae 0x6cc0f98047009a 0x6a6026874d057e)))))) (q (q (q (q (q (w 0x7b451482fb1b25 0xbec7b3851a857f 0x187415f8c6f1452 0x6a40c181ef03da) (w 0x6a60d9874d009a 0x28a450e80fb0a35 0x2fdc17d8a28857f 0x3cc07b829f115e)) (q (w 0xba616282be853f 0x357c0b783ad0cc9 0x28a21d6cc7d0ffe 0x2e8409883ad1dd2) (w 0xa7c09582e9059a 0x394247429f855a 0x6cc0d482bf053e 0x6a43a68f868353))) (q (q (w 0x3e436441b380be 0xacc3b7429f81ea 0x1c1416942b392a2 0x5b42b18e86857f) (w 0x1fe2174c16b02ce 0x35e21d6c7cb0a82 0x11560b5816d02ce 0x11bc1d684750fe2)) (q (w 0x5e44f787e8891f 0x94c458805f02e2 0x237c48887eb041a 0xb4c2e48d790a7e) (w 0x31f4239847108de 0x5b40b581670de6 0x244410686f48a2b 0x5b40b581671af2)))) (q (q (q (w 0xaf43478abb18f6 0x2f3c3798515055a 0x91c17485630fea 0x123c36c8c7d0f06) (w 0xba60b3816d02d6 0x201a247c4371a19 0x5ac23a846f1af2 0xba4394816702da)) (q (w 0xba40b6874685d3 0xd2426042e982ce 0x314428ac47308de 0xeb43f782e90fb6) (w 0x1fac29f87f8875b 0x27dc58d43ad875a 0x14fc40387cb0fd6 0x236c3798bcf0a82))) (q (q (w 0x5b44888a4d00ea 0x5ac23a81670612 0xa43c1830f061a 0x11bc238848d0916) (w 0x5ac0b3816d1af2 0x22c447383c28613 0x5e418a87f51dc6 0x1b6402f87a50ac2)) (q (w 0x1ca43f882530a2a 0x14fc40387cb0fd6 0xe143798bcf0a82 0x11544888a4d041a) (w 0x11bc1d683091bde 0x59c63e847308ea 0x59e174816b02da 0x5ae0b385691949))))) (q (q (q (q (w 0x59c0b5856b0fb5 0x236421b88dc82cf 0x5b64c183c482d7 0x59c43a834106dd) (w 0x1bc4c480c085d3 0x3afc40b43098292 0xacc4a88736861b 0xc3e45b84fe8567)) (q (w 0x250c0258f070db9 0xc2405483d100de 0xd0618483d106ea 0x1bc1a08b470175) (w 0xd0618483cd0292 0xd021d6c26b12b1 0x115618483d11486 0x11541848a29072d))) (q (q (w 0x2f6c00c43098682 0x11562b382e28683 0x2fa207c40f1939 0x2fe0a4806f1312) (w 0xf341e886e90f9d 0x2392237ca29017e 0xbe40e6447182f2 0xd347838bfc839b)) (q (w 0x2fc05a846f0692 0x270205fc30900de 0xe940af815d02c2 0x1bc17c8349069a) (w 0xc2405f80a50142 0x11be3e783a582ce 0xd2c1d282f90681 0xc2405f80a108de)))) (q (q (q (w 0x621a0c373017f 0x2f6c0b081550596 0xd0400f804902ba 0x2fc184806f05f2) (w 0x180c4a28b9680df 0x147be804b182e 0x3bc20e40bf80de 0x1bc37f40ef8696)) (q (w 0xd0603783d28613 0xe9603780ef1439 0x13f434383bb0229 0x2c241538623006a) (w 0x140201ac2c301da 0xef403e85170bea 0x2daa03ec1150226 0x6b400741138066))) (q (q (w 0xb244b582dd05be 0x188c089887d00fa 0x1594256803512b6 0x2fc3018199027a) (w 0x1bc7be8309000a 0x2ec2b483a502ce 0xd67be80050182 0x3bc7ad8a1d12b5)) (q (w 0xd343118041007e 0x3040378603006a 0xba201acf7d000a 0x4401a83cf07e2) (w 0x3df400280bb0182 0x33d201ac56912a6 0xc4203ec16707de 0x59c42240bf82ce))))))))) (q (q (q (q (q (q (q (q (w 0x44e0b38a0881df 0x4a08ac1670d25 0x59c007401382ce 0x260b38008801f) (w 0x10e20ccc16707dd 0x59c38a41ad82ce 0xb760b383fe8593 0x2f42174c167099d)) (q (w 0x59c631430982ce 0xe960b3852e8623 0x36821dec1671b15 0x59c6d443cf82ce) (w 0xfc60b38d7087df 0x20c21ffc16713f9 0x59c724443982ce 0x11ce0b38dda88df))) (q (q (w 0x2d3223ac1671129 0x59c2f6448b82ce 0x110e0b38442895b 0x285a267c1671309) (w 0x59c0b7451582ce 0x14be0b389c082df 0x14422f6c167124d 0x59c4b6451182ce)) (q (w 0x18760b38a328beb 0x3a52332c16718dd 0x59c6c6468f82ce 0x1b660b38db08d27) (w 0x1d02374c1671495 0x59c25146ff82ce 0x141e0b385068947 0x2d0a2cfc1670b3d)))) (q (q (q (w 0x59c12a470582ce 0x6e0b3801a84ab 0xee20d5c1670355 0x59c1f943b982ce) (w 0x59e0b3845087e7 0x4ba141c08d0505 0x15a44dc445193ca 0x1ca671882d28e2b)) (q (w 0x5a413e83ef095d 0x7360e686028e6f 0x732301c53f0f31 0x153c3bc47418332) (w 0x1d361bf87708e8f 0x1fc405f83bb04a9 0x95622f869715ba 0xeee3bc85410f31))) (q (q (w 0x14f43cc469784aa 0x1e0e6b485c68ec3 0x1e961f18a890785 0x14144f7889d09fd) (w 0x18cc73e8525092a 0xf0c2fd88f10b8a 0x1e543be826d07c6 0x15a42b085670eaa)) (q (w 0x1e2422f82f105da 0xbac34b87750c06 0x1a5e3b086030f12 0x367c3e5c5430e71) (w 0x11143f1809f0b8e 0x195c2a08779072e 0x15843ca83dd07d6 0x1f6e3cc85670efa))))) (q (q (q (q (w 0xe5c07889df0e99 0x1a042a087790f96 0x1d543ed87991552 0x1f2e2b3877d0ad2) (w 0x19e418586771229 0x8fc1dc868714ce 0x188c2a08779072e 0x1e642b082eb0f96)) (q (w 0x1f6c3d287748fb7 0x1df43cc826d0a7a 0x15842b387550f2a 0x91c17882ed0ad2) (w 0x125450d46978d2e 0x1f6e1bf877c8f4b 0x16d617682f30b69 0x26c23f4c17912e1))) (q (q (w 0x1dc23f5c2f305da 0x16d437d47ef86fa 0x307c27c812e8b6b 0x317c42c81c70b8e) (w 0x1e642a0877901f6 0x1a5c2da878508be 0x1e3469a87ee8b6b 0x1fbe34b85630efa)) (q (w 0x2ffc02d83230ee9 0x1fbc4dd8c1f1e5a 0x1a9c12382f105da 0x1d84301878908be) (w 0x16d43cc85410ef2 0x16e30187890ec2 0x99c13481d30b45 0x160c44382d905ae)))) (q (q (q (w 0x1e143f586170ba6 0x4367878100b6 0x1bec3018755051e 0xbb441a8a628003) (w 0x9b434b878d05e6 0x138c2a8879880b7 0x1e5434b878d0a46 0x27bc2858b1a84d3)) (q (w 0x20ec2bf8269092a 0x17242e685cf108e 0x16c3c2845f05b2 0x91c000879504da) (w 0x180c3c486970eaa 0x171a000c7610df6 0xe5c389835706e2 0x15043c487790692))) (q (q (w 0x16e3cc853f0a7a 0x117c7758b510f05 0x14fc3f587890f0a 0xf0c3bc85f710ce) (w 0xbc417683e30a82 0x1df2134c7990d2e 0x15943ca82690ad6 0x1e6429e805b0eea)) (q (w 0x1dc2000c0010df6 0x1e34000805b8702 0x152439c40018d2e 0x138e1fa81cc84d3) (w 0x1e62285c45f1011 0x42a8c7390a86 0xbc4176891e8003 0x6b443e810085e3)))))) (q (q (q (q (q (w 0x1cc451789df08f6 0x45c1758397088a 0x1a7a2c1c7390e8e 0x2d1c1e085c700d6) (w 0x91c1758583033a 0x2d1c2e3406b8002 0x4123819d1246 0x1ae035842f0c46)) (q (w 0x67449189770b8d 0x41238623085e 0x14045328bfa885f 0xf042e3867900e6) (w 0xbac0ce81c312ee 0x1df22c1c001048e 0x21443ca83f50706 0xbb403885010a0a))) (q (q (w 0x1a5c3c6878505e6 0x277c1cd806b07ba 0x1ce42a787790736 0xbce035842f0b06) (w 0x2cc415784830b8d 0x1de438282f3072e 0x10bc2c187390a9e 0x1ae00082eb00d6)) (q (w 0x1d1c50288270b8d 0x5c5fc8b970e72 0x91c03586a700a6 0x1ddc442406b8002) (w 0x1ce42a587890386 0x14c12387790a9e 0x180c3c442af8002 0x40298d3505e7)))) (q (q (q (w 0x1ac3ba8573055e 0x28741a48cee80d7 0x9a400082af9452 0x1e3402d806b08c6) (w 0xe744ef406b8d2e 0xe3c2a8426994a2 0x1d8417980010d2e 0x2f6c49c400180d6)) (q (w 0x5d46e6892f00de 0x159c3c6406b88be 0x10be10f801885e7 0x1e24000871b06a6) (w 0x1c6c0a4805a86a7 0xbce179805b8002 0x19fa02dc05b0f19 0x1f6a241c34b10fa))) (q (q (w 0x120e241877105e6 0x1e5432b82770f95 0x28bc1a1819901de 0x3df43aa805b05d6) (w 0xbae4b180010e36 0x438d8d3b0e99 0x152e1cb82f30efa 0x222c058846b112d)) (q (w 0x1c6c175854b0b8e 0x1a02058c4830002 0x3ac1ee873915ee 0x1d5437c84ad01fa) (w 0x1df4000871b1efa 0x402075c41f05e6 0x10e434883ff0876 0x1c6c2e389fb0172))))) (q (q (q (q (w 0x2c424183970002 0x4b2058c0b101d6 0x39c01185ad17be 0x10e422283db109a) (w 0x3df41cb80b1016e 0x617980010e36 0x1c1a058c0fb0345 0x16a075c2f111fe)) (q (w 0x13545a7405b8ac2 0x131c7868d888203 0x21fc2e341018202 0xdac3b887b51ad2) (w 0x107c2fb85e706a6 0xbbc17680eb05e2 0xbcc3be80010eea 0x402d87948003))) (q (q (w 0x16e10081f68003 0xeea075cdcf0f81 0x117c30740018002 0xbb65d285c885d7) (w 0x53a000c7610001 0x27dc17d8f0301fa 0x210423942ef8316 0xe7c08a42f18e6e)) (q (w 0xb2448782f3860e 0x117c2b385630d96 0xd4e003800503aa 0x159c3658eff121d) (w 0xd4c22f8bff03aa 0x22dc6f284c28777 0xc1c3b186ef06a2 0x158c77f84b3060a)))) (q (q (q (w 0x75434c81a50ace 0xeec1a9845f17fe 0xb2418381148777 0x140c11c8c550ac6) (w 0x1a640d2845f09fa 0x3154164423983aa 0xe342ba86930ac6 0x1a640d2845f060e)) (q (w 0xb261dd823903aa 0xf642548257061d 0xb241cf80bf1852 0x19d41b086ff0472) (w 0xeec34c81d508be 0x1d8a11cc00d0022 0x1acc61484b3060a 0x1b44165821710be))) (q (q (w 0x117c00882390082 0xeec0ea8699034a 0x8840b487c28473 0xbfc529814f0392) (w 0x117c37e84b3121e 0x6341a98699034a 0x159c11c81d50776 0x8840a742c98ac6)) (q (w 0x1bba187c3030d66 0x1bfc6148c95116e 0x218c1b082f706a2 0xc3c2b182c90cea) (w 0x1a641a983bb0472 0x45211cc45f03aa 0xd44006839f0ac6 0x218c05f831b063e))))))) (q (q (q (q (q (q (w 0x8e417a845f06c2 0x53c1a687d28593 0x58c6a284b30052 0xc3e17a845f09be) (w 0x19d41ca838d0ace 0xc1c11c836110c6 0xd362b1845f0592 0x12cc12b81c51045)) (q (w 0xc3c0b183d71a8a 0x218c33a856709be 0x8e417a83610dfe 0x117c16486b3060e) (w 0x346a0e2c34d0ac6 0x137c6dc81f502c6 0x8841a8836d0ace 0x218c33a81c5001a))) (q (q (w 0x1acc183823906c2 0x7162b1845f0592 0xbd418d833f017d 0xca41cd81608593) (w 0x45431e8b5f0f86 0xb2420083050ac6 0x10411c82f508be 0x2e7a164c1c50da2)) (q (w 0x3474477847302ce 0x11542b182210436 0x159c1b683270d16 0xc1c18586b30802) (w 0x117c36880410592 0x59e0e2823905ea 0xc2c10dc5670ec5 0xb260e28167097a)))) (q (q (q (w 0x117c0b282171635 0xb2c0c382248617 0xb2e22f89ef0616 0x12cc26881651a3d) (w 0xb2e22f82cb0666 0x1f0c43781651a35 0x54477f81c70596 0x2d7c1e883290736)) (q (w 0x2fc2698563022a 0x12f411c82f508be 0xb2e16481c502ce 0x59c25e83050435) (w 0x158c28b421b838a 0x2e9c529819302ca 0x2fc5a8832703de 0xdcc22f83230dde))) (q (q (w 0x8e417a821b0596 0xb240e28167097a 0x59425585168327 0xc2c2888d448617) (w 0xc8c0c986ef091a 0x86c05f82cb163e 0x7140b381d90592 0x59e22f823905ea)) (q (w 0x3ca202dc18300b5 0x210400441939492 0xa3c78388ce838b 0x3462076c0ed01d2) (w 0x17c0d780d71cea 0x185a0ecc1f10386 0x256468a421b9e76 0x6141328691010a))))) (q (q (q (q (w 0x346407680090ff6 0x76440682c5058e 0x3df407280f1143a 0xb5c1d88a76830b) (w 0x9942e4825b04c2 0x70c08f86b70b22 0x6344ab81e30086 0x8e64f882a283b3)) (q (w 0x27c18f85150a25 0x27441cc830907a6 0x96e1ee879b01fa 0x273c2c984f117cd) (w 0x9bc4fa80d7023e 0x28a450e8ed10a26 0xb16109853d0d7e 0xb1449d85631e6d))) (q (q (w 0xf740e687b108ee 0x148a162c4950a7a 0xb2641d857d1606 0x9bc16485930241) (w 0xb1405f84a91da2 0x2a42488213092a 0x279435f8735010a 0x2c5c5908afd0716)) (q (w 0x28744698aaf0652 0xb1629e83dd0f36 0x28a426284171111 0xd9405f831f12d2) (w 0x367c57584c50716 0xb140e380ff069e 0x28a43cd8889143a 0x3cda162c53d07ba)))) (q (q (q (w 0x158418f8ecd0a2a 0x27441cc825b07a6 0x28740e687b1058a 0xf7429e879b1112) (w 0xf4431b832c84b7 0x27d479b42c5804e 0x28a450e838b017e 0xf4c164c53d0f36)) (q (w 0x28741628a430f62 0x96c76683dd0a7a 0x12dc3c842c59452 0x1afc109843f0ede) (w 0x234c165c0b50152 0x21429e87351112 0x1afc18983b68613 0xe6405783d3083a))) (q (q (w 0xc1446a87b10612 0xf7450e8085058a 0x118c25c805f02f2 0x96c40188891452) (w 0xf5a162c53d0e6a 0xe04766430987ba 0xc2c54587b08617 0xb14184839911a6)) (q (w 0xb1629e83dd143a 0x96c40181791125 0x118c25c805f0a7a 0xc264448a2904b6) (w 0xce420a897d07a9 0x1afc06b83088647 0x14f450e888901f6 0xb1629e8735058a)))))) (q (q (q (q (q (w 0x5e430285611da1 0x67c054805f0426 0x1afc12d88031452 0x14f450e888901f6) (w 0x6bc19184c68613 0x47c2ca85b103d6 0x33ba191c0d702f2 0xc945214333941a)) (q (w 0xccc02f83230f62 0x222407d86bf0612 0x14f439a880307ba 0x96c2318a1d1452) (w 0x2fc1c583d68613 0x2b743cd8c250642 0x28a41ee825b08c6 0x27fa191c53d143a))) (q (q (w 0x352199ca290386 0x214165434d84d6 0xccc02f81790646 0x200c44488d30612) (w 0x96c162853d0e6a 0x15943028ed08597 0x84c35f834d0ede 0x14f4042809f015e)) (q (w 0x14f4401817907fe 0x96c2318a2915ba 0x2874444839913a2 0x17c7118b888613) (w 0xb1416580fd0612 0xf744448a29143a 0x27fa162c53d0e6a 0x340e382cb81fe)))) (q (q (q (w 0x22245148a1d058a 0x7141428512858b 0xd0c4fa84d70012 0xe2c2d680bf1316) (w 0x2e458c8aaf07b2 0x1e6c5148b0511a6 0x2474444825b0a7a 0x71650e83dd058a)) (q (w 0xf642d682650d6d 0x3ec46986bf0172 0x1dbc0e280d701fe 0xf741628f7d123a) (w 0x71629e8889143a 0x71c0de83ef02a1 0x1ec42b3830a84b7 0x329a162c53d0292))) (q (q (w 0x14f416287e70292 0x2a341ff89d0858b 0xaac5bc89ff00da 0x28741a182c51112) (w 0x20843ec43099452 0x15a43b7430b9072 0x84c1be8f2b1d9a 0x2abc08980ef0fce)) (q (w 0xd0c16287350f36 0x28a450e83490f62 0x1054469853d0d7e 0xc2406b80fd01f6) (w 0x28741a78889055a 0x26ba184c53d1452 0xc8e2c984f11076 0x3b44199c839139e))))) (q (q (q (q (w 0x2abc07781990426 0x35c07e841511a6 0xb1439a81c50f36 0x1afc514834f0686) (w 0x28744448309197a 0x222418482a70a7a 0x271c16282ca8613 0xb2e50e88890612)) (q (w 0xc2e1858dad1eed 0x137c0b482c113c1 0x1afc185876f0ad2 0x228c1ec8213016a) (w 0x2abc1c580bf0642 0x1cd43cd82cb11a6 0x28a4262853d058a 0x28744448309138e))) (q (q (w 0x3ec19986be8583 0x222429e8a1d01ae 0x84c76889ff0597 0x1e6c16080ef0332) (w 0x14f41628735038a 0x28744448309138e 0x2a457e8b868583 0x3b44165867107ee)) (q (w 0x35a43d88f370ac6 0x3b34575841b11a6 0x1cd40e2870106ca 0x28a4262853d058a) (w 0x28744448309138e 0x113c66842c18582 0x337405a83d9107a 0x271c0a880fb1a7a)))) (q (q (q (w 0x71c29e879b143a 0xc261608a291112 0x9bc41c832314b1 0x228c1098089038a) (w 0x54420e838b017e 0x71c3cd8a1d138e 0x1cd41608a291112 0x14f418486bf058a)) (q (w 0x3ca479b8ecc8617 0x3c842b083730ac6 0xc2c76883f90aca 0xe2c20f80bf1146) (w 0xb140e2841d0836 0x1e6c50e89c702a2 0xb045148889038e 0x3dfc3b7430b8a7a))) (q (q (w 0x28a40e1805f0aca 0xa8429e83090d7e 0xc2616088890616 0x2abc190c38b017d) (w 0xb2c33880ef1146 0x71418583091da2 0x271c0a882c50e6a 0x71c29e879b143a)) (q (w 0xb2e1608a291112 0x17c0d78085143d 0xb0451488890386 0x200a184c53d0d7e) (w 0xc2457e811f133a 0x17c0d782c50e6a 0x28744e381510386 0x28a444481c70f36)))))))) (q (q (q (q (q (q (w 0x35c29e86bf0582 0x222450e841b1a7a 0xc141648ecc8613 0x104479089810f62) (w 0x28744e38151155e 0x22240e3853d0f36 0xb2c18482c11452 0x35a474142c98ac2)) (q (w 0xb743f385611d9a 0x28744e381510592 0x22240e3853d0f36 0x3b32164c2c11452) (w 0x14f42b4856b1db2 0x16bc278885a8597 0x71413681eb0b7e 0x17c0d782c50e6a))) (q (q (w 0x28a444482c10386 0xb2c3b782c91da2 0x3ec50841eb8a7a 0x1254424852685bb) (w 0x5e440183290922 0x6bc0e281eb02e2 0x271c0a881c300be 0x22240e3879b143a)) (q (w 0x1dbc13682c11452 0x14f416287350596 0x2d920e2c2c91da2 0x329c1b587e70626) (w 0x21404485eb0ce2 0x1bc43b78a1f005e 0x6bc16287350fee 0xb040e1805f0672)))) (q (q (q (w 0x7141a487b11112 0x429e8a29143a 0xd243d88f310ad6 0x14f45148a1d038a) (w 0x7141a48ca683d7 0xb2629e8a1d1452 0xb243f381131e5d 0x3ec1a1879b025e)) (q (w 0x7141a481eb0d7e 0x222416081c70386 0x71650e8a290a7a 0xb2605a80af11a5) (w 0x71c0f586bf038a 0x14f451488890582 0x32bc5bc816e838b 0x5420f5c1c31dd2))) (q (q (w 0xd2433f42c18736 0xc2605a883c8597 0xc2e1eb83b51c25 0xc861ff892b0641) (w 0x313a191c16311d1 0xab43bf87e71176 0xd362a08e148667 0xd4e3548af30e39)) (q (w 0x421184210c5d 0xe2e22f87c286cb 0xe5c51789f90225 0xe7e0b387ce872b) (w 0x117c4f787a509fd 0x93410681710032 0xec62be883b0496 0xca40a980ff1791))))) (q (q (q (q (w 0xe5c21c83db00e2 0x1c649587cf0032 0x24ac05f86ff1841 0xf5c57e82c0876b) (w 0x2a7422642c19256 0x16cc41d88cb0a42 0x14146ff81e50b5e 0x11cc3b5821909fe)) (q (w 0x390c02f88d1037a 0x5c434c849507ba 0xd840d781d50312 0x117c4958afd0dfe) (w 0xca41ed839702ce 0xe6c52a81148777 0xf5a1eac45f001a 0x24ac37f83b5071a))) (q (q (w 0x134c0b389b8876b 0x1043688b5107df 0xeec49583d502a2 0xf5622f83b506c2) (w 0xd1c49e83ef0981 0xd1e22f83b51376 0x544160839b0aad 0xeec49583d5068e)) (q (w 0xb0622f83b506c2 0x209c21c8f99047d 0xed41b082c11256 0x13fa160c45f0776) (w 0x115a1a3c20d0a0a 0xca40ea439b827e 0xf5619c836a876b 0x961dd80250769)))) (q (q (q (w 0xfdc3f0834d0fa1 0x6b41b1848a869b 0xb0c09e834d01e2 0x4f63c780ef07f6) (w 0xdfc79089730f55 0x25cc4dc434d9ef6 0x2c2473d43639e42 0xfb4711836302a6)) (q (w 0x15ac09e82c30f1e 0x4f42b587e1069a 0xb1c0de89e0827b 0x117c01f8c5e8587) (w 0x17f201fc1c710c6 0x39ba1a6c0fd01fe 0x1e2c3f0436381fa 0xf741fc83f3101e))) (q (q (w 0x298428143b5883e 0x39bc00a80070cf2 0x341b1839d083a 0xd8e7378015090a) (w 0xd8a1ddc2b11189 0x284c52143639d9a 0xfbe1b18e8087db 0xb021fcc18d1531)) (q (w 0x224422643fb815e 0xa0a102c7e1040a 0x8bc1b2440182f2 0x14942268f57045f) (w 0x164c2c8883b0bfe 0x104653e88f306cb 0x47608e83650231 0xf821b2c09f07ad)))))) (q (q (q (q (w 0x400143e18002 0x105e000845c8007 0xbf2210c00110b9 0x448242fd8002) (w 0x115600085dc8847 0x15ba216c0010859 0x401744578002 0x11760008e66805f)) (q (w 0x362215c0010855 0x411b40d98002 0x8de07b85068003 0xd5a0c2c1851379) (w 0xfc73d4345868a 0x1e3c194815308d7 0xd143e844838446 0x3bc1e687e1084e))) (q (q (w 0x2143c783dd07ee 0x209c24182aa868b 0x3a041cb83d3069a 0xd405d8695068a) (w 0xd1635c8f7d001a 0xd141e6c3ef0bf9 0xd3441382aa868b 0x17f2213c3cd1d02)) (q (w 0x1122235c3ef08d6 0xec1a589491c52 0xe5c1ab8419149e 0x3c542fe846b1d02) (w 0xfbe3c783ef0266 0x293c1a5894919d1 0xe5c1a683570832 0xf347408223006a)))) (q (q (q (w 0xd61f78345084e 0x3a041a2c34d0871 0x28946224035806a 0xd5e1cb8a0b0f56) (w 0xf741e6cafb1021 0xeba1f7c0350fc6 0xfbc3f084750c46 0x19ac59785910bfe)) (q (w 0x280c1ed832906ae 0x3df4397878f1416 0xd5e01a87e3072e 0x17fc2b583cd0fc1) (w 0xd5c042811b0b22 0x1a5408187e307ba 0x35c01a8007000a 0x9bc08e4357822e))) (q (q (w 0x112c2b2880f105e 0x19ac7be872f0fda 0x1f8409e866b0112 0xd5c07887d10ad6) (w 0x47606b8f7d0e5e 0x47435c80fb1d01 0x1714106824a823b 0x113428286070a02)) (q (w 0x1f84407826f076a 0xe941f9807d0cd6 0x21405480b5083e 0x10e420c8a4f07ba) (w 0x3a041cb87e3083a 0x1cbc01a8007023a 0x1ac78f1efa 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1747451637511463003),(1,1787947744971800582),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,118210050777247),(12,1917106),(13,9150643533480057020530),(14,103375185313602399407587406),(18,1058472920454586482),(23,15975330763532491046943),(26,8855405535415891804272),(30,102816619053134),(31,8855495628299160346738),(33,127005874454574),(34,995415378846400626),(45,1085494515534733454),(47,1425454),(49,1753174),(50,16108044367),(51,116560246309013),(53,581901641568037315098830913650),(55,14161666199),(56,1053969320827338866),(59,7932942212246935855218),(63,7969952807728763314326),(65,8671005642625087955083),(69,391848905467486233),(77,128657491869793),(78,968374535333167168),(88,8080516178031087370354),(94,1013428126544494616),(95,116561924391106),(99,1080987066072424472),(100,1035928528602734689),(103,65289816399338940839149714),(106,252231818252902422),(108,33853797215873992539865145),(111,157236269932555),(112,4464580488581227995158),(113,1013410532143898771),(117,614074783593735162487037575282),(118,102814874558598),(119,977399330331181209),(128,72846451511323793389117610),(131,118211392823431),(134,9150598470542459920441),(136,35737819144217),(137,1013429227600052418),(138,9150643533480191475826),(140,2066283061724846440470),(145,463906499505610799),(146,123709487775768),(147,85222285762590),(153,873804443132616861),(157,9150449855604658192552),(160,544992184123187247),(164,1695927),(165,8523287577596651708530),(166,194621209395299),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,103367622153040725921095702),(172,9150517408498885935224),(173,14905419600110310195234),(174,873791246241448070),(175,873793445264703622),(176,873797843311214726),(179,1058472921126355058),(181,8302021228702559617179),(182,36573843362474465589395478),(183,810744151738220686),(185,157783609958441),(186,1040455772629491847),(190,15704965174),(194,842273747042017394),(201,4543799555341866680380448846839886),(202,128657894621280),(203,74961887160650264221007992),(204,1121515618656944322),(205,1277980),(206,8486434621845811880075),(207,1058448728514551943),(208,9150643509288452178040),(209,842273745968218226),(212,614088082847680094081622728819),(213,8892371076209278574706),(214,995415927595483293),(217,69823362131476081516896302),(219,15704719384),(221,66195846811884692344004763),(223,127004197232670),(226,1761395),(228,837765199746654346),(229,1053937981860438154),(230,127008090284239),(231,1053944579064422538),(232,69823841746828046554751146),(234,1058472919313989746),(236,71032915140395265203363866),(238,534855083633995103041322344586),(239,71031291804385585078034547),(245,1058448728514576526),(248,15705260215),(258,871582331471207838678326116464),(259,1121499123834839191),(260,1013431422864801934),(264,12470512453668838203410),(265,10201489432),(266,842273745229897842),(267,100617462112370),(268,102816485367922),(269,24092336154),(271,102816619585650),(272,100617327632498),(273,102816350888050),(274,837769598330101906),(275,819754100241612915),(276,131954684051553),(277,123617277192009961460531234),(278,2312442301262406305528384630046738),(279,307044495029306098179413598259),(281,102816753819818),(282,1116995523670302840),(283,58639802121810438444376198),(284,56524034390564292112203926),(286,1116998272919207993),(287,1017933926738837618),(288,123707273224246),(290,8486344547104082747565),(296,1080966727188471920),(297,1062978719843836079),(298,72846451641947976141127794),(301,581890458266291085233161035922),(303,194071923007543),(308,8671010166567827824754),(313,1085494518957334697),(316,698093680397115414),(319,95661874151462),(320,986376289995956359),(321,11437526309087280939033),(324,1121496924475826326),(326,896319142465953906),(329,1085495068377850032),(332,8892172917275381571719),(335,8080511661237051899962),(343,1017927327789998195),(345,105565599793213),(351,36573585126071831024336951),(352,1058472920454709362),(353,71031291804397131225342067),(354,1499251),(356,968361341193633916),(357,8670956121173276180594),(360,2398346976348290105366),(361,1441218405574606903),(362,1080993118353334442),(366,8080642281019676934279),(369,8855495607955443761286),(370,131955220676705),(371,15034073283),(372,98968060395688),(373,614090803705735646922770079858),(374,176476918464582),(375,71032730817071915745009831),(376,9187320822454533054599),(377,614089292400828640247793467506),(381,129205704024239),(382,220458792943692),(388,968387730009702535),(389,74961665952865759953879190),(390,1117015867252506713),(391,2765619115073187683853327991137435515696070770),(392,869293696008708231),(395,12953026656),(400,8154447287109207785622),(401,8671005642625155195053),(405,963883583378350214),(406,1035941177416278150),(407,16107651169),(408,986406528108871734),(409,554655172939062352532285947965),(410,1049459124130234482),(411,8670834484396086411328),(413,12175328519691929477130),(416,972895730905170071),(418,594277415478548640196685873264),(419,124252666609715),(422,8855423546513719083120),(424,981897982156300426),(425,1288136708026777687),(426,4746653365566915461945481910894726),(430,16644915320),(431,532372856547274895651708911754),(432,129207784546474),(433,131956093378672),(434,972895731106128019),(440,968389382498762887),(451,72544035606946512267501639),(452,12618117929805699014681),(453,9150643533478043730034),(454,118211795902578),(455,8855495628299160641650),(456,120410819158130),(458,71032693928104962286960754),(459,120410953375858),(461,1013430876934217881),(462,120410684416114),(463,127008694288498),(464,8080637785666051260531),(465,981904029939548275),(467,8670956108524597166144),(468,788217356300263559),(470,292764214429425686),(471,8338941751643963318386),(472,127247965455200005283831830),(473,12483543070),(475,914274159763382294),(476,8338914727845095194738),(477,562985691508891670),(478,842273747646120104),(480,581890458266250536891381235826),(485,8855256894083166822423),(487,6899906535768945041562),(490,183632065585222),(496,14942407690241203429452),(502,71032472508556705922474015),(504,7121294495597609738408),(505,8302030249098034733250),(508,8523220017003560591474),(509,8671010164365583343730),(511,995413729243398294),(512,93696215596118192817561625),(513,66196584740194986375766131),(514,1013393482733314071),(516,16644784248),(517,4612231005115496538168),(518,981871590655615111),(519,995413179554685074),(520,164715609117155299606560010449384571658266),(521,122115380277620310331408472),(523,1841990940500246534),(528,15090724729618878947338),(529,213311967363148),(532,123159933321309),(533,15054128499942016950360),(534,1824026575273467997),(535,128655411306610),(536,129206509101195),(540,986406526230118514),(542,68008792679818029053501463),(543,292764214899236889),(544,16376160370),(545,6936818041063652671602),(546,986407080079573106),(547,8855256894083166642233),(552,7785278187664711991434),(554,224307083640908),(555,14351814606019314769930),(557,100616656593031),(558,15052993577442018517068),(559,129208120270962),(560,68613440138143526198296711),(561,15436898419),(562,15705333875),(563,16108044512),(566,16643981371),(567,65893098771575330949005467),(568,3800322043399670800406),(569,98967590625448),(570,4766935777286371820168416515866738),(572,38386042735230309766337391595998986354),(573,1058466322848080019),(575,108202698242195238399959087),(576,463924642386927654),(578,128655881101459),(579,842266599142613106),(581,986399382491603098),(583,1013430326775996573),(588,9150666051479267565703),(589,69521167673662054769836182),(590,544971292730974230),(591,131957100642510),(592,8523238035801190350995),(593,9187564043223227007144),(599,1121499123901980838),(600,1117020816129196200),(601,1117024664621220008),(604,1080993118353318063),(605,869297544567668850),(613,13577884630814263410718),(614,15705047104),(615,69823546729544850863652978),(616,9150666051479267647654),(620,1085495067303870637),(621,131957302050988),(622,130307833176253),(623,131957301805228),(625,1121523315909517519),(626,120410416210059),(630,1117016964952383602),(634,97863179329587),(635,134705409581170),(636,127008760848519),(637,124808731189362),(639,134155586650226),(641,124258908258418),(645,71032915266509249380204658),(646,14757953769650516557876),(647,1117015867252736089),(649,1117015863091757145),(650,1013431426891710658),(651,136355885252788),(653,71031476294353117611524250),(654,963870386419859479),(655,8486470661086043594866),(662,131957033476273),(663,8043744285425212391538),(664,8265105228602035347534),(666,10589363421503380185110),(668,15705161806),(674,6936818045460558168178),(678,13577366654731688927293),(685,108505704541429080116437048),(686,8523418197380618772594),(687,1013410532143874201),(696,120410415939723),(699,2312442300355490579888528234397714),(700,130307833036989),(701,15089887040847405711394),(702,3449143),(703,3481969),(704,3514655),(706,4464404832802530803750),(707,932344090925940851),(708,3318025),(709,3449113),(710,3514649),(711,175926222970905),(712,3383583),(715,4464634536726975143992),(716,3547423),(717,945830146903646297),(718,15705260227),(719,8671005648673207345294),(720,3187015),(722,990912328437547147),(723,3800421137437027655711),(724,2908499),(725,986384536400289931),(728,3481903),(731,94012606742575),(732,932341891634372743),(733,58639839069350577686233202),(734,1400686011076018263),(738,3547447),(741,26599578134321574636347423),(745,3547457),(746,136355885252793),(747,15436562534),(748,986391134678147211),(749,711649014735487006),(751,1035908187906162790),(753,869297544567799922),(754,3383631),(755,3481935),(756,3514703),(758,65893357062023359596052636),(759,127007485976711),(760,1288158146892324919),(761,247725469846462486),(762,842272098110136459),(764,3514711),(766,1080944184179867760),(772,1116972981198831736),(773,74961887138102021258993686),(774,806210857444040729),(776,3449191),(777,990912325082046578),(780,1121523315976298665),(781,7084369466306188484638),(782,8080516178031825715357),(783,7464223873909382567510261274869794),(784,8633760804429447446559),(785,15705358563),(786,128658296512614),(787,842273747377578119),(788,1044962121035858055),(789,977398780709625990),(790,3800277004654618165270),(792,136355885326525),(794,6752183951195412414550),(795,115462613713011),(797,222109000089699),(799,12987070844371909402653),(800,9150593972441799458873),(801,102266997989527),(802,175930249584669),(806,684627416971264024),(807,1053968770467029063),(812,886437612163876186140134916160),(814,886437612163849164542370693178),(818,6973711529761297465501),(820,1085496714558021798),(822,127006882013353),(826,1062978720179241074),(827,124259646742642),(828,7158178972145177116786),(831,986406529451376754),(833,1017933926604423282),(835,1117016966630621298),(837,71031550081331611405697138),(838,8670811988389457387634),(839,98967926169768),(840,842273746773524594),(841,98967590600871),(844,1058473471284658290),(846,6899902034917157068915),(849,828762947421626482),(853,783662073317244966),(855,128657491476510),(857,124259109585010),(859,35737886253082),(861,1121520566459342962),(864,1441187618846343197),(866,819735405792378934),(868,837749804301860922),(869,1080990919330308294),(870,864771402066083904),(873,539799891397343786304192856086),(874,927821796849270862),(875,1085496716705767594),(876,72844680538322124993282214),(878,981864992377716826),(879,1008886590141939808),(880,8486470661088258408595),(881,8633918497494601515146),(882,292764765796057126),(883,157236001497113),(884,1085466478256726191),(885,1035948325181448397),(889,98967590600828),(890,391843957598208031),(891,1040449725315375251),(895,8671010165468115255410),(896,1085496717511073962),(897,29058392086),(899,1585333595798208599),(900,113812943519879),(901,355825057190371354),(902,824246703410585742),(903,8670987639222433071242),(904,69520134538887693346340978),(905,986399381619105906),(906,15034073281),(912,1058466322848276639),(916,4464503914743447609375),(918,4543735167950094162212434165039134),(920,8080646800015688802418),(927,8265105217604838694970),(928,9187518998432672481474),(933,15704998013),(935,1017933926738862194),(939,6863013045421294633075),(949,1121520564580032626),(957,103366957998188231465033759),(963,1053962174002225353),(965,36574286124867380446683161),(969,69823362217041175029825670),(971,846779544618819698),(974,56524034345510701504708722),(979,134150553231474),(980,8043645194131265224730),(982,1117016964818419826),(986,1058466873409659027),(987,581900130890490747562029564038),(988,8523413693231168536719),(989,8338910223695174844530),(990,1085496717980688557),(992,9150602976892477169778),(993,1117016964482875506),(999,1917146),(1001,71032952232058840738758770),(1009,986407080079450226),(1012,4464575972337149952047),(1016,1099002568590942322),(1021,842274297670066290),(1022,8855473083357954695207),(1026,9150449853955188408377),(1027,1099002566443196530),(1028,8523413693780991590574),(1029,72544220164525770350887084),(1030,846779546565165170),(1033,842274297670320242),(1034,16644595826),(1036,1098993770350174322),(1037,1117024664017289336),(1038,3383655),(1039,12885647424),(1041,8338874179505261527154),(1042,121508719665298),(1043,986406527370879090),(1044,842274297670189170),(1045,71032472544640484764606578),(1046,8670816494190054449266),(1049,29058670648),(1051,19260776504),(1053,3449209),(1054,932332544376094855),(1055,8080516178032161185927),(1057,1017916332539568242),(1061,8670956105778502721650),(1063,207264452149336),(1065,2892063),(1066,995348849868660758),(1067,986406525491798130),(1068,1017933924859535474),(1072,28186255416),(1073,1058472919582457970),(1074,544999332492353592),(1075,3481959),(1076,1022419930287661190),(1077,292766964282376230),(1078,1058466873409683663),(1080,127008023109834),(1081,968374537346556018),(1083,391848905467682847),(1084,131957099675745),(1085,1058472919582482546),(1086,13892804747),(1088,1099007517198532722),(1089,129758144356491),(1090,1058448728514674830),(1092,1523827),(1094,6604479370572142665775),(1095,1085494515534741673),(1099,8486488680436113793171),(1100,72544220132991775053922418),(1101,80273610948723),(1103,9150621008333282263137),(1104,108205613165563492789141574),(1106,8043600154838469697559),(1107,990912328638914707),(1108,9150422813657874776121),(1109,1044962120431952007),(1110,14362435699),(1111,1040427732599824519),(1113,12987624840459705319521),(1114,1441220604597854264),(1116,1062978716488294539),(1118,8080642274973436698738),(1119,1013416029701980302),(1120,1044962122311065775),(1121,21542199318),(1122,35738154688534),(1123,963850593868234838),(1124,12215115830),(1125,3514721),(1126,1040455770481967273),(1128,1786042),(1129,80273610948732),(1131,35737886384166),(1134,14765744323),(1135,3383607),(1136,4464634531777360658488),(1137,2629943),(1138,292764214899187734),(1141,3449175),(1142,2810143),(1144,3383639),(1145,3209985700644520189978),(1146,1292563332980850710),(1147,8486322025807343861928),(1148,8597218666330316988586),(1149,69520134534379144305754226),(1150,9150593984536427307062),(1152,932347937941610635),(1153,96768768565387),(1155,1017933924591100018),(1156,986376289995923603),(1157,842261101920067731),(1158,9150458839161258426482),(1159,972895730300936330),(1161,1053963273782313099),(1163,7932942225441410867314),(1164,23689961532),(1165,986391133402873998),(1166,986407080079843475),(1168,124255217016946),(1169,1017931725836279922),(1170,8670811988390866919538),(1172,842269348257251467),(1173,14430003350),(1174,1062978718233223343),(1175,932341340804694166),(1176,194067493543961),(1177,9150602976892342558834),(1178,35738154819622),(1179,986406526632845459),(1180,1058472920119394418),(1182,127008023109774),(1183,355825057190371350),(1184,1085494517078286505),(1187,396364600662286358),(1189,1044962120432017583),(1190,1040432130981970062),(1191,100617327722526),(1194,15436873824),(1195,15503745190),(1196,35737886253078),(1198,120410079993939),(1199,25841073643542),(1200,932353986195079307),(1201,990912328974811250),(1202,842274297670262931),(1203,770195809891303502),(1205,129206173802669),(1207,120406858686539),(1210,100617193595030),(1212,562985689629827094),(1213,1116998273120780461),(1215,1035947773276839975),(1217,1544801199621603384),(1219,113260302065807),(1220,13892771975),(1221,102816753819802),(1222,8670987648569691291822),(1223,9150449851754554531870),(1224,13872496542762679066649),(1225,1400686012351053880),(1226,9150639008432972570679),(1227,35738154819626),(1228,113810661818503),(1229,113810125045895),(1231,1042382087290659613793833115686),(1232,8265127745504016564378),(1233,292764765796057110),(1234,107214867447922),(1235,8265136746105329164440),(1236,1116976274834137143),(1237,579414578187675272741955616882),(1238,990912328639144095),(1239,13872496542762075086873),(1241,932333094467477639),(1242,129207784136843),(1243,1441283835040071792),(1244,16107962574),(1245,129207784038539),(1246,842273747041992818),(1247,16107815009),(1249,9150666030035837517881),(1250,131956429406286),(1251,986406529451647123),(1252,8634062628074900676755),(1253,118211393175753),(1254,2398346976349900914710),(1257,103915594293390),(1258,96218677321870),(1260,14698438810),(1261,10552465451750861160479),(1262,1022417731398590602),(1263,1058466323049865370),(1264,6936818044912748806259),(1265,56524071293057989585592434),(1266,116009685147786),(1267,932336942758183047),(1268,972895730905194646),(1269,8080606254972510920768),(1270,131954280882240),(1271,1058473471284396146),(1273,846779546565034098),(1274,1058469622188712090),(1275,1058470171944280203),(1276,1058469622188753101),(1277,118211594215559),(1279,6899902032168378056819),(1280,83017490432031),(1281,118211594494102),(1283,131954281717937),(1285,968389382498336903),(1287,1058448728581857422),(1290,123708884123712),(1292,986402131606552718),(1294,1785971),(1295,25841342078998),(1296,113812541137055),(1297,8670987630975357657242),(1298,8302021239695461113970),(1299,91819354742815),(1300,1917043),(1301,9187464955233519591538),(1302,1121520566325100658),(1304,869297544030929050),(1306,1053937981860438159),(1307,436899747295928380),(1308,8154429267762761384050),(1309,8080281956762583310425),(1310,8670956121169920614514),(1311,13087752307),(1312,1013412731167121555),(1314,64685132308770368613965938),(1315,1585320401323089945),(1320,1058472916428152946),(1321,8338910223695779127410),(1323,12618036865563303231567),(1324,252231819058208790),(1325,8670956105778502656114),(1326,986391685037965471),(1327,123159128227894),(1329,13208413754460270772294),(1331,9150602992287317287026),(1332,1040449725517127830),(1333,1013413832088191132),(1334,968391028141899890),(1335,986376289995956366),(1336,62569069307998211073687698),(1337,8486430102296889712670),(1338,238048629981240),(1340,4464548965583463874585),(1341,396364601467592726),(1342,1288077325875011610),(1343,1121524412870746278),(1344,74961887327292797154803776),(1345,8523220017003292156018),(1346,4766859013517517274544288597885006),(1347,1085494518957400233),(1348,23018872888),(1350,950359589014364275),(1351,66196141802114400809312278),(1352,1117016967099867250),(1353,846820507706706249576388157522),(1354,932332544376094859),(1355,1080993118353596618),(1357,70730241089747271422132338),(1359,116010826260627),(1360,1288114711418036255),(1361,127008761307271),(1362,12618009843415447429145),(1363,131956429209654),(1364,4612122915974116999197),(1366,7158129430352400441490),(1367,118761685926023),(1368,13893189767),(1372,8560329705974331457736),(1377,12483739702),(1379,12214558774),(1380,12886425664),(1381,118211594018951),(1383,981864992377716861),(1385,1121523315976626377),(1388,972895730301067417),(1389,12214755382),(1390,1085496717980950733),(1391,14631223350),(1392,3579082729848245248025),(1393,21542330410),(1394,1085496714557874315),(1396,1058466873409265803),(1397,1058466873409495179),(1398,1085494518957351078),(1399,1058470172011749515),(1400,127008761258150),(1401,157236001693727),(1404,136355885252797),(1405,1585335794821431325),(1407,37783174906860530037088278),(1410,1058472370967634059),(1411,113647623771502378138214455),(1413,1085494518957334663),(1414,846820506821127387566534443087),(1417,12483493912),(1421,8560329705972183711912),(1423,1085496717980852429),(1425,15053020595190619529226),(1426,7637740263871517638790),(1428,842273746773524627),(1430,23689961528),(1431,1288059732078313497),(1434,16107815098),(1436,8486466157489234174016),(1439,1080977170065604742),(1442,1040451924875927757),(1444,1035941176475836487),(1448,129207784562827),(1449,127007486197961),(1450,1058472920723677391),(1451,1058448728715944075),(1452,13825916982),(1453,13208413748962376736809),(1454,986403780672577695),(1456,20268277807),(1457,1013430326238896275),(1459,127006881923177),(1468,102816485294234),(1469,563003285641371677),(1470,1117015867454570701),(1471,968374537145409671),(1472,819754099772031030),(1473,1058449279075868826),(1474,1116992773347090489),(1476,1058448728716075162),(1478,1589819052812550214),(1479,8597025012095827361942),(1480,554655172828305338993608933524),(1481,1597626),(1482,1085463729074946190),(1483,8486322025257252274310),(1484,896312544523829383),(1485,120960977551507),(1486,396364600662286361),(1489,113812742463647),(1492,71032730812578762820239498),(1493,71032730812578761746538634),(1495,129206173704365),(1499,1040428282691272873),(1500,103366643761299),(1501,129207784317098),(1503,157236269932573),(1504,9150512868060786516039),(1505,67707852753721205614714937),(1506,131956429013022),(1507,13825949809),(1508,1917114),(1509,2039994),(1510,571996609764109550677930729494),(1513,864795044317855900),(1514,864795044317896860),(1515,292764215704494102),(1516,391843407305424927),(1517,873796744135131270),(1520,8486470663288824971407),(1522,15034073274),(1524,123159127662688),(1528,7637825839961623117958),(1530,103916131229862),(1531,7158124910807975280774),(1535,8523413684433464967302),(1536,127007485845639),(1538,131957301944492),(1541,1040455773166624934),(1544,1058470171944542378),(1548,12483526684),(1549,8855495625552529277082),(1550,131957301805245),(1551,127008760782983),(1553,1080987065670254726),(1555,986404327542382734),(1559,963870386017198219),(1560,58639691477383589835980938),(1561,74961333740315296645193758),(1562,8486511180284925698087),(1564,35737886384170),(1565,1916979),(1568,131955221282874),(1569,1008919579114479680),(1571,1080977173152276544),(1572,69521499588903459315114023),(1577,1080987069697146934),(1578,1085496717980573866),(1579,1008919576832778270),(1580,1080987069696950302),(1581,1080987069697228864),(1582,131956429291584),(1583,8855495625550381531290),(1586,7261716728910819167369514036420638),(1588,986391134678106271),(1589,788217906391597191),(1590,788217906391621767),(1592,13825949793),(1593,1058449279075737739),(1594,7158183480145401471146),(1595,1058472916629209118),(1596,131955221053470),(1598,864790096045736000),(1602,16711680064),(1603,123159128309824),(1604,4464634536726975152184),(1605,7084391984856363483200),(1607,986399381686542483),(1608,8523413693231168536710),(1613,101716571013289),(1616,123159128260666),(1617,6862977020473640075402),(1623,842269349196808334),(1625,119857237205085),(1626,10588822942266880737311),(1627,8264857502583775559738),(1628,1013397337601654926),(1629,1080944184179867727),(1630,986391685037899935),(1631,12885844032),(1632,15705006261),(1634,9150566928848098377817),(1635,13825065019),(1638,8634062630277010899082),(1640,15034073212),(1643,13825949774),(1645,8855301933930013384768),(1648,12987624833859279659095),(1649,1040455771018895529),(1653,113259899133976),(1654,113259899002904),(1655,1058470170803527855),(1658,65289927304997658451706002),(1660,119859653353536),(1661,96768768532615),(1662,8892141388779454971934),(1663,1085496717980590253),(1664,1058466873409249419),(1665,16644522104),(1666,8486434619096563007647),(1669,113260301656094),(1671,1008926173902381086),(1672,13893034119),(1674,14631305280),(1675,131951999180830),(1676,14631026718),(1680,981901830581215370),(1682,837756402579759239),(1683,103366643605651),(1684,1917111),(1686,1008921775722152029),(1688,128652659474566),(1689,120406858768467),(1690,129207314800782),(1692,136355549470817),(1694,990912328102273183),(1695,1035941172315086919),(1696,103916131229846),(1698,9150666051479267508390),(1699,1035951073422876774),(1701,14630977560),(1703,8707921672960638042284),(1704,58639654547857848767987850),(1707,113811198763143),(1708,1080993118353195178),(1713,8634098664021563957402),(1716,129207314800775),(1717,8043492070650799120522),(1719,927828395059961990),(1731,13825441905),(1732,124806650757288),(1743,1058466323049701515),(1751,101167351849095),(1753,238050106335263),(1755,119860592877646),(1758,1040432681274720431),(1760,14362239062),(1761,13208413754460270772262),(1762,1040437628540108969),(1763,66195846802871445708161179),(1764,15033909344),(1767,8375664084311025746090),(1772,846779546028318867),(1775,1058470170803527819),(1777,8486430115490425069607),(1781,7896044219949998620695),(1782,963870386016215063),(1785,9150620988537844391975),(1789,15705309280),(1791,15034171488),(1797,7158160953350030549130),(1805,35738154688538),(1806,1121523314097250473),(1808,463918594066341919),(1810,391848905400434713),(1813,7084391996402779259034),(1819,108202661326189092844003375),(1821,932341341542989959),(1822,126457662455905),(1823,7158178974346951868550),(1826,3210026235790281293849),(1827,74962256293718160435437736),(1829,1040455772226789511),(1834,103915324973103),(1835,842270997188452399),(1836,1117024657037074511),(1837,35738087710751),(1839,131955221332032),(1840,14631419982),(1841,71032878246906568029356166),(1845,15571148995),(1847,16107651184),(1851,1080966171660509242),(1852,8634098644228005576842),(1853,16108044400),(1856,16107913328),(1858,9150512907648506642489),(1861,1040432681274704047),(1863,614076899472173896322188918918),(1869,13825998912),(1870,931005871798895159290219675704),(1871,136355146842232),(1875,128655344189494),(1876,15704768542),(1881,15436824678),(1882,8670956114573656211590),(1883,436899197472727065),(1884,981883686357368922),(1888,9150422813660022513722),(1892,1116978477548707933),(1893,927827291655610446),(1894,16107069552),(1896,16643981427),(1899,123159933067360),(1901,3800425643785433899033),(1906,136351925076083),(1907,9150593984536695742522),(1908,1058448728514699406),(1909,8855495625552529318035),(1912,58639839069354975732777094),(1914,981886983147176070),(1919,129207784300683),(1920,1040455772025577647),(1926,1085468127255675049),(1927,614090803558139176332473483398),(1928,72544220078948580532043914),(1929,72544220132994524839559306),(1932,1013397337601589383),(1935,69520318997307479908802582),(1936,118761685377159),(1938,7932973748439779303562),(1939,571996609764109550677863374870),(1941,2398346975798534291481),(1942,391858252256043039),(1946,16712073422),(1948,1441288232415461441),(1951,2066283055127776673814),(1956,94018646433823),(1958,7158178969948368552070),(1963,1585335794821455960),(1966,873804443132747949),(1967,64684246675877799494352927),(1970,1040445325121503367),(1974,8080642294215360282803),(1976,614082944101267465319081320479),(1979,292764215704543257),(1980,391848905400533017),(1982,1581239),(1983,842270991215616031),(1986,16711942350),(1992,12618009843414642122777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577747 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e420c808510a9 0x1f63f183dd072e 0x17fc06281050899 0x2cbc2c985910b16) (w 0x41613580891e56 0x47610f80b904c5 0x19ac0548a0b05c9 0x35c0788695020a)) (q (w 0x1f8401a876900fa 0x47439787e307ba 0x1ae203ec39713f6 0x1f642b807d05ba) (w 0x17f420e834b05c9 0xe5c3f0807d069a 0x24fc3d5407d86c6 0x14541e987310626))) (q (q (w 0x107420c833907e6 0x4161cb807d0f1e 0x203c4d483b10c45 0xfcc1fa872f072a) (w 0x289405c8593075e 0x35c1a6811b0fc6 0xd43b4878f020a 0x39ea01ac08500fa)) (q (w 0x1ae405a85fd1b3e 0xd61b18397006a 0xfcc19483950c45 0xd1422283db075e) (w 0x1e3c1cb807d006a 0x3cc3cb40359d02 0x36623480d880fb 0xb0a082c1170879)))) (q (q (q (w 0x3df4747411d82d2 0xb0e54281ea827b 0x8da16ec3e51db5 0x5c0d44237800a) (w 0xb9625884d88353 0xca63b78e1b0d7d 0xd164c7872d0d79 0xaa21a6cf2d02f9)) (q (w 0xecc2628899183a 0x3dc438c42a99d52 0xe141898f2d019e 0x10741d089610552) (w 0x158c22784530ad6 0x1403180c10ace 0x13940a4834b001a 0x10d421984370072))) (q (q (w 0x272c2b880490b4a 0xd2c00885a50a2a 0x118c5a88a28819f 0xaa61a5867f10e2) (w 0x18c1b783130699 0x10741c282a90292 0x158435e43578696 0x1241ab8ea8874b)) (q (w 0xc4c24043578ae2 0x1a8435a817906de 0x2e3438343af80be 0xc4c2b0873311fa) (w 0xebc031836f07da 0xe44318b5108b2 0xe1420d841f06ae 0xaa400683a1083a))))) (q (q (q (q (w 0x13942b88049019e 0x2a9a1dac34b0292 0xebc03183b507da 0xe44318b5108b2) (w 0xe8420e838506ae 0x12406782a9001a 0xd2c0a484e50ae2 0xed41f68724876b)) (q (w 0x2d444318459075e 0x10741d0838506ae 0x12406782a900c6 0xd2c00685710072) (w 0x33e43e84e50292 0x55406787b50f6d 0x1062154cb9b019e 0x248c1dc434b872e))) (q (q (w 0xebe14386f286af 0x15840b18baf05c9 0x1b5c43888830392 0xb9619f830509a6) (w 0x99472b80d70d6d 0x1d4c7be876f043e 0x20a45138812876b 0x1d4a1dac753076a)) (q (w 0x35c3d443cd885e 0x3ac15681db0376 0x17c0e182a31712 0x3df43cd8117076a) (w 0xf341328753043e 0x234c0c5827e81d7 0x1a440d1817101e6 0x3ac35f8b5713ba)))) (q (q (q (w 0x1d4c10f87c1079a 0x3ae1328f7d0ede 0x1a4402f81711269 0x234c10a80b3141e) (w 0x1dbc10f8b5701e6 0x1afa13fc9bd1efa 0x17242c8827f023e 0xab40ed80d705b6)) (q (w 0x1dbc0de882d137a 0x35c194427f9efa 0x87c0b482c71c56 0xb6e15681171efa) (w 0xca6075823b075d 0xca412e80851189 0x1dbc10f82ad05b6 0x97216dc28f1efa))) (q (q (w 0xca610f87fb0a8a 0x17c7be8c390edd 0xca44068265035e 0x9e44de42db85b6) (w 0xca404289e3055a 0x3df43b7821f04ba 0x9fc00c427985b6 0x3ac13e82870de6)) (q (w 0x87c147827904ca 0x294c29983d884f3 0x234c73c828d100e 0x1a440d180f701e6) (w 0x1bcc13f82790d7e 0xa3c075828704fa 0x3dc715427f84ca 0x2cc2a288d3058e)))))) (q (q (q (q (q (w 0xb6e10f8f7d015a 0x1bcc16d80b104fd 0xa3c075827d050e 0x1aaa058c2790d7e) (w 0x3dc15581af0382 0xca40b888d3055a 0x2c435188130ff6 0x1dbc10f82790d7e)) (q (w 0x13cc12540b19efa 0xd42075c26d0a4a 0x158c5d784b3060a 0x12442b38975171e) (w 0x70c10a81f308c6 0x8c0c580051756 0x9e64688051003e 0x19c213fcdeb12b1))) (q (q (w 0x18c13f85430116 0xbb466b408b84ca 0x2ebc16c83391692 0x253a0dcc1b903e6) (w 0x6e4004845b0116 0x85c13280630316 0xcdc0ea8daf04c6 0x8c0c58f7d10ae)) (q (w 0x9e4028804d003e 0x7c0c580070eae 0x1b6411c80088117 0x6e60c582991e1a) (w 0x118c06b81d9129d 0x76c25c8263054e 0x8540268c9b0012 0x3df400f81b9140e)))) (q (q (q (w 0x62c04581c303e6 0x69c0b7408b9b5e 0x281a0dcc1f704c2 0x328c0dc81f71efa) (w 0x62c0458885000a 0x159c59a41b98ace 0x9c045888506ea 0x2282045c1b90316)) (q (w 0x6e6483822108b2 0x232c1e28d330899 0x7662e485d111e2 0x8866b483490551) (w 0x54211cc45f1045 0x28fc0a84279934a 0xa6638781ce84ff 0x3c040e7887b0391))) (q (q (w 0xbd40aa827f04f2 0x1e720e4c15105ee 0x1a4a0e7c1c91136 0x39ac24981b5034a) (w 0x12ca13cc2f517fe 0x39ac0b285630ace 0x3c422482ff04f2 0xc0c0aa89d911ba)) (q (w 0x5440e481cf0602 0x1e6a0e4c8d3159e 0x9e65ae86dd0a82 0x140c042820d0c59) (w 0x16041a988c71256 0xbe40aa81e50b66 0x9e402f86c502f2 0xa643ce82f9035e))))) (q (q (q (q (w 0x226c0aa815105ee 0x16720e4c1c90bbe 0x276213ccef505f6 0x2d745c9416b82d6) (w 0x9fe0a882f705f2 0x5ac36f837f12cd 0x47a13fc15104fe 0xbec698429981ae)) (q (w 0x9fe0e4815104fe 0x540a881c904f2 0x20e4c35f16fe 0x1fdc2c080df08ae) (w 0x194a000c4250de2 0x9e63a88ec10f16 0x17a16dc5a10845 0xbc30342ed9d16))) (q (q (w 0xbee4a5805e85f3 0x92217fc3e90845 0x17bc02f430182f2 0xd4609286608607) (w 0x2c6a1a9c9d91e49 0x3bc222435f88be 0x5540a987c2875f 0xdb61b68366876b)) (q (w 0xe8e1ec83a307b5 0x1a3a038c2c100e1 0x69e0fb81f9034e 0x147a1c6c38d07a5) (w 0xd4c634409f813e 0x22241dc8ef486a7 0x15a443c43cd82aa 0xc2f0833a87df)))) (q (q (q (w 0xcee2e2824a8007 0x1e41ad82fd0a19 0x113457d89af00f6 0x16344658633018a) (w 0x83412585c311be 0xfac13780191452 0x1f5c5bd87c680f3 0x17a03dc6890eba)) (q (w 0x3d7402f40c583fa 0x6d60da805e85fb 0x17a1faccaf00bd 0x387402f44239dd2) (w 0x93c10684f4884b 0x17a213c1791c6e 0x15542cb442f8932 0x10f613b840b14f2))) (q (q (w 0x17a19dc33b0bf5 0x3ac1e241eb83d6 0x3ae41d857d11d6 0x235a1c7c38f00bd) (w 0xe4451643c584ca 0x113e1c28a7a8897 0xc8a234cb9500bd 0x24c47ab41fb83f6)) (q (w 0x7ee7be81fa88d7 0x2562240ccef00bd 0x3fc0cb44838c82 0x91224cc6090382) (w 0x180438341fd83fa 0x10461368410848b 0x29f2254c3831d01 0x21da256c09911ea))))))) (q (q (q (q (q (q (w 0x2645ac44b784da 0x130665a8af2897b 0x1eb20fac1f500bd 0x130e22f82c10c86) (w 0x2bc42618b0b0655 0x117c0c681ab1e02 0x134e01785ea8987 0x21404c82c100c5)) (q (w 0x13662b387e689af 0x1cd2272c14f1815 0x1fdc18687e70822 0x734773430d902e) (w 0x255c175441187ba 0xeec40b44f1831a 0x13ce2a48ca08777 0x1c1c2a9842d0825))) (q (q (w 0x17c01786070c72 0x1b1c3a284770986 0x104e3a984e10ea2 0x12f420583b10489) (w 0x1d4c2098717100a 0x234412a80631dce 0x1d0c3a8873b09e6 0x17a122c7431cee)) (q (w 0x91426184139cb6 0xa5453e442d89e6 0x130e2e6859305a6 0x2b0c27ac26d0762) (w 0x18c21684bd0776 0x13cc468881504aa 0x13c420943bb848a 0xeec12284f30827)))) (q (q (q (w 0x8e41c285ca885b 0xf8c1b1872f1386 0x234422f83b900c6 0xeec2168e5906fa) (w 0x130c031436389e6 0x19041dc84d70762 0x1f941dd84130e4a 0x117c468824506c6)) (q (w 0x1fc05f424589e6 0x340436a819115e2 0x2dec51b8685083e 0x117c48387730dfe) (w 0x9dc32d88c5010a 0x1ec41f182b104ca 0xb6c00e407f8f5e 0x2204383838506b6))) (q (q (w 0x141428488f11196 0x22d447085c90ba2 0x761f182b108ee 0x18c00e807f1d09) (w 0x234456e82550f62 0x1cf43d1877308be 0x26d419a401d8f5e 0x8fc12b8bdb13de)) (q (w 0x1fe22f82c1004a 0x9143d0801d1371 0x9160a4801d89e6 0x3ac54785931541) (w 0x1c5c5aa80630132 0x23ca075c3490822 0x122c107826d01ae 0x83e15882b30e6a))))) (q (q (q (q (w 0x83c29e82bf0e69 0x95620f8220841f 0x3ac5aa8063041e 0x23441a48b53048a) (w 0x2bfa075cee5003a 0x2d5403187e70132 0x3ac3a187250c82 0x3ae12288d1003a)) (q (w 0x259a107c38507d9 0x218c4c6817504d2 0xd2406780eb08be 0x2b24468801d06d2) (w 0x1ca2075c567003b 0x103c08a41758566 0x91622f8433152e 0x351418781631a9d))) (q (q (w 0xd0c0c881d515e2 0x241c03f870f05c6 0x91457782eb08be 0x5ac03f890701d6) (w 0x117c08b88d1003a 0x294411c407f9112 0x3ae22f86830722 0x64616983b10b99)) (q (w 0x64211cc80512b1 0x11b41598ac304da 0x64427a82408323 0x18c25e823908da) (w 0x222403f845f0772 0x145203fc01d11a2 0x1fc1a4822116a6 0x45c468801d02d6)))) (q (q (q (w 0x1c1c3a1401d9592 0x3c0402f407f8ea2 0x11541f4842a82d7 0x55411f419186f2) (w 0x254090422182a6 0x8e621c8062812b 0x9a637b898902a9 0xac613683b110c1)) (q (w 0x10cc21a83f3099d 0xbae00e8bc885b7 0x322187c26d0d6d 0xd8e21c835b8172) (w 0xeee26c814918e1 0x22c3098d0111a5 0x396c02f856d086e 0x22241dd869b1792))) (q (q (w 0x36e3a980db11a2 0x273404280990471 0x36c40b8ac304da 0x23443a98297052a) (w 0x46206dc88901ae 0x1c2a11cc2d10522 0x6b418989630672 0xd6c6928a0307b6)) (q (w 0xe5c08b80c906c6 0x52466b84d9035b 0x1c1c4ae8a568523 0x136414ac0c91476) (w 0x18c18a870b0672 0x164447585ff0522 0x335c401811f0b26 0x5245e342918292)))))) (q (q (q (q (q (w 0x205440b82911022 0x234406d888905d6 0x95612a87068523 0x83413688f300c5) (w 0x3a7c00c8ea70772 0x174c36042978c46 0x10ec2268c190c0e 0x1f9c1a18963083e)) (q (w 0x11141ee83f701de 0x26404480630ce2 0x1cd41368239010a 0xa5c3a988170f36) (w 0xbac06d88d10522 0xfdc1cd40db9112 0x2e41a786c88473 0x2e621c867f112e))) (q (q (w 0x17fc1b583390529 0x16542c888eb0bce 0x156416b42918b26 0x1fe2e485ff00fe) (w 0x23c41b5896f14ad 0x1d24773807f0bca 0x2e40318b490e7a 0x1fe0a4874b01ae)) (q (w 0x19741bd83e10c75 0x164c4758611078e 0x159c73781210e8a 0x2d2439e853f0ea2) (w 0x35c0a480b900c6 0x11644fb42958e96 0x1d240dc865d0d92 0xc42108b228373)))) (q (q (q (w 0xdec2cc85e906d6 0x39bc0dc86170c2a 0x1b1c203808b0ace 0x2e40318b490e7a) (w 0xa0dcc14901ae 0xe1b583590062 0x25c0dc805f09a6 0x1fc14a808500c2)) (q (w 0x35c05c80631692 0x1d443638745080e 0x52439e853f0e96 0x1d4440a81ac8063) (w 0xacc45482d080ff 0xffc21b80850156 0x1fc6e4839513f2 0x1cf43a58815072e))) (q (q (w 0x36c46880310292 0x47a03fc2eb1112 0x1d243a88dc90522 0x5240318b490e7a) (w 0x39bc2a682d68157 0x16442bf85c90ace 0x2ac08f87490b2a 0xbac3a8803100fe)) (q (w 0xc6468888901b6 0xc2001c0970005 0xf32018c0db0a86 0x29e203fc0a9013e) (w 0x1fc58982790aaa 0x107c38b87510e86 0xacc46182d280ff 0xd3c165807f086e))))) (q (q (q (q (w 0x19fc1a58623010a 0x36c17583b90872 0x1c5c3a8888911a2 0xafa03fc0d70062) (w 0x2ae2058c890aaa 0x18c3a887431dce 0x2d2454483c88173 0x106420d83850692)) (q (w 0x1d2c0ba8099086e 0x35c03f80630172 0xbac3a888d101b6 0x1fe01888050e2e) (w 0x1741ee87e31219 0x20ec51e85770a4a 0xadc15d855502ee 0x3cfc08c85930566))) (q (q (w 0x1cec06d811b05a2 0x1d243a886c70e8a 0x188c03f88050e2e 0x234401888890772) (w 0x10ec33e405d85d6 0x1d0c1a18aa912c6 0x194c1ee83f701de 0x1740428089088a)) (q (w 0x222417583b90c46 0x1c5c39d88d101b6 0x3a7202ec031100a 0x164c2aa883b0ace) (w 0x2e404c8a7d05a2 0x201403f805d00c6 0xbac01880db0e2e 0x2fa018c0db0a86)))) (q (q (q (w 0xba202ec0ef13d2 0x974130821702fe 0x46c06b8a8e80ff 0xc60188ac88173) (w 0x11d206dc3a71a69 0x139208cc3971406 0x214c05c411b82aa 0x9a442a834a8173)) (q (w 0x2140e683dd019e 0x2e20bac39714d2 0x2e61a4825507c6 0x5de5ce83131e4d) (w 0x2fa0d6cd6902a9 0x6e622f80eb15ba 0x2e5a10bc3ef0fbd 0x2e2130c3771732))) (q (q (w 0x83c4ef42698132 0x3bc1a0805c841f 0xeba02ec0bf0632 0x370c3e840ef8e02) (w 0x4a213cc7cd0faa 0x31aa148c0f508f6 0xa5649b82e3016a 0x3407c834f0741)) (q (w 0x3e61cc8364801b 0xa5e2fd85c50801 0x4b627c8c1f0259 0x1e2159c32f1b91) (w 0x2c3432d42b7811a 0x15a415942bb954a 0xa562d582948567 0x16ac4848c6d05c5)))))))) (q (q (q (q (q (q (q (w 0xb460aa8f0e857f 0x17a0bfc17f00bd 0x62c02f41c38386 0x146028805e8317) (w 0x17a0c7c18f00bd 0x22ac02f41818302 0x136026805e85d7 0x15202cc1e300b1)) (q (w 0x7cc02f405583c6 0x7de0fb805e83e7 0x17a100c20100bd 0x78c0e542038406) (w 0x7e60fc805e8397 0x17a0e0c1c100bd 0x7fc02f418d831a 0x11e023805e83ff))) (q (q (w 0x17a0f7c1ef00bd 0x12c02f41ed83da 0x14e029805e8097 0x17a0c1c18300bd) (w 0x275402f431993a6 0xd060f18b1a865f 0x17a1acc1e30e21 0x24b402f43639282)) (q (w 0xdee230805e86cb 0x17a1cdc1e30e1d 0x2fdc02f43a19746 0xee634e805e875f) (w 0x17a1ddc1e317fd 0xc4402f43cd9442 0xf865db805e8623 0x17a1f4cc7500bd)))) (q (q (q (w 0x2ab402f43ed99fa 0xffe64d805e87df 0x17a207cbab00bd 0x221402f441199fe) (w 0x107e497805e8827 0x17a210cc3100bd 0x33ec02f442b9aa2 0x10d66ab805e885b)) (q (w 0x17a21dc94d00bd 0x22e402f43f187e2 0x1186460805e88ab 0x17a236c82b00bd) (w 0x373c02f44759bb2 0x9ce139805e8917 0x17a25ecdc700bd 0x391c02f44c39c76))) (q (q (w 0x134e0f18a34899f 0x17a26bc1e311f5 0x22f402f44d99e1a 0x13c6572805e89cb) (w 0x17a279ceff00bd 0x110c02f44f59252 0x13f630c805e8887 0x26aa280c1e30dc5)) (q (w 0x72402f450583c6 0x141e47c805e8393 0x17a284c1e30dc1 0x2e0c02f416f82de) (w 0x1446481805e8a1b 0x17a28acb8900bd 0x17d402f45219446 0x1526332805e8a47))))) (q (q (q (q (w 0x17a128c25100bd 0x23dc02f425384a6 0x1536447805e8a97 0x17a2a7cf6500bd) (w 0x20fc02f45518bb2 0x6ee0dd805e8aaf 0x17a2b7cdbd00bd 0x78c40445718db2)) (q (w 0xea61d4805e8ae7 0x17a2bac5b900bd 0x29c402f457793d6 0x160e374805e8b03) (w 0x17a161c2c300bd 0x249402f458b919a 0x11e60f184788b1b 0x17a2cecd0500bd))) (q (q (w 0x67402f43c18782 0x8de11b805e833b 0x17a2d0ca8300bd 0x167c02f44b98972) (w 0x146e28d805e8b3f 0x17a2d1c62700bd 0x67c02f45a59616 0x1286250805e833f)) (q (w 0x17a0d0c1a100bd 0x65c02f41d183a2 0x8d611a805e832f 0x17a0acc15900bd) (w 0x19a402f41ab8356 0x7760f181dc8b5b 0x17a2d7cf4d00bd 0x16ec02f41fd83fa)))) (q (q (q (w 0x20e041805e8b67 0x17a2dac8af00bd 0x5c02f45b9964a 0x6a60d4805e802f) (w 0x17a285c1e30a15 0x1ac02f42af855e 0x406080805e80d7 0x17a177c2ef00bd)) (q (w 0x398c02f405b80b6 0xc8e191805e8b77 0x17a199c33300bd 0x78c17243f987f2) (w 0x69e0d3805e85cb 0xd7a2dfcdc500bd 0x22c02f41e383c6 0xd7e24c805e8117))) (q (q (w 0x17a0fdc1fb00bd 0x1c8402f4295852a 0x1fe03f805e8933 0x17a130c26100bd) (w 0xafc02f45ab8b56 0xace2b582b280bf 0xafe15980310765 0xf6a1d9c99f0b99)) (q (w 0xacc2b645c7810a 0x176536805c8b97 0xa7a2ecc2b31591 0xd241cb82cb06e2) (w 0x18c39f80aa853f 0x22241368753053e 0xc844b1429f91a2 0xd2416482e51396)))))) (q (q (q (q (q (w 0x2cb412a42c9819e 0xa7c2a182c900c6 0xafc44488d10932 0x31c42ec826d0b96) (w 0x16a410842559b92 0x14940a680930756 0x18cc71b83c70786 0x170c46f88670bf2)) (q (w 0x95468140938b82 0x17e09c805e829b 0x8461c483e71305 0x84212ac49911a1) (w 0x114c1ca4211862a 0x335c1088063052a 0x17c24b8b1304aa 0x23445c988891cde))) (q (q (w 0x17e2b385d904da 0x175c02f81410bb1 0x17e68182bf029a 0xd246b48a970551) (w 0x17e5e5805e8283 0x83e53e80d7041d 0x362108c05d0ce1 0xfec23c40d987be)) (q (w 0x95622f80250582 0x7bc14acba910c5 0x6c64889e5025e 0x2944548801300d6) (w 0x1694139890d07f6 0x59a035c45f0822 0x10bc2b682d11522 0x1ae22f84f300d6)))) (q (q (q (w 0xd040b282250715 0x6e408a84a5073a 0x2694035845f01d6 0x6e6159801d18ee) (w 0x307c05f845115e1 0xe6c48684150686 0x4541ce824515d2 0x5340b380eb0372)) (q (w 0x7463b806b04aa 0x17c4d2845f0566 0x149200ec889048e 0x171441d8249068e) (w 0x27ba02fc6070c02 0x107a075c171092a 0x132430f40f581ea 0x765e5801c822b))) (q (q (w 0x15ca0a6c3fd01f1 0xff40e641b98aba 0x19c408886be844b 0x89612382250372) (w 0x2f22122c31b017d 0x3004486401d803a 0x9560c78628848f 0x1a82139c1491191)) (q (w 0xacc018801d0292 0x765e5801d04e6 0x33c21580f5075d 0xdd2018c3cd00a6) (w 0x54c27f40f586aa 0x3102139c44102aa 0x74663429f803a 0xec02c42a9853e))))) (q (q (q (q (w 0x39c53782810836 0xaa2073c135086e 0xa7c2a188110702 0xa0606486de826b) (w 0x1db43af863f0edd 0x159c00e8be4853f 0x4d6147801d826a 0xf0428a834f1131)) (q (w 0x7fc0f984bd0302 0x70c17e85e31b12 0x552147c01d0972 0x984389848100a2) (w 0x740e1819d0692 0x270c43b87be84c3 0xb3c39780350d72 0xf413042a9803a))) (q (q (w 0xda41a4848108c6 0xace4dc8261803a 0x2a3466642bf9452 0x745bc82ab0772) (w 0x86610c801c8593 0x720dec1bd0039 0x70c00e41c7838e 0xb2e33c801c8387)) (q (w 0x7207fc0ff0039 0x3c400e40fd81fa 0x3ee07d801c81e3 0x7207bc0f70039) (w 0xa7400e42a18542 0x396072801c853b 0x72079c0f30039 0xa8c00e40e981d2)))) (q (q (q (w 0xa9e153801c8547 0x72152c2a50039 0x87c00e42ab8556 0x6d60da801c843f) (w 0x720e0c1c10039 0x87400e42238446 0xa6e14d801c843b 0x72163c2c70039)) (q (w 0x290400e42cf9216 0xc6e345801c85cb 0x72190c68d0039 0x2bac00e43418d22) (w 0xd561ac801c868f 0x721acc7130039 0xdec00e436586ca 0xdee243801c86eb))) (q (q (w 0x721c5cbb90039 0x1dac00e439598be 0xeae1dc801c8737 0x721dcccbd0039) (w 0x4d465b43cd9652 0xfa61f4801c87bf 0x72215cc8b0039 0x103c00e44419462)) (q (w 0x104e209801c881f 0x721fac3f50039 0x8cc00e44519316 0x11e63e0801c8467) (w 0x721dec3bd0039 0x367c00e43cf879e 0x1266693801c890f 0x72264c8070039))))))) (q (q (q (q (q (q (w 0x204c00e44f3901a 0xfc61f8801c8a4b 0x722a1cc8f0039 0x2c1400e455d9032) (w 0x11b6236801c8b4b 0x722d4c82d0039 0x210c00e447588ea 0x122e245801c8b97)) (q (w 0x722ebc84b0039 0x12f400e45d990b2 0x135e26b801c897b 0x722eec9330039) (w 0x3bc400e44f589ea 0x17864b2801c8bbf 0x722f4c8690039 0x4cc00e44438886))) (q (q (w 0x1406280801c8267 0x72282c5050039 0x26f400e45ef9bbe 0x17b62f6801c8beb) (w 0x722fbc9e10039 0x2d5c00e450d8a1a 0x145628a801c8bfb 0x72300c9ad0039)) (q (w 0x148c00e45218a42 0x180e30e801c8a47 0x72302cd3d0039 0x94400e45498a92) (w 0x94e129801c84a3 0x72307c9f30039 0xbf400e44238846 0x77e0ef801c85fb)))) (q (q (q (w 0x72309cc730039 0x154400e403d807a 0x155e2ab801c8aa3 0x720ddc1bb0039) (w 0x81c00e44af895e 0x15c62b8801c840f 0x720d1c1a30039 0x27fc00e45458a8a)) (q (w 0x1206240801c8c2b 0x7230cc7bd0039 0x3dfc00e461d94ba 0x85610a801c8c3f) (w 0x72146c28d0039 0x330400e414b8296 0x18a6491801c8c4f 0x72316ca450039))) (q (q (w 0x163400e42c38586 0x12ee25d801c8b1b 0x722f1c5e30039 0xf0400e462f971e) (w 0x18e652d801c8783 0x720cec19d0039 0x12e400e4237846e 0x167e2cf801c8973)) (q (w 0x7228dc51b0039 0x168c00e463b94fe 0x18f6529801c8b47 0x720cfc19f0039) (w 0x245c00e4485890a 0x1286250801c8c7f 0x720d0c1a10039 0x74400e44ed89da))))) (q (q (q (q (w 0x65e0cb801c83a3 0x72321cb790039 0x8d400e44038806 0x5660ac801c846b) (w 0x72329cc690039 0x77400e46578ff6 0x16be2d7801c83bb 0x720fec1fd0039)) (q (w 0x123c00e45b38b66 0x1de03b801c891f 0x7200bc0170039 0x240400e41a98352) (w 0x6ce0d9801c8cbb 0x72157c2af0039 0xbbc00e438f871e 0x199671f801c85df))) (q (q (w 0x72178c2f10039 0x61400e40ed81da 0x96e12d801c830b 0x72334c9c70039) (w 0x16ec00e46799236 0x7ae0f5801c8b77 0x72199c3330039 0xfc00e411d823a)) (q (w 0x2c6058801c807f 0x7201ac0350039 0x1f400e43298652 0xd7e1af801c80fb) (w 0x8b200ec3530039 0xcbc0b74135826a 0x140a197c3f5045b 0xd4e2d782cb073a)))) (q (q (q (w 0x12ec23981ff0aea 0x1dba1cec1c1036a 0x15b21fac53f04da 0x188c00c82a1073a) (w 0x8a233ec2bf0566 0xdcc19e80bf063a 0x176413f80511bf6 0xacc311867d0896)) (q (w 0x2a6a114c1c1057e 0x26e218ec23f0542 0x1444cc42298452 0xdce165833d8b02) (w 0xafc15984850032 0xed2114c0cf0452 0xe5c1ab874f14ce 0x145c33b8912857f))) (q (q (w 0x1d3c3f88397057e 0xacc114849e857f 0xa1c0bf84ae8453 0xa1e100857482ff) (w 0x1af4400877b0f5d 0x18c54988fd07c6 0x1c2437580be8567 0x70c00c435780a2)) (q (w 0x145e0e18a288897 0x17ec2cc85f102f9 0x1f742d387a08aeb 0x15d415987250d62) (w 0x333418e838500c6 0x145c1658443050e 0x188c22582a10536 0xa1e11481c30382)))))) (q (q (q (q (q (w 0xace0f589870c29 0x94c15984e70979 0x984143822908c6 0x1c6453e86a48567) (w 0xc762e9859905ae 0x1ac432088770ebd 0xc743038ce10e4a 0xb340b0846d00c6)) (q (w 0x3c407e81bb0406 0xaac2a882ad01ae 0x16941e041bb8546 0xba40f983ef0302) (w 0x6ec10c82230b06 0x8a40fe82610566 0xc3c5c041bb850e 0x80410183ed18fa))) (q (q (w 0xace0dd8a288407 0xec20d84dd09d5 0x7d4283818102ba 0xba40f983ef07d2) (w 0x6410c82230b06 0x7f414381bb0566 0x158411441818452 0x118c17741818302)) (q (w 0x70c28a85f50ae2 0x67c0c582588377 0xa8c166823302c2 0x3f425e80c5077a) (w 0x136430181bb01fe 0x6ee6948f7d0386 0x18220c0c1810452 0x60450e41f58502)))) (q (q (q (w 0x88e154876883fb 0xaac0a98051065d 0xdca028c37b0c86 0x12a2114c2a30716) (w 0x26d420742338302 0x8ce119895484b3 0xa0612c83ab081d 0xa1e6b5819f0bd1)) (q (w 0x2fa014c0290825 0x8b41ec878706da 0xb1c295806f09b6 0x1eec359810b0212) (w 0xa7408184ff0a06 0xe6c02882291242 0x3c8401483d88213 0x21402e88a48053))) (q (q (w 0x172403185910242 0x1d7413682d910ee 0x70c36b87230ad2 0x21404482108217) (w 0xb642e485910242 0x18a108c76f04da 0x15a43b78211061a 0x42c06b85410e6a)) (q (w 0x1b5c0ce8a1d00a2 0x70c0ac81810466 0x8cc2b081811a32 0x84623182808217) (w 0x422b82ff0899 0x232c09080df06f2 0xb642e485d10b22 0x1ec440b876f04da))))) (q (q (q (q (w 0x1cd437887d70fee 0xf74205844c8003 0x147c01686dd0052 0x644042808f082e) (w 0x16444658121012a 0x21dc2e485d100c6 0x1f243ae826d05b2 0x1c8c3cf87d50db6)) (q (w 0x84468c80010a82 0x604119810b0ad2 0x8cc0c085611bfe 0x562000c1810f9e) (w 0x227a016cd110192 0x70c016840f000a 0x6042a387c6805b 0x40c08463005a))) (q (q (w 0x17546908100805b 0x1cc12e855d0476 0x15b4278890d1ad6 0x13cc0c28369081a) (w 0xb401e821f0bea 0x47be81810386 0xb6000818103e2 0xb42b0838304a1)) (q (w 0x9f4257402d8002 0x5fc0da81ef08e6 0x6d417885ae80e7 0x1f1c2a080b0811f) (w 0x40fe8181005a 0x15a4087851a8003 0x1b426f88a70252 0x143430a8643151a)))) (q (q (q (w 0x148428a836104a6 0x118c51480fb0386 0xb0c1d0402d8002 0xda406fc053012b) (w 0xb60168a1c8203 0x20c1e0804d03d5 0x3ce40ec8dfa8217 0x140c16583a90a1e)) (q (w 0xe74042806f0aee 0x18c0678051083e 0x3ec0858623002e 0xd7a0c0c001005a) (w 0x5c1f1850f0752 0x21419d41fd81f6 0xea433c823d0576 0x33341658385009a))) (q (q (w 0x3ec085801700c6 0x39ec2b48523041a 0x7f429c817d06fa 0x18c00c8627090a) (w 0xb407d810b002e 0x42c6fd81810002 0x606000802d01f6 0x41b4808301bd)) (q (w 0x1c1c12f8d1481bf 0x10a42cf8dff0812 0x37c12c8155009a 0x20c08580e501e6) (w 0x400b80631192 0x1eea06fc181005a 0x1c31181fd8542 0x14c07a8027083e))))))))) (q (q (q (q (q (q (q (q (w 0x6742ce83a1002e 0x4016818101be 0xb40c0809a805b 0x37c0c0819501be) (w 0x94469c8be8805b 0x42ab80310376 0x1340974031805a 0x37e44f809b8166)) (q (w 0x2cc0c58a1d0681 0x37c07b80f303ea 0x134023866481bf 0xf7a0c0c1eb0a2a) (w 0x37c0f881810b46 0xb601680010062 0x98406784850b71 0x3ec20f84350002))) (q (q (w 0x3e1401640318002 0x3d2018c03101bf 0x107c0f583a1004e 0x3d600b8053033a) (w 0x656000803101be 0xda402980950f9d 0x40ca80f70062 0x382c33c403181be)) (q (w 0x199204ac1c100e6 0x254329820709ea 0x6040f840958aae 0xc4000802d012a) (w 0x6562f0842081bf 0x13cc29781db07dd 0x654047827d143a 0x5c06f80f701e6)))) (q (q (q (w 0xb4018809502fe 0x118c15740018002 0x29ac546848e805b 0x190c2fb82ab0a42) (w 0x118c00085170592 0xe4420c402d805a 0xd5c1a940318866 0x9840288623057e)) (q (w 0x1460008031019e 0x1a1c31184870781 0xe5c1a583f3155e 0x123a047c0010062) (w 0x160c28d84b909f6 0x840f9831103b6 0x143432185a50782 0x40e181eb0a2a))) (q (q (w 0x37e0e08352812b 0x152a0cac643065d 0x10dc5358bd502c6 0x15ac0ca803b0836) (w 0xd320ddc2ab0c86 0x16ca0f8cea90c9e 0xaac1bd81530376 0xb404a862301be)) (q (w 0xe140f840df8002 0x25406f8005199a 0xb4028808f00c6 0x23e29f8766805b) (w 0x287206fc5670971 0x191439a41bb805a 0x7c638c82410cf6 0x19e068813f00cd))))) (q (q (q (q (w 0x4fe0e1802d0f9d 0x36cc09085c700c5 0x125c23e86170b32 0x34640f981711d66) (w 0x115426f8305065a 0x8412083c1033a 0x65c19181f317a6 0x13ec22c81eb054e)) (q (w 0xb425c856b0446 0x6ec000813f0556 0x2f8411c80ba83eb 0x3a12022c0451596) (w 0x346437a872913da 0x1604120804500c6 0x15ac0fa81ed17aa 0x40f584b909f6))) (q (q (w 0x8341bd8197005a 0x4fc15382ad0556 0x159c01687cf0376 0x2eec25e402d8002) (w 0xb4514804588c6 0xb209fca1d0a2e 0x7fc23741978532 0x281c16641bb8bc6)) (q (w 0x76c07681bb03db 0x11f40b881f30986 0x18447598e81092e 0x4fc01681970b26) (w 0x11640e1815904c2 0xcf417140ed8972 0x70c076838b0546 0x159c1308d19033a)))) (q (q (q (w 0xa8400c40ed8002 0x6ee076802d032f 0x5f20fac29d0031 0x16040b88ea9095a) (w 0x18c0fa82a3041a 0xb406b80fd057e 0x3b40dd8623027e 0x7b2076c0ed0f9e)) (q (w 0xe0474241bb83b6 0x1db459c865883db 0x18c18e861705ae 0x7b60f688f2840f) (w 0x47c2c885c903e2 0x70c0dd82a3041a 0x6ee23680630446 0x1a9435f84970ab5))) (q (q (w 0x1ad435e8c650c36 0x11b411180630376 0x12e4171828f08b2 0x3c407f80fd097a) (w 0x4fc01680d70002 0x147a0ddc0ed0386 0x70c28883ef050e 0x147c08141f184b2)) (q (w 0x16ec2f48037050e 0x3ce419b410384b2 0x16440b885c90826 0x8f420281211e7e) (w 0xa412083f71a32 0x15ac081840d033e 0x4fc01680d70002 0xfba014c1bb01da)))))) (q (q (q (q (q (w 0x178c6c481ff130e 0x40e0e1859f03f6 0xab4151820d03d9 0x2bcc2c885c9040e) (w 0x346411180630386 0x1164014810315be 0xb406b81bb04b2 0x42b380ed027e)) (q (w 0xb603285388053 0xb2032c3f51329 0x42b380ed0052 0x14342b382d48053) (w 0x70c0008463008a 0x42b18028805b 0x28740168a288053 0x27240268b3e805b))) (q (q (w 0x11607d85ab0256 0x19e427a804d0c99 0xe22076c085011a 0x193c0db820d0676) (w 0x434076801906ba 0x159c54880450272 0x14404a86231192 0x5c031800101f6)) (q (w 0x1672022c02d0052 0x3cc080862303fa 0xa400b819d01ea 0x207a028c045005a) (w 0x219c2e4827905b2 0x83412485c111be 0x70c10583190546 0x159c20981710846)))) (q (q (q (w 0x67c45f8cb9047a 0x11640aa83ef009a 0x2324085840f01e6 0xa400081c30106) (w 0xa60288045005a 0x158c01480450f9d 0x118c06f40298002 0xa40008369007a)) (q (w 0x199423189ba805b 0x22c0f585150bea 0x1160e180290002 0x3fc028c057075d) (w 0xa4000808b01fa 0x17b2041c045005a 0x17a40f8887303b6 0x70c27980010116))) (q (q (w 0xb412c84630b1a 0x298a04ac029008a 0x150418a87d50436 0xf40318d191d66) (w 0x9dc36940df8162 0x2142a0875d0faa 0x76c092848b00fe 0x2c406f81f1012a)) (q (w 0x118c2798563055a 0x944041825908b2 0x70c01480011efa 0x159c02280d7005a) (w 0xb60148d290002 0x1162a482c70415 0xf3203fc18b029d 0x382c2d7812f03de))))) (q (q (q (q (w 0xb4014809b0382 0x7e204ac2ab0107 0x199427a804704ae 0xa404d8083012a) (w 0x2cc1314047805a 0x25607d8a1c8107 0x25410f80830279 0x11c07b80f300fe)) (q (w 0x42b1802d0052 0xa628a80188003 0x3334000839f1371 0xb2c181842f09f6) (w 0x40e181c10a2e 0xbf4009402d8052 0x42df86430c2a 0x7ac2c389868027))) (q (q (w 0xa401686150c86 0x18840be40479452 0x114c066823d1d52 0x19fc20d80810182) (w 0x8343e7856d0062 0x25ec0148219071e 0x65401d82c70882 0x40f9818f029e)) (q (w 0xb415381db06f6 0x358c3e74031808e 0x13dc01182730076 0xba41f0858b0cda) (w 0x8641bd838f0062 0xb402381950052 0xb7c1f840298002 0x1ca41a2402d8b7e)))) (q (q (q (w 0x34b456d8063197e 0x10442b3848907b6 0xab4174811d0b5a 0x1854009807500da) (w 0x68428a850d0c86 0x145c00080290a9a 0x11e13684c08063 0x16ba018c0311451)) (q (w 0x8c1b1406d890a 0x15e4275407f80b6 0xb2c03f84428103 0x112c0e080010536) (w 0x5b2041c0290062 0x125411e851d0a1e 0xe1441282931722 0x106c4d080630182))) (q (q (w 0x1f3c09d84e5083a 0x19d40c782cb0076 0x8d40f082c703e6 0xaac0ca82e90b06) (w 0x15341bd82a70c86 0xc42b485670106 0x65c014c0010052 0xccc16940318386)) (q (w 0x17242ff829f0e0e 0x1c8a041ca7d0b22 0x20c204409b8a82 0x3fc0aa84808107) (w 0x153c50e834901fa 0x33601880290002 0x3fc07e82d10001 0x14f46c38ecc81bf))))))) (q (q (q (q (q (q (w 0x3d60df86be81db 0x40651480cd01d9 0x8c081c4e905d5 0x1440c7810b83f2) (w 0xa407e80ff097a 0x33400080310202 0x57c1014051943a 0x3f407f84bd02c2)) (q (w 0x336000854f01ae 0xa8a028c0511451 0x178c17e802d05d2 0x1f3a016c0010b7e) (w 0x41c7802901be 0x29640be40df80a2 0x40611e851d1d52 0x15b4080806701a5))) (q (q (w 0x3c8418382a3041a 0xa2c29684b303b6 0x281c33684911b12 0xfbc0fc801f0046) (w 0x37c003818f085e 0xe3c018802d0052 0xfba033c00100a2 0x4528845f1776)) (q (w 0xd140418ade81bf 0xab4031819b0852 0x243411486f701d2 0x153c0ac887d019a) (w 0x19c2b3802d01ae 0xa401880510002 0x37c25e87ce8107 0x336014803100a2)))) (q (q (q (w 0x3146b7862702dd 0x19c06f854d019a 0xa401880510002 0x42c1f740518106) (w 0x1440008007031e 0xa6014803100ce 0x133c2688ce305d9 0x27d450e4031831a)) (q (w 0xec1b2856d09be 0x122c4ba8daf17b6 0x281c15381db1b12 0x70c0e88f7d03e6) (w 0x63401884650826 0x26e2028c0010052 0x16040288d6f0116 0x70c20981d1043a))) (q (q (w 0xa4018818d08ca 0x2be43d340518002 0x85431681cf060e 0x114423981a70296) (w 0xda429283410c1e 0x87c0e481b5007a 0x34a2033c1c1031a 0xa4018805108be)) (q (w 0x12640b040318002 0x11cc317802717ea 0x1194543848d02d6 0x6340e181b50382) (w 0x14600080290062 0x3142b7848b15d9 0x63402881f30ae2 0x14600080290062))))) (q (q (q (q (w 0x73c14681030859 0x7440e080670b42 0x87c0d5834108f2 0xa40c6803100a2) (w 0x161c02b40298002 0x190c15583ab032a 0x159416640318a2e 0x3f407f85f702be)) (q (w 0x145c0148a1d01e2 0x3fc0b040518062 0xc40288a1d01fa 0x281c0ed85f68063) (w 0x8c21285650416 0xc40c781f903e6 0xc600080290a2e 0x4018838f0909))) (q (q (w 0x15e79a802880a3 0x26e2028c0510b5d 0x11cc2128051064e 0x40148563036a) (w 0x66451c836680a3 0xffc27b853b0c56 0x136c27e84250956 0xa9c2b282c7008a)) (q (w 0xb2c02580330076 0x11600081950556 0xf4c05f84fb15a5 0x19e0cc8001071a) (w 0x122418f86bb017d 0x451c836700ce 0x2f1428e85f280cf 0x2ae4365853701a6)))) (q (q (q (w 0x26841828c530656 0x3043e7820d1ac6 0x7840f9817100ce 0x1140a182cd17aa) (w 0xb2c025803b0066 0xe3c01485650ac6 0x65415382ab06f6 0xce018800100a2)) (q (w 0x7cc21281db1b11 0xcc0c78023183e 0xa402882a7032a 0x17a408440338002) (w 0xb2c15182cd01e2 0xa42b2822d006e 0x7d201dc0010a9e 0x1160008031071e))) (q (q (w 0xec022847517e1 0x4018838f0a9e 0x7e2019c0510066 0xb2c17480370306) (w 0xee00082cd0546 0xe3c313803300ad 0xa42b080010062 0x14341e78bd48063)) (q (w 0x3cd2019cf7d0a2a 0x21425082630b02 0x173c2bf84cb12b2 0x1194230849505b2) (w 0x5fc02185f50066 0x69c03981f304ca 0x63401484af04fa 0xbea019c0310002)))))) (q (q (q (q (q (w 0x12842ed80230c76 0x35c01b86b7024e 0x69c13280430066 0x63401484af04fa) (w 0x128a019c0010062 0x1cc0f98033018a 0x5fc257827d034e 0x40148031031a)) (q (w 0x37ec02989be8053 0x60c0ff856b03ee 0x40e181b508e6 0x4c01640318052) (w 0x6a425d40138062 0xa4000801302d2 0xdd4013866c8027 0x1b4026842f025e))) (q (q (w 0x40e181b508e6 0xc6415340278052 0x161465f402d80a6 0x8340f981710063) (w 0x145446482ad03b6 0x5c0d981a10bee 0x40148013004e 0x148c16840139452)) (q (w 0x9c2da801306f6 0x189a009c0290002 0x4c0b481a9071e 0x57a009c0290002) (w 0x3dc00081b50b6a 0x16d2013c02901e6 0x6a41c782d1032e 0x4c07b80f3004e)))) (q (q (q (w 0x3cd4009c0290002 0x6cc0da8027005a 0xb60008029002e 0x14c12a8485075d) (w 0x26e400080290382 0x4c2b184730956 0x6d4000802d071e 0x4016838f0c4e)) (q (w 0xaac29181528067 0xcc2da864306f6 0xde01680290002 0xcc2da81610075) (w 0x39407b80f3004e 0x4c0168565006e 0x15a4009c0290002 0xab41068030805b))) (q (q (w 0x5a42fb85151192 0x6d406281f302e2 0x8d451480170366 0x5c0d981b508d2) (w 0x6cc0138561005a 0x4c01480170002 0xc14040807c805b 0x1fc029832b0b5e)) (q (w 0x16c253820106c6 0x1ac00b81b508e6 0x401685610ad2 0xdea018c0130052) (w 0xc42da83b501e6 0x158400080290a46 0x1ac3138013005a 0x4c01685610ad2))))) (q (q (q (q (w 0x1ee2009c0290002 0x10ec0c0805308ca 0x5c0d981b5004e 0x4009818d0052) (w 0x168c11b8792804f 0xf41fc834106d2 0x5c009818d004e 0x2d82000c0010052)) (q (w 0xc0440140138b62 0x388440140178e6a 0x370429e87350d7e 0xf22013c001038a) (w 0x35a42ed4029884e 0xd3c0e384c4805b 0xce1be83508063 0x71476884b70f89))) (q (q (w 0x15a465f40378a7a 0x158401b403b81da 0x9c07a80ed0076 0xf9c1378992806f) (w 0x454262403b8506 0x9b413381af03a6 0x1dbc16b82d903ce 0x2e418b40438de2)) (q (w 0x172402185651da2 0x16542c8857f0b62 0x3b3423b800115e6 0x2645148a1d0692) (w 0xdc0e2853d0f8a 0x9a47684043804e 0x159c2b080630fce 0x10c29e8a1d038a)))) (q (q (q (w 0x35a43044037806e 0x28a2021c0cf0172 0x2b6c01380f5006e 0xa9c0f08c04804f) (w 0xd1c07f81c70062 0xde0b883c48063 0x55a022c53d19a1 0xa025c12111da)) (q (w 0x2a02001c061062a 0xb14013404d9efa 0x1460a88614804f 0x4ac094801f00b1) (w 0x194c72a82a4803f 0x89c0b481ca80a7 0x4ba02bc5010c2a 0x402c8051015e))) (q (q (w 0x46a02dc02703be 0x142024c93d0092 0x26e40248061915a 0x1d40294049804e) (w 0x14f450e86370ede 0x26e402480270002 0x119425f86148093 0x279c02783770926)) (q (w 0x9c0248007064e 0x71403040499372 0x28747758a2880c3 0x18402484631372) (w 0x20f403786368093 0x2544dc80270092 0x5244dc4049804e 0x76479c40498092)))))))) (q (q (q (q (q (q (q (w 0x19e02c812e80c3 0x14601381df00a1 0x342030c08d00c1 0xb342b08b7d08a2) (w 0x25ac08781450892 0xe641c980690252 0x11ec1a487b50a86 0x1140288a1d13be)) (q (w 0x9c4cd80270092 0x112024ca29008a 0xa2022c0490292 0x2540224029862a) (w 0xe430a4045804e 0x12638a80448073 0x100a034c3490cd1 0x28741a4829105c2))) (q (q (w 0x1247be81c500a2 0x9c4cd8027008a 0x4dc61740458092 0x1267be8a950cba) (w 0x9c04a80451451 0x1ae09b89b2808b 0x18d201cc03900ad 0x2dc48e85670062)) (q (w 0x9c1df811300b6 0x309a018c04513ea 0x164104405780b2 0x402880570c02) (w 0x9c018800d008a 0xaac705806680af 0xc400680570cca 0x3650e80270002)))) (q (q (q (w 0xc633281510555 0x114013834916c5 0x15e0068a1d00a2 0x2b40de8d4114d5) (w 0x177c01882ab01c6 0x3402b84310cca 0x365148045004e 0x84c39a8ae30b1d)) (q (w 0x429e876f0a7a 0x340038615035e 0xe8c4fa81128063 0x4bc022800103ba) (w 0x2d9c69f4057804e 0x23c441d83c30a4e 0x21942e485cd09de 0x1dbc13b83e705b2))) (q (q (w 0x14f47688dc10426 0x20f4003800500ae 0x2cc09780210046 0x11400680310ac6) (w 0xe2002ca29004e 0xb9409480a100a2 0x1142af81390256 0x160028001004e)) (q (w 0x254002856b0089 0x18a405d4005804e 0x251a006c45f0582 0x117c63b83bb0626) (w 0x8603180050002 0x352006c0250019 0x1c643b2808902f2 0x68a011c6550d4a))))) (q (q (q (q (w 0x48408f808501ae 0x45433a4027800a 0x6bc0e982310afe 0x287c4628595028e) (w 0x11dc002812112be 0x9ac38f40318002 0xc422340398cb6 0x147463b8c5b1ebe)) (q (w 0x14642b08005001a 0x1467af8c5a808b 0x1db457983b10b25 0x15e0028c770e32) (w 0xc1c00484a70fa5 0x117c30c86870036 0x840288009889e 0x31dc022823d0a1e))) (q (q (w 0x14006851d00c6 0x31dc4ac8056808b 0x158c11e8051800a 0x34031851d008a) (w 0x312446b4045800a 0xb642e4859113b6 0x4022802318b2 0xd2011c005006a)) (q (w 0x257a02bc0051886 0x2f0a02cc0011892 0x2b1a02dc44506fa 0x16c6a588a504d6) (w 0xd40028059010a 0x1a8202cc039000a 0x16402dc64904d6 0x8e022802300ae)))) (q (q (q (w 0x1c6432a80891e3d 0x2aa432340578d4a 0x111421c83dd01e2 0x22433086711a96) (w 0x229202cc085000a 0x16439a83310a82 0x1ad202cc959000a 0x402c86a10246)) (q (w 0x1642b08b8480b3 0x402280570046 0x1a8423886b48047 0x16600089590c92) (w 0x413580290ccd 0x19e30888eb0afa 0x1c9432882dd0e55 0x4842c9806700db))) (q (q (w 0x147402c803900b6 0x402b802300c6 0x41478f4023808a 0xe600086a50e32) (w 0x37b439a83310135 0xe40028959020a 0x346202bc0450046 0x2394042851d0232)) (q (w 0x192435086b502f2 0xe4000800500ae 0x2e1202bc0450046 0x11401c80570ac6) (w 0x315425140238046 0x61c1218af905aa 0x2a7c292832904b6 0x24e426485cb0d66)))))) (q (q (q (q (q (w 0xe6002821f08be 0x1b34022c28d07b5 0x1d7431c8397013a 0xb743ad85410a12) (w 0x1d940008005007a 0x2c4352875f0caa 0x15e0118039000a 0x61202cc837004d)) (q (w 0x5c416681e5035e 0x1494194816502c6 0x16e000800506aa 0x16c402d826500b1) (w 0xe402cc0270b2a 0x3241ad804480cf 0x158468c86bd072e 0x1401e837d0d72))) (q (q (w 0x1ae2022c6b10072 0xf941be843d074a 0x1ab2037c005007a 0x14058806f008a) (w 0x15c03386b10c92 0x15e50a80458046 0x159c35c83810079 0xe402b8059000a)) (q (w 0x1334011c023008a 0x15e61d8bd6808b 0x3dda02cc23d12b1 0x5f400c81b7041a) (w 0x3aa2022c0450046 0x1492022c0450046 0xb640f4826502e2 0x16442e480050002)))) (q (q (q (w 0x19e01385950b62 0x8e0118d290089 0x18cc12680eb0a4d 0x3e442fd88f10b8a) (w 0xf9422f8f270626 0x336c215812a808b 0x194c70581a280df 0x1ce002821f01f6)) (q (w 0x121c05a827f0039 0x3ec1cb80770872 0xa9472a82aa803b 0xdf46ff40758002) (w 0x8c00e803500fb 0x8c00e8e61000a 0x392c239407f800a 0xd0c0de827f017e))) (q (q (w 0xe541cd85d90d06 0x1422f803f1836 0x20e3fe88e48103 0xdf43308f790e49) (w 0x3ec0318075041a 0x19ac1e580828117 0x3a6c000808b0e5e 0x163a041c02300c6)) (q (w 0x1c7c298808d03b2 0x20404187a10cb6 0x1fc0318e9b01f6 0x12ac3e940838046) (w 0x6f44058473060a 0xfc14a845f0736 0x1f4740408b88be 0x1e84298819280fb))))) (q (q (q (q (w 0x15b403f808300fa 0x23402b407d893e 0x20e2b0807c80ff 0x184c10682ad1399) (w 0x94042890d0bfa 0x25600283fb0582 0x23842c2822f14f1 0x126c27d82a48137)) (q (w 0x5c5ad8134813b 0x181c2ff85c5103a 0x32cc0cd844d0572 0x422c809d01ca) (w 0x1bc43fb88c9000a 0x17c4594017855a 0x214043809b002e 0x1fdc3eb851311ca))) (q (q (w 0x3acc4648005102e 0x5e6a5800112fe 0x102c53c85551911 0x5c2a087d5198a) (w 0x232400e80951a96 0x1400e8dff000a 0x209c15683b8802f 0x8347928085139a)) (q (w 0x1400c87cf00e2 0xee44138a9a80bf 0x17c464408781f6 0x3a6c041823d002e) (w 0x18c4300405f8046 0x1f3c7b687f1010e 0x188c043c0190c4e 0x8c02f8005002e)))) (q (q (q (w 0x5e041823d1d36 0x6244868eb50bdd 0x2fc2528af103c6 0x407d868315ba) (w 0x17e002845f09da 0xba425382f30fa5 0x13b402f87bb0432 0x256002845f0c32)) (q (w 0x19ba030c0fb00c1 0x18603086710156 0x1f7420083150125 0x433087a10fca) (w 0x3a6c030809b800a 0x12d42878063047a 0x1f40418017012a 0x1cd2030c4070046))) (q (q (w 0x19443928733087a 0x143c0318e9b00c2 0x36da030c083002e 0x17e41e38d3f062a) (w 0x352c046824d0b86 0x8f4000897f1d66 0x5c04a850f00c6 0x184011807d0106)) (q (w 0x3342030c0231192 0x37ec1ae81b7087a 0x20c74d80630a1e 0x14a00bc01700c2) (w 0x3ec000824b041a 0xf2c0468cea80a7 0x25fc7128d4a80c3 0x20e2b1801680fb))))))) (q (q (q (w 0x18479c88e300a5 0x18c011823d1d36 0x8c0418005003a 0x235a029c0170ace) (w 0x40b3806192fe 0x8f400b8e9b000a 0x8c46480530106 0xee400985c080a7)) (q (w 0x391404682ad0496 0xb6c1a54013836e 0x30ec009409d800a 0x18c041823d1d36) (w 0x5f4000802300a6 0x21402b401380a6 0x4c05e83310872 0x14c00b8e9b000a))) (w 0x9c02301f6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1589294),(1,55497419014481076904617820850793701399),(2,1589363),(4,2765620475870267196930156536334494964851662870),(6,71032915266495503874064498),(7,98967590600843),(9,8080601752473536217240),(12,1917106),(13,9150643533480057020530),(14,1058466323385016434),(15,7600779221730224848943),(16,4766938249840981901139870193745942),(17,927848188752412824),(18,1058472920454586482),(19,157243183390751),(20,7261949482789720653150694150627350),(22,71032472508595742880907294),(23,15975330763532491046943),(24,4766938243793622374144308559470614),(25,968357490352316440),(26,131955824672880),(27,101716033282095),(28,129208120000695),(29,4464634531226933575705),(30,12281856078),(31,1080993118688469106),(33,5030619479720404627394461725614102),(34,39050757912416294774398501925100396566),(35,4464503914743111925791),(36,7896138814784097435787),(37,36573806509518714615095318),(38,9150621011631817146432),(40,41210834807576188339034109295018311702),(41,8670897562832241868952),(42,711647365468045359),(43,1053878050623791126),(44,74960485185570012727074838),(45,11142869355100378693815),(46,64987400675173820775186546),(47,614091105937190564324697358495),(48,8486484158685081174063),(49,1753174),(50,9150639008433979203639),(51,106664909348895),(52,1058466323385409683),(53,932351236409335943),(54,569520124632472783495075643423),(55,72542633447265416302870592),(56,127008022642802),(57,986394983304257674),(58,106664574533697),(59,968361341395034226),(60,579392512081387005329606385686),(61,8265123235304231878744),(62,569518311243743361550374068271),(63,1053890145923031065),(64,75264487766638967433740442),(67,614088989984892780655200690290),(69,616566683784306420668788490354),(71,128655746375744),(73,28409287425890310251487321304264585782441577734191),(74,5030634339837465080436520499200159),(77,22655840269254058571034545282057880528418939273271),(78,8523409192380924444826),(79,8486470661086244921458),(88,12281938034),(92,581898014790249665552722419734),(99,1080987066072424472),(103,14698537099),(106,252231818252902422),(108,33853797202363193859080249),(109,8670956116774222708800),(112,4464580488581227995158),(114,10671595675),(115,8302021234748061622319),(119,4888642612495138298544929037795442),(120,14698127515),(121,10671579283),(123,10671579275),(124,986407080079597715),(125,14698143899),(126,14698111123),(127,14698111115),(130,8301854571868054609943),(131,118211392823431),(136,35737819144217),(150,1040455769475244167),(153,106665581207709),(158,74960558977053760920043654),(160,1080993118353580239),(166,1121516718168154259),(167,873790146729820294),(168,873792345753075846),(170,124804368777350),(173,14905419600110310195234),(174,873791246241448070),(175,873793445264703622),(176,873797843311214726),(179,1058472921126355058),(185,157783609958441),(186,571996912770751109220832911391),(187,4685796203914545921958981098741782),(190,15704965174),(194,100616723734642),(200,123323420671536547930841167),(204,1121515618656944322),(205,1277980),(209,100615649935474),(214,8670992152169318334602),(219,15704719384),(220,69823399115041719041540143),(222,15772000427),(230,127008090284239),(234,1058472919313989746),(258,871582331471207838678326116464),(263,86446867058562753167286303),(266,100614911615090),(267,128657894416490),(268,12148170866),(271,12282388594),(272,66196621597631243743182962),(274,5050891984594816096091733179686959),(277,123617277192009961460531234),(286,1116998272919207993),(287,1017933926738837618),(288,123707273224246),(290,8523350638987960705218),(291,614088082589457193449242574962),(303,194071923007543),(319,986382336437338246),(324,1121496924475826326),(326,109413688991858),(331,103669853607938883508887577),(337,12617924778),(341,11946770586),(344,8522940760285249986582),(347,579392512081387022923537293337),(351,614088989984910800002317992050),(352,1058472920454709362),(357,873796743262683250),(359,87971601784979),(360,74962256293700565766062214),(369,8855495607955443761286),(370,123705729687699),(371,15034073283),(372,98968060395688),(380,13023851711738962788383),(388,968387730009702535),(389,74961665952865759953879190),(397,8670843511388966535282),(400,1058446528081911922),(408,986406528108871734),(410,1049459124130234482),(416,100616455241842),(428,120410080436338),(430,16644915320),(440,968389382498762887),(451,72544035606946512267501639),(459,120410953375858),(463,127008694288498),(467,8670956108524597166144),(470,292764214429425686),(473,794794079433583558814008270886),(474,74960558963535814675447922),(475,914274159763382294),(477,8523413684433464639535),(490,183632065585222),(512,93696215596118192817561625),(516,16644784248),(517,4612231005115496538168),(518,981871590655615111),(523,1841990940500246534),(532,123159933321309),(536,129206509101195),(540,986406526230118514),(543,292764214899236889),(557,100616656593031),(558,15052993577442018517068),(559,129208120270962),(563,16108044512),(565,37782510941183409656160281),(575,108202698242195238399959087),(577,614085966415816467801318875158),(578,15705063571),(579,129207314825355),(590,544971292730974230),(596,16107913313),(600,1117020816129196200),(608,391843957598109727),(612,134155586691186),(614,15705047104),(617,1053936882281472047),(619,8486326515110568149039),(625,1121523315909517519),(630,136354609651826),(633,103366375325810),(636,127008760848519),(637,124808731189362),(639,134155586650226),(640,1053940179675463727),(641,124258908258418),(642,70729318477786623937232943),(645,71032915266509249379713071),(647,1117015867252736089),(654,963870386419859479),(666,10589363421503380185110),(668,15705161806),(674,846777345394131058),(686,134154512949362),(697,8523413693780991590447),(701,15089887040847405711394),(702,3449143),(708,3318025),(712,3383583),(715,4464634536726975143992),(716,3547423),(717,945830146903646297),(722,129208053096587),(724,1058449278807416946),(728,3481903),(731,94012606742575),(734,1400686011076018263),(738,3547447),(741,124257230577778),(747,1058466321237434482),(749,711649014735487006),(750,1117016964683849842),(754,3383631),(755,3481935),(759,129207784521867),(762,100616723710066),(766,129204562944139),(770,120960977551519),(773,74961887138102021258993686),(774,806210857444040729),(775,103366375194738),(776,3449191),(780,132506923581613),(782,120409141166239),(783,97860897333279),(785,15705358563),(786,128658296512614),(787,1917109),(788,124259243548786),(796,1058466321237368946),(798,1017933376915955826),(799,968374535870046322),(802,175930249584669),(809,120408470012063),(811,101167351783538),(814,113810192195723),(828,120407194779790),(844,1058473471284658290),(855,128657491476510),(857,124259109585010),(859,35737886253082),(882,292764765796057126),(883,157236001497113),(890,391843957598208031),(897,29058392086),(899,1585333595798208599),(902,824246703410585742),(906,15034073281),(928,9187518998432672481474),(982,1117016964818419826),(989,8338910223695174844530),(999,1917146),(1012,4464575972337149952047),(1022,8855473083357954695207),(1037,1117024664017289336),(1049,29058670648),(1053,3449209),(1054,932332544376094855),(1063,207264452149336),(1067,986406525491798130),(1077,292766964282376230),(1078,1058466873409683663),(1094,6604479370572142665775),(1106,8043600154838469697559),(1122,35738154688534),(1124,12215115830),(1125,3514721),(1129,80273610948732),(1131,35737886384166),(1138,292764214899187734),(1141,3449175),(1144,3383639),(1158,9150458839161258426482),(1159,972895730300936330),(1164,23689961532),(1178,35738154819622),(1194,15436873824),(1199,25841073643542),(1212,562985689629827094),(1215,1035947773276839975),(1223,9150449851754554531870),(1224,13872496542762679066649),(1227,35738154819626),(1233,292764765796057110),(1235,8265136746105329164440),(1241,932333094467477639),(1243,1441283835040071792),(1244,16107962574),(1249,9150666030035837517881),(1250,131956429406286),(1262,1022417731398590602),(1271,1058473471284396146),(1280,83017490432031),(1285,968389382498336903),(1290,123708884123712),(1292,986402131606552718),(1298,8302021239695461113970),(1301,9187464955233519591538),(1315,1585320401323089945),(1327,123159128227894),(1332,1040449725517127830),(1337,8486430102296889712670),(1338,238048629981240),(1342,1288077325875011610),(1354,932332544376094859),(1361,127008761307271),(1363,131956429209654),(1364,4612122915974116999197),(1368,13893189767),(1379,12214558774),(1388,972895730301067417),(1391,14631223350),(1392,3579082729848245248025),(1404,136355885252797),(1411,113647623771502378138214455),(1423,1085496717980852429),(1442,1040451924875927757),(1448,129207784562827),(1503,157236269932573),(1504,9150512868060786516039),(1510,571996609764109550677930729494),(1515,292764215704494102),(1516,391843407305424927),(1530,103916131229862),(1536,127007485845639),(1544,1058470171944542378),(1551,127008760782983),(1553,1080987065670254726),(1561,74961333740315296645193758),(1562,8486511180284925698087),(1571,1080977173152276544),(1577,1080987069697146934),(1579,1008919576832778270),(1580,1080987069696950302),(1581,1080987069697228864),(1582,131956429291584),(1595,1058472916629209118),(1596,131955221053470),(1602,16711680064),(1603,123159128309824),(1628,1013397337601654926),(1629,1080944184179867727),(1640,15034073212),(1645,8855301933930013384768),(1648,12987624833859279659095),(1654,113259899002904),(1658,65289927304997658451706002),(1660,119859653353536),(1669,113260301656094),(1671,1008926173902381086),(1674,14631305280),(1675,131951999180830),(1676,14631026718),(1684,1917111),(1688,128652659474566),(1690,129207314800782),(1698,9150666051479267508390),(1699,1035951073422876774),(1701,14630977560),(1708,1080993118353195178),(1713,8634098664021563957402),(1716,129207314800775),(1732,124806650757288),(1777,8486430115490425069607),(1785,9150620988537844391975),(1789,15705309280),(1791,15034171488),(1805,35738154688538),(1822,126457662455905),(1834,103915324973103),(1839,131955221332032),(1840,14631419982),(1852,8634098644228005576842),(1856,16107913328),(1858,9150512907648506642489),(1869,13825998912),(1876,15704768542),(1881,15436824678),(1883,436899197472727065),(1884,981883686357368922),(1892,1116978477548707933),(1893,927827291655610446),(1899,123159933067360),(1901,3800425643785433899033),(1928,72544220078948580532043914),(1929,72544220132994524839559306),(1932,1013397337601589383),(1956,94018646433823),(1963,1585335794821455960),(1967,64684246675877799494352927),(1982,1581239),(1992,12618009843414642122777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577747 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4e00980530f9d 0x134c30289a70255 0x187419081d70082 0x407d80730ca6) (w 0x14009821f0046 0x1061be8ed6802f 0x14058803d006a 0x232c020820480a7)) (q (w 0x39413282d90ba2 0xf410f81a304ba 0x5c02980050162 0x1060118e9b0026) (w 0xab407b85b70be9 0x104059854513ba 0x3a6c01180530c7a 0x5c00080050026))) (q (q (w 0x1065548ed6802f 0xa340cd890f07ba 0xd040d184d701ca 0x45c00080b71866) (w 0x1cc00280b1043e 0x994020819a80a7 0x27740d1825d01ca 0x1cc029850f0c7a)) (q (w 0x87c2fe80390ac2 0x243a020c0050162 0xa3426487ad0a66 0x974079814f1cf2) (w 0x18fc05b85010682 0x14e002821f0002 0x34a2041ce550c1d 0x5c74d80230082)))) (q (q (q (w 0xdc12e40178026 0x405b80378682 0xda020c005043e 0x1cc020863d13ba) (w 0x14000821f0bfa 0x21ac0b88bf4806f 0x75c15680e7059a 0x87c329861d035e)) (q (w 0x17d2020c001000a 0x1ce00080050106 0x3cc4ee8e790681 0x10431e807301ee) (w 0x8c002803700a6 0x4e00b80131d36 0x1d741d38535041d 0x1c643af8eb707ca))) (q (q (w 0x147403186a50caa 0x140098369007a 0xe5c5008a68802f 0x2a8c1654023800a) (w 0x1d74235876e806f 0x1a9432a87190ebe 0x14e17c8f568083 0x1984331864b0cbe)) (q (w 0x138c00082250222 0xf740028741168a 0x14c39a4073839a 0x1b0c39387230e4a) (w 0xda401e800100e6 0x143a08b4509c6 0x1ac2029c1cd07ba 0x19243508d0f15c2))))) (q (q (q (q (w 0x2d141ee804100a6 0xf42718741039a 0x106002801306d2 0x6da029c45f0281) (w 0x14029807380ae 0x141b4803d154e 0x192402b86a08107 0x147404184cc80af)) (q (w 0x14c1b4803d0082 0x19ea041c0050026 0x1cc120873512f2 0x15c0028369007a) (w 0x14740298083099a 0x4c1b4803d0082 0xeb46a54057800a 0x1c8c75b87248107))) (q (q (w 0x59c00b80830ca2 0x15c28e806318ee 0x4c1b4803d0082 0x158402b87cf000a) (w 0x1061cb8370802f 0x141a483591e25 0x286202bc013019e 0xb2c0cc832510ae)) (q (w 0xe5c314823f19ea 0x33c0028369007a 0x1334039817c8107 0x15c31180830a3a) (w 0x140098369007a 0x345402bc561002e 0x352c4bf843e80e7 0xda401e8adf0002)))) (q (q (q (w 0x2246a54083800a 0x20a055c8a5158e 0x5c039801300ae 0x1d9a00bc0571a32) (w 0x150429f875d01b6 0x15e009876f000a 0xf400b823d0045 0x15c002801306d2)) (q (w 0xf400b823d1ebe 0x15c002801306d2 0x428587ce8047 0x1ce0028369007a) (w 0x4c1b4803d00b1 0x1acc1224083800a 0xf400082cb0776 0xba2056c00506d2))) (q (q (w 0x1a640ea8219034a 0x2b400383270f76 0x1cc28e8082800f 0xda401e80170046) (w 0x8e02b80050026 0xda401e805900ad 0x1660098017000a 0x140118c771d51)) (q (w 0x414185886c8047 0xda401e8331072e 0x5c02c80ab010a 0x140098369007a) (w 0x188c15f87ce80b3 0x5c011805900e7 0x140098369007a 0xf400b823d1ebe)))))) (q (q (q (q (q (w 0x15c002801306d2 0x1a450585da802f 0x3aa468c80cf072e 0x5e447280850a3a) (w 0x5c32486a10d6a 0xf400080570046 0x5e002801306d2 0x1dbc68a8053011d)) (q (w 0x13fc29489ee8047 0x2f5c472820d02e2 0x352c046800508be 0x14031856100a6) (w 0x16403f81b680b3 0x6e403185610046 0xf400b88c90002 0x8e002801306d2))) (q (q (w 0x117c5a884ed048d 0x30041da4059800a 0x1f3c3138485019e 0x4c00b802300b2) (w 0x1406d4023800a 0xd64027815480ff 0x33c1a481411a6a 0x9ac46b4083800a)) (q (w 0x8c0008d4b12fe 0x141b4803d1192 0x317400980170106 0x6da047c5610ac6) (w 0x214055c17d17ae 0x1414280883d041a 0xda401e80fb019e 0x23c64280050002)))) (q (q (q (w 0x23c3e78013002e 0x33c18482ca811f 0x143e7801901f6 0x1dbc03f8cf8815b) (w 0x1dc54a890c80ff 0x3cc4864077800a 0x2394042807701ee 0x740838d4b12fe)) (q (w 0x8c04780170002 0x15c0028369007a 0x54460840af8026 0x34d41ac804f02aa) (w 0x1f4027c0050692 0x405780630862 0xda401e8023002e 0x232402b80050026))) (q (q (w 0x4c1b4803d002e 0x2340554017800a 0x6415f820d00c6 0xf404787cf036e) (w 0x15c002801306d2 0x5f401180170c46 0x4c1b4803d002e 0xcc32d4013800a)) (q (w 0x8e063865a802f 0x1422f817718ed 0x143c40d802318a6 0x342b580630a3a) (w 0x3df400285650ad2 0x2244af400d8026 0xd2019c00102f2 0x14009856918ae))))) (q (q (q (q (w 0x15c019801680af 0x15a401a800d1a8e 0x3df462980050026 0x3e4200bc0130ad2) (w 0x1b9c2c988eb070e 0xcc01487dc8067 0x164c2be88eb0c22 0x18c4e280010dce)) (q (w 0x1b438f40238046 0x158462c80230053 0x3df400b851d00c6 0x2642011c00d0026) (w 0x20ec2ff87070aa6 0x164440187dd1002 0xce3738edb0b26 0x1c0c2a986070e0d))) (q (q (w 0x1ebc3d087b10076 0xce00080331bc6 0x19bc333804b0cc1 0x4c7be80330cb6) (w 0x1ac414b8f908067 0x192453986b50d7a 0x1a82019c0010066 0x8c28780330052)) (q (w 0x3df400b80630a3a 0x4c2b5800d0026 0x5e6f1895e801b 0x4a011c6251005) (w 0x18340db40298aca 0x5f4019c35d0032 0x4c7be8029001a 0x15e2b38c788077)))) (q (q (q (w 0x36006803b1d51 0xfc27680370f75 0x4285845f00a6 0x142b285691efa) (w 0x4c2b28033006f 0x3401b8ea9001a 0x3df401b817d0026 0xb8a01bc00d0026)) (q (w 0x33c1a480690082 0x224070403b800a 0x352c24b826f07d6 0x255401d8eb30812) (w 0x15a401a80370052 0x1cc0028013001a 0xdc0098f7d000a 0x2e461a403b8052))) (q (q (w 0xd6402140419be6 0x1302021c0050692 0x19843f2806984de 0x3400080410086) (w 0x3df428e8063006e 0x1a2020c0290026 0x1042048d4b12fe 0x3df403180370002)) (q (w 0xcc014803b0026 0xd640d640338052 0x33c2b383490282 0x15ac0194037800a) (w 0xd6401640338026 0x3464016c0cf0692 0x3400280331d52 0x147405c87248067))))))) (q (q (q (q (q (q (w 0x1c8c198803700c6 0x34002817d0a82 0x1cd401487330d42 0x360098f7d0066) (w 0x37fc137808d0089 0x18c33c84091a96 0xb440128c1f09f2 0x15a422f803f09da)) (q (w 0x149a019c013000a 0x125c13783eb109e 0x10246a584291bfe 0x742b48e811d66) (w 0xcc00980050266 0x100201bc00d0052 0x3b2418a826f0126 0xee00280011d96))) (q (q (w 0x23c42008bc1078d 0x291c30385ff0b8a 0x40468e3d0076 0x18c01984b50266) (w 0xa401b850f0026 0xee676800d080e 0x19843f2826f0135 0x3401984b50076)) (q (w 0xa401b850f00c6 0x124027403b880e 0x3400980fb0076 0x16f4200403b806e) (w 0x10246a584291bfe 0xdc031803b1d66 0x3409980010066 0x1a6a019c0290026)))) (q (q (q (w 0x37ec1ae87f700f2 0x4cc0388085036e 0x14fc0148005001a 0xde0098033042e) (w 0xd743fb82b70d35 0x14fc03181b70fce 0xdc311403b842e 0xcc01d80ad010e)) (q (w 0x340998f7d0052 0x4c2b58013000a 0x4c7be800d1192 0x9424382ca801b) (w 0x1422f8397047e 0x1ac461a895e8027 0x5e1be80168053 0x435c87fd17b1))) (q (q (w 0x53424382208067 0x140068a2b072e 0x1db40258764806f 0x1274400403b8eb2) (w 0x3641e340418132 0x5e418a847f01aa 0x23ac30883790082 0x26400081210b26)) (q (w 0x155453a404180c6 0x102c22685970c0e 0x1794001811e8087 0x11630385ff0b32) (w 0x105c2bd81b1132d 0xb6401889b68093 0x19143f34069988e 0x16442e480690ebe))))) (q (q (q (q (w 0x314c0cd809914fa 0x31dc04080d701e2 0xdc0318519000a 0x8ac22e844c80d3) (w 0x5c014406d8ab2 0x18c00080990066 0x3164034803718a6 0x33c78840178ada)) (q (w 0x1400b834906b2 0x260048020802f 0x31dc3af876d07c6 0x10a010c063000a) (w 0x1b4462402987c6 0xde40b985910bfe 0x1bb43d788170242 0xf1a019c0990fe6))) (q (q (w 0x2f3441983130bf6 0xcc04c826d07c6 0x1422f85610002 0x31dc04c80210906) (w 0x15840098063000a 0x2463b4021802e 0x17ba004c063000a 0x8452f4033869e)) (q (w 0x10e47a480ee8043 0x1404f890d0152 0x42d28561001a 0x3a1401487ae806f) (w 0x255401d80410f62 0x12201dc0630132 0x64413a82710456 0x24404b80450052)))) (q (q (q (w 0x1c7c39587350096 0x1c9c38c87250e66 0xdc031803b0d86 0x42708407096a) (w 0xde00b85610042 0x10e455480f10ce5 0x27c48680a90b36 0x1afc0148063072e)) (q (w 0x1a944c786b10d7a 0x1401085a5006e 0x8600b8561001a 0x33c1ac8ab11219) (w 0x5c2b080210692 0x29c1714017800a 0x1410f800d0512 0x12c427540218ada))) (q (q (w 0x10542ae8af9060e 0x13542d484c503b6 0x9ec0d18d89037a 0x195c053845b0bba) (w 0x842b0890d0072 0x1400b85d70c72 0xdf47304017801a 0x866ff8005006a)) (q (w 0x264000897f12bd 0x9431482e2806f 0x75201dc00508be 0x187c0b882cb064e) (w 0x22c000800512be 0x264002803f0076 0xfc01d806318ee 0x5c68a8adf000a)))))) (q (q (q (q (q (w 0x13ec18d84c68083 0xf641eb833f064a 0x187c4af808500ba 0x25fc000800d000a) (w 0x8400683fd0002 0x8662e8041002e 0x84031803715bd 0x5c68c8041002e)) (q (w 0xde00b8d148043 0x17bc18983b71cc1 0x9401d80850776 0x117c00082c10a16) (w 0xac4204403b800a 0xec0318099000a 0x840028c77006e 0xde00b8adf002e))) (q (q (w 0x127404c860b0001 0x125c1d9403b8132 0x1ff426080628083 0x1ae401a872f1386) (w 0x3aca01ac001000a 0x9b416c897f0082 0x345400280010812 0x8401b803515be)) (q (w 0x19c62d4021802e 0x3164002803d06d2 0x14010803d06d2 0x398201ac5610043) (w 0x93c2e085e706d6 0x83425389ef02e2 0x6c2818339001e 0x243418983d10bde)))) (q (q (q (w 0x9431480850776 0x117c30c80010582 0xf8c004400f800a 0x8400b8dff0812) (w 0x18c04c8063006a 0xd40108017001e 0x1a004c01715be 0x242b98b1f16a2)) (q (w 0x14000845f0c32 0x182003c021002e 0x4004c40904da 0x5c68a8adf001f) (w 0x5c68c8035000e 0x614206804c800f 0x36240de82d90bea 0x994142827b0b96))) (q (q (w 0x16442d885c900b6 0x5c00680270b2a 0x8400280390ac2 0x1e00b8d19000e) (w 0x14c72f40178ac6 0x6e00280070ace 0x14413680311385 0x3562010c0170132)) (q (w 0x5c40d78d4502c6 0x19ec15e8935132e 0x6c01087350482 0x117c00980630ace) (w 0x5c00380050002 0x34d450a80068027 0x243200dc005074e 0xfdc1cb80f9090e))))) (q (q (q (q (w 0x860068005144a 0x231470d85eb0005 0x1c7c33d82bd005e 0x1c9c39a82410e56) (w 0x101c000803b0d86 0x9fc0aa8c108007 0xd2406783591ad2 0x6c01080630006)) (q (w 0x1c25a80050026 0x4e68a8003802e 0x4c0028167001d 0x3e00380170006) (w 0x7a42c4817b0055 0xad413a85b102b6 0x386c35b85950572 0x1b0c00680c3177e))) (q (q (w 0x439587330e4e 0x1c8c120867b01ba 0xc0b38013001e 0xe0038005002e) (w 0x1c02b80050059 0xe0018d190006 0xab404288c51cbd 0x6bc0b884f30682)) (q (w 0x16542d881e703d2 0x1401e8369004e 0x1c2b38d170002 0xe0028003007a) (w 0xc003c56108cd 0x9b410689a2801f 0x358a009c35d0032 0x1244246831307aa)))) (q (q (q (w 0x15f42f3824f02e2 0x83409085930b2a 0x34c429c80ff066a 0xafc04280a902ea) (w 0x64002800d00e2 0x1941ae4017890a 0x83400b80630dea 0x3c00180191bf6)) (q (w 0xc3e7800302fa 0x6e04c8012802f 0xafc031817d099a 0x5c0018623000a) (w 0xc3e74017801e 0x2144d14017802e 0x86350800500e2 0x5c441d8b070921))) (q (q (w 0xc9c16c86e50b9a 0x18c68580cf0bb6 0x8610686a10042 0x83401087e90d69) (w 0x1a840008019090a 0x1af44c786a50006 0x3c00b86b10d5e 0xc694400f8006)) (q (w 0x3fc698400f801e 0x34002809d144a 0x18a00bc7cf090a 0x3c2b180170036) (w 0x5e00184cd02fa 0x18a007c563001d 0x3c1ae82bf008e 0x5c311802302f2)))))))) (q (q (q (q (q (w 0x43e7817d099a 0xc7548003000a 0x202001c0031a52 0xb8a007c56101f6) (w 0x117c00682cf025a 0x37fa00bc005007e 0x1584007801b8952 0x28441e400f8006)) (q (w 0x3ec0678d310043 0x3c00340258f9e 0x25405282c0800f 0x3400280590ada) (w 0xdfc29c400f8006 0x3c2428dfb004a 0x1e001800d000e 0x3e06780210a09))) (q (q (w 0x1400080fb1372 0x3ec0074021801a 0x3e00680050002 0x9600282cb00e9) (w 0x26e404183831bfd 0x26e40418e810006 0x26cc01240278006 0x9600680e50262)) (q (w 0x9c01080270f9d 0x2464340218006 0x1584000801d1192 0x1c0108003000a) (w 0x121c27d8032803b 0x246467040278bfa 0x321c0cd8955057a 0x7466880630ac2)))) (q (q (q (w 0x7c0988021000e 0x1400080fb004e 0x345200ec003001a 0x158400e88c90012) (w 0x1c00080210006 0x14e41bf8dfa800f 0x7603f8007800e 0x2c7c07b80f302a9)) (q (w 0x294083805d00ee 0x9e0028561001a 0x1504383825f0e69 0xf8c012807b0852) (w 0x742b084091bfe 0x9c218804f00c6 0x7600180070042 0x1c00e800f0f9d))) (q (q (w 0x336c78c40078006 0x3e09c82e500de 0x158c00b805f02cd 0x5e0068139000a) (w 0x7a00ec563000d 0x4e400080fb0b4a 0xc0038017001a 0x7c0048ade803f)) (q (w 0x74000800d001e 0x159c0018007002e 0x4c0be4009800e 0x4e407d8129010a) (w 0x1c007801d0012 0x1c1cf800d0006 0x4e0038567000a 0x640be888d06b9))))) (q (q (q (q (w 0x400785630046 0x240038003001a 0x2600385670026 0xaac15180e50599) (w 0xb2c0a8815f02c2 0x1400489b30cba 0xc003813905ca 0xa43d94007801a)) (q (w 0x321c2a087c70faa 0x1c340658ad90162 0x4f410a828d1972 0x3dc07d80f304ca) (w 0x68c12e828906d2 0x1c10f80a3007a 0xe00680050006 0xb2c32940078e2a))) (q (q (w 0x284167800502a2 0xc09b80fb0252 0x3f46114009801a 0x1541658d350a02) (w 0x1c06780050002 0x6c23380071ad2 0x3ae2000c0030ad2 0x58446980090a82)) (q (w 0xb3c32e815f02ba 0x1c000813700d6 0xc2b58003001a 0x2001c00b0003) (w 0x44000400585ea 0x2600a8000800f 0x1dca005c2f70001 0x400180091976)))) (q (w 0xb9c0004003800e 0xdba000c0030ace 0x58001000a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h59 h61 h95 h126 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4156,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1215,Z2266,Z3760⟩,⟨(R Z510 u66 66),Z1426,(R (R Z2620 u55 55) u59 59),Z3947⟩,⟨Z665,(R u98 Z1731 98),(R (R Z2961 u123 123) u125 125),Z4023⟩,⟨Z949,(R u40 (R u8 Z2021 8) 40),Z3337,Z4087⟩⟩,⟨⟨(R u65 Z126 65),Z1277,Z2330,Z3813⟩,⟨Z543,Z1490,(R Z2673 u36 36),Z3964⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),Z1781,(R (R Z3092 u59 59) u64 64),Z4039⟩,⟨(R u82 Z997 82),Z2114,Z3493,Z4105⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1331 82),(R Z2376 u126 126),Z3875⟩,⟨Z564,Z1528,(R (R Z2747 u119 119) u125 125),Z3982⟩,⟨(R Z825 u72 72),Z1882,(R u63 (R u61 Z3127 61) 63),Z4055⟩,⟨Z1063,Z2174,Z3577,Z4121⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1392 u95 95) u123 123),Z2537,Z3931⟩,⟨Z634,(R u128 Z1648 128),Z2859,Z4004⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),(R u128 (R u127 Z3295 127) 128),Z4071⟩,⟨(R u82 Z1120 82),Z2226,Z3665,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4160,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1233 u72 72),(R u61 Z2282 61),Z3765⟩,⟨Z518,Z1430,Z2636,Z3951⟩,⟨Z705,(R u98 Z1737 98),Z2977,Z4027⟩,⟨Z953,Z2089,Z3357,Z4093⟩⟩,⟨⟨(R u65 Z130 65),Z1286,Z2339,Z3829⟩,⟨Z547,(R Z1498 u125 125),Z2681,Z3968⟩,⟨(R (R Z773 u95 95) u111 111),Z1792,(R u128 Z3108 128),Z4043⟩,⟨(R u82 Z1009 82),(R u34 Z2122 34),Z3517,Z4109⟩⟩,⟨⟨Z341,(R (R Z1363 u31 31) u59 59),(R Z2381 u126 126),Z3919⟩,⟨Z607,Z1538,Z2753,Z3986⟩,⟨(R u18 (R u1 Z836 1) 18),Z1892,(R u63 (R u61 Z3137 61) 63),Z4059⟩,⟨Z1070,(R (R Z2196 u47 47) u59 59),Z3614,Z4125⟩⟩,⟨⟨(R u65 Z441 65),Z1399,(R u34 (R u18 Z2557 18) 34),Z3935⟩,⟨Z650,(R Z1653 u95 95),(R u128 Z2903 128),Z4011⟩,⟨(R u82 Z910 82),Z1958,(R u128 (R u127 Z3299 127) 128),Z4075⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2235,Z3686,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4164 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1260,Z2309,Z3787⟩,⟨Z525,(R u61 Z1454 61),(R (R Z2645 u119 119) u123 123),Z3955⟩,⟨Z716,(R u98 (R Z1745 u66 66) 98),Z2995,Z4031⟩,⟨Z963,Z2096,Z3460,Z4097⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1299 18),Z2345,Z3854⟩,⟨Z554,Z1504,Z2697,Z3972⟩,⟨Z804,(R u98 Z1827 98),Z3112,Z4047⟩,⟨Z1026,(R u98 Z2148 98),Z3540,(R Z4113 u126 126)⟩⟩,⟨⟨Z345,Z1369,Z2474,Z3923⟩,⟨(R Z615 u68 68),(R (R (R Z1627 u16 16) u24 24) u31 31),Z2778,Z3991⟩,⟨(R u82 (R u65 Z862 65) 82),Z1900,(R u61 Z3182 61),Z4063⟩,⟨Z1076,Z2211,Z3618,Z4129⟩⟩,⟨⟨(R u65 Z449 65),Z1407,(R u98 (R u82 Z2583 82) 98),(R Z3939 u126 126)⟩,⟨Z654,(R u34 (R u1 Z1668 1) 34),(R u61 Z2919 61),(R Z4015 u126 126)⟩,⟨Z917,(R (R Z2006 u104 104) u111 111),Z3318,Z4079⟩,⟨(R Z1176 u95 95),Z2253,Z3704,Z4148⟩⟩⟩,⟨⟨⟨Z88,Z1268,(R (R Z2325 u111 111) u125 125),Z3793⟩,⟨Z531,(R u61 Z1467 61),Z2656,Z3959⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z1777,Z3071,Z4035⟩,⟨Z969,Z2103,Z3467,(R Z4101 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1323 82),Z2362,Z3864⟩,⟨Z558,Z1514,Z2732,Z3977⟩,⟨Z810,Z1852,(R u128 Z3116 128),Z4051⟩,⟨Z1053,(R u98 Z2158 98),Z3559,Z4117⟩⟩,⟨⟨(R Z349 u72 72),(R Z1388 u95 95),Z2488,Z3927⟩,⟨Z620,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2795,Z3996⟩,⟨(R u18 Z891 18),(R u40 (R u34 Z1906 34) 40),(R u61 Z3187 61),Z4067⟩,⟨(R u82 Z1109 82),(R (R Z2221 u111 111) u123 123),Z3637,Z4133⟩⟩,⟨⟨Z471,Z1421,Z2604,Z3943⟩,⟨Z659,(R u98 (R u65 Z1694 65) 98),Z2948,Z4019⟩,⟨Z935,(R u40 Z2013 40),Z3327,Z4083⟩,⟨(R (R Z1181 u95 95) u119 119),Z2257,Z3722,(R Z4152 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4157 u126 126),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1217,Z2270,Z3762⟩,⟨(R Z511 u66 66),Z1427,Z2623,Z3948⟩,⟨Z666,(R u98 Z1732 98),(R (R Z2964 u123 123) u125 125),Z4024⟩,⟨Z950,(R u40 (R u8 Z2031 8) 40),Z3339,Z4090⟩⟩,⟨⟨(R u65 Z127 65),Z1280,Z2331,Z3823⟩,⟨Z544,(R (R Z1495 u95 95) u125 125),Z2678,Z3965⟩,⟨Z751,Z1789,(R (R Z3093 u59 59) u64 64),Z4040⟩,⟨(R u82 Z998 82),Z2115,Z3495,Z4106⟩⟩,⟨⟨Z244,(R u82 Z1332 82),(R Z2378 u126 126),Z3878⟩,⟨Z565,Z1529,(R (R Z2748 u119 119) u125 125),Z3983⟩,⟨(R Z827 u72 72),Z1886,(R u63 (R u61 Z3128 61) 63),Z4056⟩,⟨Z1064,(R (R Z2191 u47 47) u59 59),Z3578,Z4122⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1393 u95 95) u123 123),Z2538,Z3932⟩,⟨Z645,(R u128 Z1650 128),(R (R (R Z2881 u24 24) u55 55) u64 64),Z4006⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),(R u128 (R u127 Z3296 127) 128),Z4072⟩,⟨Z1129,Z2229,Z3670,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4161 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1234 u72 72),(R u61 Z2286 61),Z3773⟩,⟨Z519,Z1442,(R (R Z2641 u119 119) u123 123),Z3952⟩,⟨Z707,(R u98 Z1739 98),Z2978,Z4028⟩,⟨Z960,Z2091,Z3434,Z4094⟩⟩,⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z1288,Z2341,Z3830⟩,⟨Z548,(R (R Z1499 u95 95) u125 125),Z2682,Z3969⟩,⟨(R (R Z774 u95 95) u111 111),Z1794,(R u128 Z3109 128),Z4044⟩,⟨(R u82 Z1011 82),(R u34 Z2125 34),Z3521,Z4110⟩⟩,⟨⟨Z342,(R (R Z1364 u31 31) u59 59),Z2435,Z3920⟩,⟨Z610,Z1540,Z2755,Z3987⟩,⟨(R u18 (R u1 Z838 1) 18),Z1893,(R u63 (R u61 Z3138 61) 63),Z4060⟩,⟨Z1072,Z2198,Z3615,Z4126⟩⟩,⟨⟨(R u65 Z443 65),Z1400,(R u34 (R u18 Z2560 18) 34),Z3936⟩,⟨Z651,Z1659,(R (R Z2908 u104 104) u119 119),Z4012⟩,⟨(R u82 Z912 82),(R (R (R Z1984 u7 7) u47 47) u55 55),(R u128 (R u127 Z3300 127) 128),Z4076⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2242,Z3688,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4165,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1262,Z2311,Z3789⟩,⟨Z528,(R u61 Z1456 61),(R (R Z2646 u119 119) u123 123),Z3956⟩,⟨Z718,Z1746,Z3001,Z4032⟩,⟨Z964,Z2097,Z3463,Z4098⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1316 82),Z2356,Z3858⟩,⟨Z555,Z1510,Z2699,Z3974⟩,⟨Z806,(R u98 Z1828 98),Z3113,Z4048⟩,⟨Z1048,(R u98 Z2151 98),Z3542,Z4114⟩⟩,⟨⟨Z346,Z1370,(R u128 Z2477 128),Z3924⟩,⟨(R Z616 u68 68),(R (R (R Z1628 u24 24) u31 31) u64 64),Z2782,Z3992⟩,⟨(R u82 (R u65 Z864 65) 82),Z1901,(R u61 Z3183 61),(R Z4064 u126 126)⟩,⟨(R u18 Z1081 18),(R (R Z2217 u111 111) u123 123),Z3619,Z4130⟩⟩,⟨⟨(R u65 Z450 65),Z1411,(R u98 (R u82 Z2586 82) 98),Z3940⟩,⟨Z656,(R u34 (R u1 Z1669 1) 34),Z2922,(R Z4016 u126 126)⟩,⟨Z922,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3319,Z4080⟩,⟨(R (R Z1177 u95 95) u119 119),Z2254,Z3716,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1271,(R (R Z2326 u111 111) u125 125),Z3794⟩,⟨Z539,Z1478,Z2665,(R Z3960 u126 126)⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),Z1778,Z3085,Z4036⟩,⟨Z970,Z2106,Z3488,(R Z4102 u126 126)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1325 82),Z2364,Z3866⟩,⟨Z559,Z1515,Z2733,Z3978⟩,⟨Z813,Z1877,(R Z3121 u123 123),Z4052⟩,⟨Z1057,(R u98 Z2160 98),Z3561,Z4118⟩⟩,⟨⟨Z352,(R (R Z1389 u95 95) u123 123),Z2511,Z3928⟩,⟨Z621,(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z2801 u126 126),Z3997⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u34 Z1916 34) 40),Z3195,Z4068⟩,⟨(R u82 Z1113 82),(R (R Z2222 u111 111) u123 123),Z3639,Z4134⟩⟩,⟨⟨Z472,Z1423,(R (R Z2615 u55 55) u59 59),Z3944⟩,⟨Z660,(R u98 (R u65 Z1695 65) 98),Z2958,Z4020⟩,⟨Z936,(R u40 Z2014 40),Z3328,Z4084⟩,⟨Z1210,Z2258,Z3724,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4158,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1231 u72 72),Z2275,Z3763⟩,⟨Z512,Z1428,Z2624,Z3949⟩,⟨Z690,(R u98 Z1735 98),Z2965,Z4025⟩,⟨Z951,Z2064,Z3341,Z4091⟩⟩,⟨⟨(R u65 Z128 65),Z1282,Z2332,Z3826⟩,⟨Z545,(R (R Z1496 u95 95) u125 125),Z2679,Z3966⟩,⟨Z752,Z1790,(R (R Z3094 u59 59) u64 64),Z4041⟩,⟨(R u82 Z1000 82),Z2116,Z3496,Z4107⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),(R u82 Z1334 82),(R Z2379 u126 126),Z3881⟩,⟨(R Z588 u16 16),Z1532,(R (R Z2750 u119 119) u125 125),Z3984⟩,⟨(R Z829 u72 72),Z1887,(R u63 (R u61 Z3135 61) 63),Z4057⟩,⟨Z1065,(R (R Z2193 u47 47) u59 59),Z3579,(R Z4123 u126 126)⟩⟩,⟨⟨(R u1 Z426 1),Z1394,Z2539,Z3933⟩,⟨Z647,(R u128 Z1651 128),(R u128 Z2896 128),Z4008⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),(R u128 (R u127 Z3297 127) 128),Z4073⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2230,Z3680,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4162,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1235,(R u61 Z2295 61),Z3774⟩,⟨Z522,Z1446,(R (R Z2642 u119 119) u123 123),Z3953⟩,⟨Z709,(R u98 Z1740 98),Z2990,Z4029⟩,⟨Z961,Z2093,Z3437,Z4095⟩⟩,⟨⟨Z194,(R u18 Z1293 18),Z2343,Z3847⟩,⟨Z550,Z1500,Z2694,Z3970⟩,⟨(R (R Z775 u95 95) u111 111),Z1795,(R u128 Z3110 128),Z4045⟩,⟨(R Z1021 u68 68),(R u34 Z2126 34),Z3536,Z4111⟩⟩,⟨⟨Z343,(R (R Z1366 u31 31) u59 59),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3921⟩,⟨(R Z612 u68 68),(R Z1552 u126 126),Z2767,Z3988⟩,⟨(R u18 (R u1 Z840 1) 18),Z1894,(R u63 (R u61 Z3139 61) 63),Z4061⟩,⟨Z1074,Z2200,Z3616,Z4127⟩⟩,⟨⟨(R u65 Z446 65),Z1401,(R u34 (R u18 Z2561 18) 34),Z3937⟩,⟨Z652,(R u34 (R u1 Z1663 1) 34),Z2912,Z4013⟩,⟨(R u82 Z914 82),Z1997,(R u128 (R Z3316 u126 126) 128),Z4077⟩,⟨Z1161,Z2250,Z3697,Z4145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4166 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1264,Z2320,Z3791⟩,⟨Z529,(R u61 Z1457 61),Z2647,Z3957⟩,⟨Z721,Z1763,(R Z3016 u126 126),(R Z4033 u126 126)⟩,⟨Z966,Z2100,Z3464,Z4099⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1319 82),Z2357,Z3860⟩,⟨Z556,Z1512,Z2700,Z3975⟩,⟨Z807,(R u98 Z1839 98),(R u128 Z3114 128),(R Z4049 u126 126)⟩,⟨Z1051,(R u98 Z2154 98),Z3543,Z4115⟩⟩,⟨⟨(R Z347 u72 72),Z1375,(R u128 Z2480 128),Z3925⟩,⟨(R Z617 u68 68),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2783,Z3994⟩,⟨(R u82 (R u65 Z866 65) 82),Z1903,(R u61 Z3184 61),Z4065⟩,⟨(R u82 Z1103 82),(R Z2218 u111 111),Z3620,Z4131⟩⟩,⟨⟨(R u65 Z452 65),Z1412,(R u98 (R u82 Z2587 82) 98),Z3941⟩,⟨Z657,(R u98 (R u65 Z1689 65) 98),Z2932,Z4017⟩,⟨Z924,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3321,Z4081⟩,⟨(R (R Z1179 u95 95) u119 119),Z2255,Z3719,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1273,(R (R Z2328 u111 111) u125 125),Z3799⟩,⟨Z541,Z1479,(R Z2670 u36 36),Z3962⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1779,Z3086,Z4037⟩,⟨(R u18 Z972 18),Z2109,Z3489,Z4103⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1328 82),Z2368,Z3868⟩,⟨Z560,Z1516,Z2736,Z3979⟩,⟨Z815,Z1880,(R u63 (R u61 Z3125 61) 63),Z4053⟩,⟨Z1058,(R u98 Z2161 98),Z3572,Z4119⟩⟩,⟨⟨Z406,(R (R Z1390 u95 95) u123 123),Z2513,Z3929⟩,⟨Z622,(R u128 Z1645 128),(R Z2804 u126 126),Z3998⟩,⟨(R u82 Z901 82),(R u40 (R u34 Z1917 34) 40),Z3196,Z4069⟩,⟨(R u82 Z1115 82),Z2223,Z3641,Z4135⟩⟩,⟨⟨Z497,Z1424,(R (R Z2616 u55 55) u59 59),Z3945⟩,⟨Z663,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R Z2959 u123 123) u125 125),Z4021⟩,⟨Z940,(R u40 Z2019 40),Z3333,Z4085⟩,⟨Z1212,Z2259,Z3756,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4159,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1232 u72 72),Z2276,Z3764⟩,⟨Z515,Z1429,Z2630,Z3950⟩,⟨(R Z694 u16 16),(R u98 Z1736 98),Z2966,Z4026⟩,⟨Z952,Z2076,Z3352,Z4092⟩⟩,⟨⟨(R u65 Z129 65),Z1285,Z2333,Z3828⟩,⟨Z546,(R (R Z1497 u95 95) u125 125),Z2680,Z3967⟩,⟨Z761,Z1791,(R (R Z3096 u59 59) u64 64),Z4042⟩,⟨(R u82 Z1007 82),(R u34 Z2119 34),Z3500,Z4108⟩⟩,⟨⟨Z340,Z1341,(R Z2380 u126 126),Z3918⟩,⟨Z604,Z1534,(R (R Z2752 u119 119) u125 125),Z3985⟩,⟨(R u18 (R u1 Z833 1) 18),Z1888,(R u63 (R u61 Z3136 61) 63),Z4058⟩,⟨Z1069,(R (R Z2195 u47 47) u59 59),Z3613,Z4124⟩⟩,⟨⟨(R u65 Z440 65),Z1395,(R u34 (R u18 Z2551 18) 34),Z3934⟩,⟨Z648,(R u128 Z1652 128),(R u128 Z2900 128),Z4010⟩,⟨(R u82 Z909 82),(R Z1955 u104 104),(R u128 (R u127 Z3298 127) 128),Z4074⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2233,Z3684,(R Z4140 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4163,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1248,Z2307,Z3784⟩,⟨Z524,Z1447,(R Z2643 u119 119),Z3954⟩,⟨Z713,(R u98 Z1742 98),Z2994,Z4030⟩,⟨Z962,Z2094,Z3458,Z4096⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1297 18),Z2344,Z3848⟩,⟨Z551,Z1503,Z2696,Z3971⟩,⟨(R (R Z776 u95 95) u111 111),Z1796,Z3111,Z4046⟩,⟨Z1023,(R u98 Z2145 98),Z3539,Z4112⟩⟩,⟨⟨Z344,(R (R Z1367 u31 31) u59 59),(R u128 Z2473 128),Z3922⟩,⟨(R Z613 u68 68),Z1606,Z2768,Z3989⟩,⟨(R u82 (R u65 Z859 65) 82),Z1898,(R u63 (R u61 Z3140 61) 63),Z4062⟩,⟨Z1075,Z2205,Z3617,Z4128⟩⟩,⟨⟨(R u65 Z447 65),Z1404,(R u98 (R u82 Z2577 82) 98),Z3938⟩,⟨Z653,(R u34 (R u1 Z1666 1) 34),(R u61 Z2918 61),Z4014⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3317,(R Z4078 u126 126)⟩,⟨Z1167,Z2252,Z3703,Z4146⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4167 u126 126),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1265,(R (R Z2323 u111 111) u125 125),Z3792⟩,⟨Z530,(R u61 Z1466 61),Z2652,Z3958⟩,⟨Z724,(R Z1769 u36 36),(R Z3017 u126 126),Z4034⟩,⟨Z967,Z2102,Z3465,Z4100⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1322 82),Z2359,Z3861⟩,⟨Z557,Z1513,(R u61 Z2709 61),Z3976⟩,⟨Z809,(R (R Z1850 u68 68) u104 104),(R u128 Z3115 128),Z4050⟩,⟨Z1052,(R u98 Z2157 98),Z3553,Z4116⟩⟩,⟨⟨(R Z348 u72 72),Z1381,(R (R Z2483 u104 104) u111 111),Z3926⟩,⟨Z618,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2789,Z3995⟩,⟨(R u18 Z890 18),Z1905,(R u61 Z3186 61),Z4066⟩,⟨(R u82 Z1107 82),(R (R Z2219 u111 111) u123 123),Z3632,(R Z4132 u126 126)⟩⟩,⟨⟨Z455,Z1413,Z2594,Z3942⟩,⟨Z658,(R u98 (R u65 Z1692 65) 98),Z2947,Z4018⟩,⟨Z926,(R (R Z2010 u111 111) u119 119),Z3324,Z4082⟩,⟨(R (R Z1180 u95 95) u119 119),Z2256,Z3721,(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1274,Z2329,Z3800⟩,⟨Z542,Z1481,(R Z2671 u36 36),Z3963⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),Z1780,Z3091,Z4038⟩,⟨(R u18 Z985 18),Z2112,Z3491,Z4104⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1329 82),Z2370,Z3874⟩,⟨Z562,Z1527,Z2745,(R Z3980 u126 126)⟩,⟨Z816,Z1881,(R u63 (R u61 Z3126 61) 63),Z4054⟩,⟨Z1059,Z2170,Z3575,Z4120⟩⟩,⟨⟨(R u1 Z408 1),(R Z1391 u123 123),Z2525,Z3930⟩,⟨Z633,(R u128 Z1647 128),(R Z2805 u126 126),Z4000⟩,⟨(R u82 Z902 82),(R u98 Z1936 98),(R Z3203 u64 64),Z4070⟩,⟨(R u82 Z1119 82),Z2224,Z3642,Z4136⟩⟩,⟨⟨Z498,Z1425,(R (R Z2619 u55 55) u59 59),Z3946⟩,⟨Z664,(R u98 Z1730 98),(R (R Z2960 u123 123) u125 125),Z4022⟩,⟨Z948,(R u40 (R u8 Z2020 8) 40),Z3335,Z4086⟩,⟨Z1213,Z2261,Z3758,Z4155⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
