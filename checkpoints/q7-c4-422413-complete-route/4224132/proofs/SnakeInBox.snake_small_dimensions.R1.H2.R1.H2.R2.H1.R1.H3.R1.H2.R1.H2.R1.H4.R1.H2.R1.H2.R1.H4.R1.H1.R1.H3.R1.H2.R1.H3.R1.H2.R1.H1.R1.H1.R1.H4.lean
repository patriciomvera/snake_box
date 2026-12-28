import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 139100906021045) (lf 9150634525732254580904) (lf 1490979)) (node (lf 119309428072601) (lf 58829174300683) (lf 2007157) (lf 16241868914)) (node (lf 7046832169) (lf 14832803989) (lf 3260709) (lf 15705350250)) (node (lf 133602945163411) (lf 139103053766869) (lf 3473779) (lf 133602945163411))) (node (node (lf 13356032135) (lf 106115490054320) (lf 110016824868412175078228012) (lf 16644333688)) (node (lf 981886983818403986) (lf 14027432077) (lf 136905641074869) (lf 14362894422)) (node (lf 102815948431499) (lf 66526426865689) (lf 3293509) (lf 138554706460786)) (node (lf 16443187381) (lf 1843297) (lf 3441021) (lf 16443187381))) (node (node (lf 24740957921293) (lf 1745101) (lf 1974447) (lf 16107552880)) (node (lf 123705863905425) (lf 62128917192781) (lf 136905573990584) (lf 123159127523406)) (node (lf 15906250925) (lf 123709622395033) (lf 3473755) (lf 15906250925)) (node (lf 136901614297269) (lf 106994141352965631956762658) (lf 136349106503696) (lf 136901614297269))) (node (node (lf 12013707411) (lf 7047028745) (lf 132507057856721) (lf 16107618416)) (node (lf 1482925) (lf 102158438002440724053245970) (lf 3162371) (lf 14630559834)) (node (lf 106114751783057) (lf 120410617757850) (lf 3391851) (lf 106114751783057)) (node (lf 103916399648923) (lf 1612345298024710182) (lf 10940022812) (lf 103916399648923)))) (node (node (node (lf 1597575) (lf 106115557138589) (lf 1630362445917470762) (lf 1573027)) (node (lf 972878684850651272) (lf 8043708269824413548682) (lf 68727329415253) (lf 13825998926)) (node (lf 15637749927) (lf 118761685926086) (lf 3309867) (lf 16913309820)) (node (lf 8929061900174174208146) (lf 139103322218709) (lf 3375481) (lf 8929061900174174208146))) (node (node (lf 40133852274697) (lf 581699) (lf 139104127639725) (lf 1523886)) (node (lf 51131384569869) (lf 1504246261309063238) (lf 9298276040562678857908) (lf 1876163)) (node (lf 129205167022219) (lf 66526426767385) (lf 3457357) (lf 129205167022219)) (node (lf 9002857885867424759956) (lf 193520556769360) (lf 3383707) (lf 9002857885867424759956))) (node (node (lf 96216999387275) (lf 1630279) (lf 1892559) (lf 1523894)) (node (lf 352291) (lf 62128917192721) (lf 68727329235005) (lf 133054732320846)) (node (lf 11879702699) (lf 9150593986187708924056) (lf 3440993) (lf 11879702699)) (node (lf 101717107875993) (lf 8929278099347788546210) (lf 12215058456) (lf 101717107875993))) (node (node (lf 15944596496403) (lf 15638012103) (lf 1666395641519816786) (lf 1573050)) (node (lf 1368103) (lf 133605361377491) (lf 3449251) (lf 131956025983066)) (node (lf 132503030833297) (lf 51133398294557) (lf 3178861) (lf 132503030833297)) (node (lf 103366643826858) (lf 15504007335) (lf 12886179868) (lf 103366643826858)))) (node (node (node (lf 1335443) (lf 139101174472861) (lf 15906726059) (lf 14630469667)) (node (lf 120407060603027) (lf 1679437) (lf 112434676543674628493180980) (lf 1876160)) (node (lf 12416524425) (lf 1777753) (lf 3522869) (lf 138553901154406)) (node (lf 7852204085) (lf 139103322218653) (lf 3473785) (lf 7852204085))) (node (node (lf 900812294652559497) (lf 1663171) (lf 139104127393965) (lf 13825851470)) (node (lf 121506840682651) (lf 14027448523) (lf 1693419988130267192) (lf 16241279043)) (node (lf 4094042157) (lf 123709622509769) (lf 3457359) (lf 4094042157)) (node (lf 12349530290) (lf 123709890896033) (lf 12483428368) (lf 12349530290))) (node (node (lf 927820697673220230) (lf 98531217821732469624815622) (lf 62129722695729) (lf 13825917006)) (node (lf 1400995) (lf 132506252353741) (lf 1711436585662906428) (lf 15369683030)) (node (lf 792729753094504590) (lf 190221686366282) (lf 3162467) (lf 792729753094504590)) (node (lf 136902151184565) (lf 958565) (lf 113259898847256) (lf 136902151184565))) (node (node (lf 954862087519248530) (lf 15638143177) (lf 134706483716275) (lf 14362820694)) (node (lf 100617059360903) (lf 8929188018558074372242) (lf 3375377) (lf 15369764960)) (node (lf 8855234388183685070992) (lf 68725987057741) (lf 3441009) (lf 8855234388183685070992)) (node (lf 1548349) (lf 66527500755017) (lf 119857237147676) (lf 1548349)))) (node (node (node (lf 11208302727) (lf 106115557171361) (lf 1941613) (lf 15704809578)) (node (lf 120409073868947) (lf 15906480331) (lf 139104664576213) (lf 16241918066)) (node (lf 1400875) (lf 53332287348761) (lf 3350935) (lf 133057014022256)) (node (lf 12685058227) (lf 8265136760400524181660) (lf 3219847) (lf 12685058227))) (node (node (lf 11476885643) (lf 1646787) (lf 9298240007367613317292) (lf 1425509)) (node (lf 106113677893785) (lf 44535523123217) (lf 136905641107641) (lf 16912449603)) (node (lf 12684992683) (lf 119311441666201) (lf 3473751) (lf 12684992683)) (node (lf 66524279119897) (lf 123709555343520) (lf 119856431841296) (lf 66524279119897))) (node (node (lf 1225023082331250696) (lf 127008023044231) (lf 1657386792527724592) (lf 1491045)) (node (lf 1417379) (lf 8855446076609772716176) (lf 139104597409980) (lf 133055269191766)) (node (lf 1369121227708629008) (lf 120410684874907) (lf 3408231) (lf 1369121227708629008)) (node (lf 136901614182553) (lf 2007269) (lf 131951596797976) (lf 136901614182553))) (node (node (lf 1253401) (lf 58829174317131) (lf 134156727894194) (lf 1876154)) (node (lf 1384489) (lf 16443416787) (lf 3522845) (lf 133055940280416)) (node (lf 133602945179827) (lf 123709890978005) (lf 3539313) (lf 133602945179827)) (node (lf 106115557187765) (lf 136904835915945) (lf 136349911810076) (lf 106115557187765))))) (node (node (node (node (lf 1138823) (lf 103916399599773) (lf 9150666052578913616040) (lf 1491107)) (node (lf 119309428007049) (lf 129207314784459) (lf 68727597867123) (lf 16644522104)) (node (lf 11879653543) (lf 1761367) (lf 3309861) (lf 16108003440)) (node (lf 133603213598867) (lf 121510733455517) (lf 3539315) (lf 133603213598867))) (node (node (lf 891803995215036551) (lf 106115490054304) (lf 132507057873101) (lf 16912449571)) (node (lf 981886983818403978) (lf 15906611405) (lf 9298276040563618513076) (lf 14630469699)) (node (lf 129205167038635) (lf 66526963769417) (lf 3342661) (lf 138555109113976)) (node (lf 12685058197) (lf 1585320401323098192) (lf 3473789) (lf 12685058197))) (node (node (lf 42333143965709) (lf 1876173) (lf 1925351) (lf 16241770610)) (node (lf 123708011454617) (lf 62127843418129) (lf 136904768684216) (lf 15369617486)) (node (lf 12684992653) (lf 136904298930329) (lf 3318163) (lf 12684992653)) (node (lf 106115288719529) (lf 106994141370980030466244642) (lf 138548129792016) (lf 106115288719529))) (node (node (lf 12013756563) (lf 99135754527527676485877768) (lf 132507057660081) (lf 16241836146)) (node (lf 1876141) (lf 120410953392339) (lf 3293443) (lf 15369715802)) (node (lf 132504104607919) (lf 1810525) (lf 3441003) (lf 132504104607919)) (node (lf 103916399583387) (lf 128108608643271) (lf 11678220316) (lf 103916399583387)))) (node (node (node (lf 1204363) (lf 139101174472885) (lf 1630362445917274154) (lf 1597603)) (node (lf 972878685320454280) (lf 8634004080183119200394) (lf 68727329415221) (lf 14362869846)) (node (lf 12416589993) (lf 14497276114) (lf 3211569) (lf 128658296356966)) (node (lf 1482805) (lf 123709890928797) (lf 3408249) (lf 1482805))) (node (node (lf 900803498022609030) (lf 680003) (lf 130307900154029) (lf 1573038)) (node (lf 1279072875734867988) (lf 183623811194954) (lf 2039929) (lf 15436636262)) (node (lf 8633859947400709554314) (lf 123709622509781) (lf 3359055) (lf 8633859947400709554314)) (node (lf 101717107957927) (lf 1585320401323098192) (lf 85771570872336) (lf 101717107957927))) (node (node (lf 96216999387271) (lf 56630151028807) (lf 1892527) (lf 1573046)) (node (lf 417827) (lf 123709085573325) (lf 68726792364093) (lf 136353267253326)) (node (lf 11879702695) (lf 1794139) (lf 3473761) (lf 11879702695)) (node (lf 136901614297257) (lf 827491) (lf 12483493912) (lf 136901614297257))) (node (node (lf 29139004497941) (lf 13490512009) (lf 1666395641519816754) (lf 1523779)) (node (lf 100617059377319) (lf 133605092909203) (lf 3482023) (lf 133055537627226)) (node (lf 106114751733905) (lf 51133398229021) (lf 3285391) (lf 106114751733905)) (node (lf 103366643826842) (lf 1044962122311188646) (lf 13087506460) (lf 103366643826842)))) (node (node (node (lf 1597587) (lf 9298010295745849426076) (lf 15772442827) (lf 14631067738)) (node (lf 102814874558603) (lf 100344827939109294114947084) (lf 139104933028083) (lf 15436611686)) (node (lf 15637881001) (lf 53332287348821) (lf 3244349) (lf 133056611369066)) (node (lf 7852236853) (lf 139103053717661) (lf 3506553) (lf 7852236853))) (node (node (lf 5033517067) (lf 1728707) (lf 9298240007368016167116) (lf 14362722390)) (node (lf 121508719730843) (lf 14027448519) (lf 1693419988130136120) (lf 16241942642)) (node (lf 7315267629) (lf 136904298930391) (lf 3162451) (lf 7315267629)) (node (lf 12349530278) (lf 123709823844560) (lf 12886081552) (lf 12349530278))) (node (node (lf 1187857) (lf 118210990497927) (lf 62129454063665) (lf 14362787926)) (node (lf 1466531) (lf 123709085556881) (lf 1711436585126035516) (lf 126458199326806)) (node (lf 1450033) (lf 190221619183690) (lf 3309923) (lf 1450033)) (node (lf 106115288604825) (lf 1876195) (lf 117657945423896) (lf 106115288604825))) (node (node (lf 204819) (lf 14564270217) (lf 134706483585203) (lf 14631256154)) (node (lf 127005875364007) (lf 8929206032956583854226) (lf 3490065) (lf 126458870415456)) (node (lf 1466419) (lf 68725987057693) (lf 3457393) (lf 1466419)) (node (lf 68723570810909) (lf 66528037642313) (lf 123155772080156) (lf 68723570810909)))) (node (node (node (lf 13355786375) (lf 106115557105825) (lf 68727060930667) (lf 16107462768)) (node (lf 120409073868939) (lf 13758980237) (lf 139104664576181) (lf 16644571256)) (node (lf 1342096881098178570) (lf 66526426882073) (lf 3547567) (lf 136355548954736)) (node (lf 12148170901) (lf 9298167940976811344028) (lf 3375485) (lf 12148170901))) (node (node (lf 13624369291) (lf 1745091) (lf 1974507) (lf 1876142)) (node (lf 106113677893777) (lf 62128917192783) (lf 136904835801273) (lf 16913031292)) (node (lf 15906218155) (lf 136904298930389) (lf 3359067) (lf 15906218155)) (node (lf 66524279021593) (lf 1859683) (lf 15369109520) (lf 66524279021593))) (node (node (lf 88520417992845) (lf 8486430125394151096454) (lf 1657386792259289136) (lf 1876150)) (node (lf 1417385) (lf 1728595) (lf 139104597278908) (lf 136353804124246)) (node (lf 106114751783085) (lf 120960977617098) (lf 3457383) (lf 106114751783085)) (node (lf 9150418326558640242840) (lf 57731273482311) (lf 133051108442136) (lf 9150418326558640242840))) (node (node (lf 5972893705) (lf 58829979623499) (lf 134156727763122) (lf 15436562534)) (node (lf 3288670247) (lf 14832836821) (lf 3178789) (lf 136354475212896)) (node (lf 133603213615283) (lf 123709890977997) (lf 3359091) (lf 133603213615283)) (node (lf 106115557187757) (lf 136905372803241) (lf 138548935098396) (lf 106115557187757))))) (node (node (node (node (lf 1204359) (lf 139100906021037) (lf 1925227) (lf 1523747)) (node (lf 828750302635262088) (lf 129207314800843) (lf 66528306159701) (lf 16912957564)) (node (lf 12416524455) (lf 1540279456911474758) (lf 3326245) (lf 16242221170)) (node (lf 6863008549520194945170) (lf 139103053766861) (lf 3309941) (lf 6863008549520194945170))) (node (node (lf 13745036271623) (lf 106115489988768) (lf 132507057873069) (lf 16912769148)) (node (lf 1286173) (lf 1695823) (lf 9150688575524852891828) (lf 14631329882)) (node (lf 102816082649227) (lf 53332287234073) (lf 3211591) (lf 102816082649227)) (node (lf 16443220149) (lf 193520556802136) (lf 3506557) (lf 16443220149))) (node (node (lf 95117487743115) (lf 1876181) (lf 1925327) (lf 16644423800)) (node (lf 123708011454609) (lf 62128917192777) (lf 1121530463204868280) (lf 126457662455886)) (node (lf 8707709976289488486540) (lf 8265118743802991411352) (lf 3375457) (lf 8707709976289488486540)) (node (lf 106115288719513) (lf 8634112179769926238370) (lf 10939990040) (lf 106115288719513))) (node (node (lf 14161240211) (lf 14027399367) (lf 1085497268139327664) (lf 16644489336)) (node (lf 1876149) (lf 133605092925651) (lf 3326211) (lf 126458467762266)) (node (lf 106114751766673) (lf 68725987057755) (lf 3457387) (lf 106114751766673)) (node (lf 102816351084699) (lf 15638257831) (lf 12215091228) (lf 102816351084699)))) (node (node (node (lf 1335435) (lf 106115557073053) (lf 1630361895557480490) (lf 13825761358)) (node (lf 7969822190145161560200) (lf 8634058123378647646346) (lf 68727597867093) (lf 14631305306)) (node (lf 11879653513) (lf 14497276102) (lf 3162419) (lf 133056342933606)) (node (lf 4094074931) (lf 139103322218701) (lf 3424633) (lf 4094074931))) (node (node (lf 900812294115631238) (lf 811075) (lf 139104396091565) (lf 1425475)) (node (lf 1279072875734867980) (lf 183623811194950) (lf 66528306077785) (lf 15705071722)) (node (lf 1417261) (lf 136903762043093) (lf 3408207) (lf 1417261)) (node (lf 101167352135846) (lf 123709890961617) (lf 11678122000) (lf 101167352135846))) (node (node (lf 113811198713999) (lf 56630687948871) (lf 1695919) (lf 1491011)) (node (lf 811043) (lf 123709085573321) (lf 1711436585663037532) (lf 138552290541646)) (node (lf 11745452199) (lf 1558296054712647754) (lf 3490145) (lf 11745452199)) (node (lf 136901614297241) (lf 860261) (lf 12886147096) (lf 136901614297241))) (node (node (lf 954848893111279762) (lf 14564335817) (lf 1666395641519685682) (lf 1597626)) (node (lf 100616656707719) (lf 133605361344659) (lf 3514795) (lf 136354072559706)) (node (lf 132504104607913) (lf 68725718605853) (lf 3375473) (lf 132504104607913)) (node (lf 103366643761306) (lf 1908841) (lf 113260167282716) (lf 103366643761306)))) (node (node (node (lf 873787397950750854) (lf 9298023808193998979228) (lf 15772442795) (lf 15033720928)) (node (lf 120407060603019) (lf 14027432139) (lf 136905641320661) (lf 15705047146)) (node (lf 15637749897) (lf 53332287348809) (lf 3277117) (lf 136355146301546)) (node (lf 93091568025198314593337364) (lf 139103053652125) (lf 3539321) (lf 93091568025198314593337364))) (node (node (lf 10403045515) (lf 1859779) (lf 8855504637150434525356) (lf 14631157850)) (node (lf 121508719763613) (lf 936862535504150670) (lf 1693419987324829752) (lf 16643981379)) (node (lf 4094009357) (lf 123709622509721) (lf 3359063) (lf 4094009357)) (node (lf 12282380454) (lf 123709823844512) (lf 113259361976336) (lf 12282380454))) (node (node (lf 1225023080250834952) (lf 127008023109831) (lf 1657386792527921232) (lf 14631223386)) (node (lf 1859747) (lf 132506252353737) (lf 139104664395965) (lf 128657222615126)) (node (lf 62125695672337) (lf 121510733439131) (lf 3342691) (lf 62125695672337)) (node (lf 136902151184553) (lf 1908965) (lf 123155503644696) (lf 136902151184553))) (node (node (lf 204807) (lf 15638012041) (lf 133605898215603) (lf 15033909344)) (node (lf 127005875298439) (lf 14564368595) (lf 3522833) (lf 128657893703776)) (node (lf 1378130076700524562) (lf 68725718556701) (lf 3482023) (lf 1378130076700524562)) (node (lf 68723570745373) (lf 66528037642281) (lf 15369207836) (lf 68723570745373)))) (node (node (node (lf 11208351879) (lf 106115288670369) (lf 68727060930637) (lf 16241279011)) (node (lf 837755303000948874) (lf 14832771277) (lf 139104933028053) (lf 16913006716)) (node (lf 102816082665643) (lf 66526963769429) (lf 3178821) (lf 138554572243056)) (node (lf 16443154611) (lf 9298167940976811278492) (lf 3391869) (lf 16443154611))) (node (node (lf 7453250302387237781643) (lf 1679561) (lf 1974503) (lf 15436464230)) (node (lf 123708011454621) (lf 53331750412305) (lf 136905574121688) (lf 117661569302606)) (node (lf 12685025453) (lf 123709622493337) (lf 3391835) (lf 12685025453)) (node (lf 106115288719541) (lf 63229100089443) (lf 131951059927056) (lf 106115288719541))) (node (node (lf 114910844559497) (lf 1646665) (lf 16175177937) (lf 15436529766)) (node (lf 1482921) (lf 63227623530515) (lf 139104060407996) (lf 138552827412566)) (node (lf 97318524526737) (lf 120960977617050) (lf 3342697) (lf 97318524526737)) (node (lf 9150449853405299277976) (lf 1612345848116297798) (lf 136349643374616) (lf 9150449853405299277976))) (node (node (lf 48932092846089) (lf 58829040082955) (lf 1099011914909499570) (lf 15704997994)) (node (lf 3825541159) (lf 16443449557) (lf 3195173) (lf 138553498501216)) (node (lf 102816619585683) (lf 139103322218715) (lf 3391859) (lf 102816619585683)) (node (lf 106115557187741) (lf 9150666052579048063176) (lf 1425443) (lf 106115557187741))))) (node (node (node (node (lf 1335431) (lf 139100906021021) (lf 1630362445917470794) (lf 1523875)) (node (lf 972878685320454292) (lf 129207314768011) (lf 66528306159669) (lf 1597632)) (node (lf 11342766217) (lf 118761685926086) (lf 3162411) (lf 16644874360)) (node (lf 8929043885775664726162) (lf 121510733389981) (lf 3252619) (lf 8929043885775664726162))) (node (node (lf 22541666230281) (lf 106115221553312) (lf 139104127639757) (lf 1491118)) (node (lf 51131384569877) (lf 44535523139655) (lf 9298262528114529304756) (lf 15033983072)) (node (lf 129205167055019) (lf 66526963769369) (lf 3375433) (lf 129205167055019)) (node (lf 16443154581) (lf 193520556802128) (lf 3539325) (lf 16443154581))) (node (node (lf 918820095555379338) (lf 1026937276964864194) (lf 1925295) (lf 16912859260)) (node (lf 1008894837687255184) (lf 62127843385361) (lf 2072701) (lf 131955220676686)) (node (lf 97318524510375) (lf 9150562459341049888920) (lf 3408225) (lf 97318524510375)) (node (lf 136902151184567) (lf 8929260084949279064226) (lf 11678187544) (lf 136902151184567))) (node (node (lf 14161436819) (lf 14564270279) (lf 1990771) (lf 16912924796)) (node (lf 1026919682631073954) (lf 133605361361107) (lf 3350935) (lf 128657491050586)) (node (lf 132504104607917) (lf 53332555816989) (lf 3539307) (lf 132504104607917)) (node (lf 846779546229620890) (lf 15504007367) (lf 12483526684) (lf 846779546229620890)))) (node (node (node (lf 1597579) (lf 139101174472877) (lf 15906726115) (lf 14362632278)) (node (lf 102814874558611) (lf 8634058124478159274122) (lf 68727597867061) (lf 15033958496)) (node (lf 15637815465) (lf 14430126278) (lf 3391797) (lf 136354877866086)) (node (lf 4094107701) (lf 123709890863261) (lf 3449251) (lf 4094107701))) (node (node (lf 900812294652502150) (lf 1630403) (lf 132507057627309) (lf 1597614)) (node (lf 88521223397517) (lf 183623744045126) (lf 1693419988130267224) (lf 16107724912)) (node (lf 4094009387) (lf 119311441764505) (lf 3440975) (lf 4094009387)) (node (lf 101167352135846) (lf 123709890961569) (lf 12214992912) (lf 101167352135846))) (node (node (lf 113811198697611) (lf 56630151012359) (lf 1080992568866095278) (lf 1597622)) (node (lf 1368227) (lf 132506252353743) (lf 1711436585663037500) (lf 123159664394326)) (node (lf 11745419407) (lf 190221686366290) (lf 3514795) (lf 11745419407)) (node (lf 106115288703129) (lf 893029) (lf 13087473688) (lf 106115288703129))) (node (node (lf 954862087250813074) (lf 15638077641) (lf 1666395090623021106) (lf 13825949774)) (node (lf 127005875314855) (lf 8043744303020015894674) (lf 3383707) (lf 138553095848026)) (node (lf 132503030800529) (lf 68725987057749) (lf 3408241) (lf 132503030800529)) (node (lf 102816283967642) (lf 66528037642343) (lf 117658213859356) (lf 102816283967642)))) (node (node (node (lf 1105927) (lf 106115557171377) (lf 1062978719843958954) (lf 15436374118)) (node (lf 120409073885339) (lf 14832738507) (lf 136905641320629) (lf 16107700336)) (node (lf 8560118009301034123400) (lf 66526963769431) (lf 3309885) (lf 138554169589866)) (node (lf 12416622771) (lf 9298167940976811344076) (lf 3187075) (lf 12416622771))) (node (node (lf 13624270987) (lf 11953940565911115726914) (lf 9298226494919463764140) (lf 15033811040)) (node (lf 8117414157133615890572) (lf 1712209) (lf 136905641238713) (lf 16644595832)) (node (lf 11879686315) (lf 136903762043081) (lf 3408215) (lf 11879686315)) (node (lf 1515577) (lf 123709823778976) (lf 117657408552976) (lf 1515577))) (node (node (lf 1225023082331250700) (lf 118211393151111) (lf 1657386792527921200) (lf 15033876576)) (node (lf 10773348927599370633250) (lf 8855378520966094717072) (lf 139104597410012) (lf 131955757547606)) (node (lf 62125695639569) (lf 121510733373595) (lf 3359079) (lf 62125695639569)) (node (lf 136902151184537) (lf 1941733) (lf 15369175064) (lf 136902151184537))) (node (node (lf 712729) (lf 1663051) (lf 134156727894226) (lf 1523813)) (node (lf 8486285992611741450374) (lf 14832804051) (lf 3522841) (lf 131956428636256)) (node (lf 102816619602099) (lf 68725718491165) (lf 3506545) (lf 102816619602099)) (node (lf 1423171020843745308) (lf 108807751456828358694338600) (lf 131951865233436) (lf 1423171020843745308)))) (node (node (node (lf 13355835527) (lf 869298094524989600) (lf 68727060930605) (lf 16241680498)) (node (lf 981870491076804746) (lf 15906513101) (lf 139104933028021) (lf 13826023502)) (node (lf 96218878664843) (lf 53332287332377) (lf 3195205) (lf 136355683172466)) (node (lf 12685090997) (lf 9298154428528259072156) (lf 3416479) (lf 12685090997))) (node (node (lf 15944059559947) (lf 1745097) (lf 1974479) (lf 15704899690)) (node (lf 106113677861009) (lf 62127843434513) (lf 136905574121656) (lf 119860592590926)) (node (lf 11879686285) (lf 136904298930377) (lf 3440987) (lf 11879686285)) (node (lf 101717107974297) (lf 106993846205060452603936802) (lf 133050571571216) (lf 101717107974297))) (node (node (lf 7674638247921714299016) (lf 7047028807) (lf 16175145169) (lf 15704965226)) (node (lf 1876137) (lf 63228026216531) (lf 1139544861982818492) (lf 123159932829786)) (node (lf 106114751783081) (lf 120960977551514) (lf 3359083) (lf 106114751783081)) (node (lf 103916399648939) (lf 1612345848116297766) (lf 138548666662936) (lf 103916399648939))) (node (node (lf 10330573028832560971784) (lf 58829979639883) (lf 133605831098546) (lf 16107651184)) (node (lf 3825606697) (lf 16443482325) (lf 3227941) (lf 15436914790)) (node (lf 133603213631667) (lf 123709890977949) (lf 3424627) (lf 133603213631667)) (node (lf 139101174472891) (lf 8855486620552901755048) (lf 1425571) (lf 139101174472891))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91a392c2bb0551 0x16a42ab472784da 0x1bcc1f786fa8e53 0x1bdc19385d88e57) (w 0x163c2c645d98e36 0x16342c785708e5b 0xce619c82468e5f 0x1cc62c6858f0a91)) (q (w 0x1cd625987338752 0x162239bc3ef095d 0x163425947398b52 0x150c281473b89d2) (w 0x1cf611b80d70a42 0xd6a2adc4eb0ab5 0xa54393473f85d2 0x1d0e2d4856c8e83))) (q (q (w 0x1d1627785450751 0x15dc279c54f09e5 0x1d260bf81e88e8f 0x523a5c2c90751) (w 0x14320c1c0d30306 0x684254450d8b2e 0x994136830c8e9b 0x1d3e3a1855684cb)) (q (w 0x1d4625a872f08ad 0x13623a9c41b07de 0x1d023aac1390276 0xd741da83b705ea) (w 0x73c073475786be 0x16742cf85468eb3 0x1a8430780148eb7 0x1d76277859a8d43)))) (q (q (q (w 0x14c23afc54f0a99 0xd0c26245318aea 0xf541ec870703ae 0x1d8e0b682268ec3) (w 0x24604880950029 0x151404ac5a90a75 0x181c04886728ecb 0x184c00a40918cda)) (q (w 0x23c04986138d4a 0x166a048c091012e 0x1aec00a46a5812a 0x182400a46bb8c4a) (w 0x1a9c00a46098d0e 0x181c00a46158c2a 0xe2412346078cda 0x74c3ac46a7871a))) (q (q (w 0xcbe19783388eb3 0x286051800b0141 0x28e344844d0c55 0xd6a19cc2cb048d) (w 0x14d23b3c2310466 0x1dae2c487698b52 0x1db632786030029 0x83c3b7c15b0449)) (q (w 0x1dce1c282468ee3 0x195c32983170cc9 0x1dde3b485448eeb 0x39a3bcc59f0b39) (w 0x15341d3477b8212 0x57c07344ed89da 0x180c313877d83f2 0x1dfe09e86490cb6))))) (q (q (q (q (w 0x1b44307877d0c65 0x1d623bec13d0ce2 0x7ec0ff87090c4a 0x1e0e0ad80e68f03) (w 0x1e1638486250c8e 0x196c30181fb0eb1 0x57c32346038c92 0x183c07347858f0a)) (q (w 0x34c0f4460f8da2 0xf6426c46d181a2 0x1b443ac878787ae 0x1c2431280e68da3) (w 0x73c0e986d10c4b 0x35c27385048da3 0x141624984c089cf 0x7a23acc15f0f05))) (q (q (w 0x1e0e0fd8221026e 0x130c1ec84970ef5 0x6d23bdc0cf0982 0xc3a3c4c0cf01a6) (w 0x8823c5c22f0466 0x1d74295478d82c6 0x1e462d4852a8f1f 0x1e5615687938a8a)) (q (w 0x14dc3cbc59f0a79 0x69408780e68a6f 0x1e6609e84c10986 0x1e6e06780d3035d) (w 0x12ac1a187610f32 0x7140618223044e 0x52c0cc81ae8687 0xf23acc79b0eb2)))) (q (q (q (w 0x18bc00a40a18142 0x1e2400a47618bfe 0x183400a47898f16 0x66c038460d8d3e) (w 0xf4c1ec847680e3 0x1a7e06780f68337 0x1e660fc817703d1 0x1e6e1ea83d9097d)) (q (w 0x15ca3cec17d0361 0xc5c32244eb89d6 0xdb436f479f8c66 0x157a2f9c5f30dfa) (w 0x1e862c4855f8b52 0x1e8e06d80e103b5 0x1e9613b82db06c1 0x15ea3d3c58f0afd))) (q (q (w 0x1eae2b687a98b52 0x16823aec75d0af5 0x13a62c684d109d2 0x7aa21bc3d7086d) (w 0x162a3d6c197033e 0x165c27047af8ef2 0x35c00084fb09c3 0x1ece2cf857c8f63)) (q (w 0x11ac3dac7a90b11 0x15f42cf85588f6f 0x1ee6139802c8afb 0x15ba39dc73b0b41) (w 0x120426747bb8ef2 0x3541e983c68f7b 0x1efe1b984cc878f 0xeae1d587310969)))))) (q (q (q (q (q (w 0x1dca3a1c7430a55 0xbf425243818702 0x1f0604c835c8ee7 0x12923e1c5750ac9) (w 0x1f1626e84d7034a 0x8822b0c59f0ac1 0x118c21a47c78386 0x15fc2c7856288c7)) (q (w 0x1f2617f84dc8aff 0x1f2e118823306c1 0x14ce28e85970a65 0xeae16483ef0755) (w 0x136a3e6c2cf0765 0x106c26947cf83fe 0x1f4e3b4856c8fa3 0x11623eac2e906c1))) (q (q (w 0xdec1af47d78836 0x1f6e1bd82468fb3 0x91a3eec37906b5 0x1ce429547df85f6) (w 0xcac19882468e73 0x1f8e0d9864a8fc3 0xcfc12347e5836e 0x1fa60b981b48fcf)) (q (w 0x11b23f5c0db03b9 0x11a23f6c4b30f6a 0x129a277c4ef0af6 0x15ee25e84c30342) (w 0x12f4260811307fd 0xb3616683388fdf 0x6d40d881050d3d 0x173c2e280148673)))) (q (q (q (w 0x89c0cf82248b8b 0x37407081710b9f 0x1fce2b8845a8fe3 0x8dc00084e10a39) (w 0x112c22383c489c3 0x13540d284a88a3b 0x1fd616a824689ab 0xed23fbc17f0369)) (q (w 0xd1c3fcc3b9053a 0xed23fdc23d0482 0x7ba3fec3b70e82 0x7ec0f647ff82fe) (w 0x89c09e82229003 0xedc13683b49007 0x201e17e84d6900b 0x2026168845d048e))) (q (q (w 0xe721e2c3d30789 0x15da1cdc39b0482 0x414073439d8a9e 0x6c40da819f0246) (w 0x153e0bf81eb03de 0xc32405c2e90615 0xbfc23b480d865e 0x12f408984c0901f)) (q (w 0x204e26d86469023 0x20561b0829706b9 0xeda40bc17f08fd 0xa2a40cc0c505a6) (w 0x206e1ae835b0076 0x20760ce84730949 0xea240fc41b080d 0x2e411147778eee))))) (q (q (q (q (w 0x15d42a0834e9043 0xd0419e82469047 0x1f9e19d87e6904b 0xd423fac2d10fe9) (w 0x15d42a0482784fe 0x6940f445658aca 0x1ccc25a4829833a 0x20ae1f78733864e)) (q (w 0x20b61a787650749 0x11e21cec39d0a99 0x1e4c154454d82fe 0xaec22a482f8752) (w 0x20ce19383a49063 0xe9241ac1030d3d 0x20de2ce859f0a8e 0xd9c32382070bc5))) (q (q (w 0xd8c1b2881306ca 0xe941ce84549027 0x148e29182369073 0x12f241dc8170c51) (w 0x1d3c1ee446188c2 0x5fc314474f88aa 0x11ec41fc627107b 0xed406082d69083)) (q (w 0x1152060c43b0766 0xfbc39b88438e5e 0x20ea422c63d0c82 0x103c23f447188e2) (w 0x934318447188e2 0x11c441e847a9077 0xaec42244718c4e 0x7a4314483d8c82)))) (q (q (q (w 0x20fc23f484583e2 0x212615d83a6908f 0x12fc18883ed1071 0x1fba41cc7ef0396) (w 0xccc1d9484b8666 0x39c0e581b0909b 0xfb43a7484f892e 0x214e16483a690a3)) (q (w 0x11cc0bc883901cd 0x151c18883a29073 0x72c2cf81af0ef6 0x125c26680e70b3a) (w 0xaec41c84790902 0x17fc20784450c62 0x190423884190c76 0x10ac32383650c4e))) (q (q (w 0xbe43f7459d884e 0x167412382f51073 0x1676238862f0c76 0xaec22a88230ae5) (w 0xd9420c84450c62 0x11c416d84270c8e 0x18dc2ce864507de 0xc12411c63d0c82)) (q (w 0xaec12684550fa6 0x15d42a583a88fa7 0x18c22b9c4550ae6 0x1f4e3e98855888a) (w 0x91c17286330f3e 0x167432283ef1046 0x1064317863b0c82 0x18dc31e847105b6))))))) (q (q (q (q (q (q (w 0x1ddc182459d8876 0xf0c42847778576 0x150c0ec85530986 0x8dc24b852101ce) (w 0xc6418987ef0b8e 0x9343bb8311062a 0x18b422286310576 0x18ec31c85ff0bfa)) (q (w 0xb6c20c840508ce 0x18cc320863d08e2 0x108c215829105d2 0x167431a82e7048e) (w 0x18dc31d862f08e2 0x1e7c1f787d283b3 0x108c32081d90c8a 0xba41738633048e))) (q (q (w 0x18ec31b859d0c6a 0x11c416d84190c5e 0xa7c1d941d98c7a 0xccc12383138546) (w 0x21143de431585ca 0x189c314817f08f2 0xc1429a85a90b36 0xa7c32383b30622)) (q (w 0xb6c20c84270546 0x10ae208840f0c66 0x154e12387e71071 0x18cc222883b0855) (w 0x11c40ec83150aa6 0xc5631e863b0c5e 0xbe417b84610765 0xc5421182470fce)))) (q (q (q (w 0x764238862f0c76 0x12a44148628862b 0x20fc23c44238c76 0x108e12084230857) (w 0x108a230c0c30c55 0xc54213840f0822 0x103e03b85c6862b 0x18cc060c4450182)) (q (w 0xb9417a82f7084f 0x18bc31d8315048e 0x189a0ecc1d908e2 0x18ec2ff86290a9e) (w 0x18ac0ff8628862b 0x153e1f783dc88e3 0x11e22cec1c3035d 0xd3a3bbc49702f2))) (q (q (w 0x14ee2cd85a90a76 0x1ef622a87bb0999 0x12f20ecc44303b1 0x71c31547d385f2) (w 0x20e624984d69047 0x6c241dc3330615 0x93415644b98972 0x11ec3c1884e90a3)) (q (w 0x18a4315817f038e 0x16a429582ac909f 0x9343ca83a28a57 0x4241ff43a38576) (w 0x18ec2ff884e8f2b 0x1204266484f8c4e 0x1486290823690af 0x11dc23f819d0951))))) (q (q (q (q (w 0x11ec3cc84a890b3 0x18ac313817f082a 0x131c31d88590c52 0x4cc3f9485b909e) (w 0x15a42c684210b1e 0x12042cb84af107a 0xeec1e184770aa2 0x119c31c85fd0c5a)) (q (w 0xaec31e83ef080a 0x1d142ab41338c82 0xaec31e83ef07ba 0x92418744218c82) (w 0xc2c18881330842 0xa4431b84450c62 0x191431d862f048e 0x13722abc85b109e))) (q (q (w 0x155c2b4c6a708e2 0x191c31d862f03b2 0x4cc210455790b6 0x1e7c2228631049a) (w 0x18cc32282910c7a 0x4cc2b486368267 0x76442d86470aae 0x213c31d862f048e)) (q (w 0x108639884ae8267 0xaf41558793074d 0x14ce29982368aaf 0xc2a099c43b0265) (w 0xd941d14569865a 0xbec41c86470747 0x18c432087ef0622 0x76431d84450876)))) (q (q (q (w 0x18cc31b84950c7a 0x1f9c21d87ee8e8b 0x18bc31d85690e8a 0x15a609984950482) (w 0x104c3f782fb06b5 0x26c1b044138876 0x15a420986348e8b 0x4cc24a84770c76)) (q (w 0x15a621d86408827 0x1e7c22286310746 0x18f4209830b0c66 0x4cc24c864705fa) (w 0x1c9439c87368747 0x18cc3cf824d0ad2 0x9dc14286310616 0x19141d1863506b6))) (q (q (w 0xbf4240863d0826 0x109a142c13305fe 0x90414286370616 0x210409982ff05fa) (w 0xa160f882208267 0x135a1d1c295076d 0x93415444138d4e 0x95612a8306884f)) (q (w 0x18aa099c4430265 0x1c9616b8569818a 0xf7a39cc3b3076a 0x70c0d8479381d2) (w 0x7ec0fc862701ce 0x17fc314862b03d2 0x4cc20a84750c76 0x1fce0d8862688eb)))))) (q (q (q (q (q (w 0x10aa411c8230c4d 0xbdc060483985f2 0x306099824105ea 0x6c40da810501ed) (w 0x14033862701ef 0x18bc2ff80c105de 0xc12060c6330266 0x131c211476b8ed6)) (q (w 0x163c29f83528847 0x104c24087370b1a 0x191418884230c8e 0xa5c14a884d0766) (w 0xb6c0ec841704ee 0x11d421d86410c7a 0x30417282470c6a 0x104e31d862f0266))) (q (q (w 0x4a418ac09f0629 0x104c1c782eb0c52 0x4cc06082e5048e 0xc52211c63b0c5e) (w 0x18a4094862b017a 0xc3412482ac862b 0x213e18a83b4907b 0x39c07b80ed0369)) (q (w 0x1fc411281390c4e 0xb4c22d862b02a6 0x18ec2ff83b7056e 0x18f4320864507de) (w 0x16342c78571062a 0x190419986450e6e 0xc4431e84810876 0x108c41f8479109e)))) (q (q (q (w 0xb9417582470826 0x4cc317863b0182 0x79431440c188ea 0xb4e230840e81ef) (w 0x191218ac37b076a 0x16a42c487370972 0xc5418883050a6a 0x11e4240824d0c4e)) (q (w 0xdec20b835f01ee 0xb9c31982470506 0x18bc31d80c105d2 0x18f409982db03b2) (w 0x10ec32084450c62 0x71c26040c188ea 0x167c29e835281ef 0xb9e11a83c683b3))) (q (q (w 0xf12030c06100e1 0x34c0c4407181aa 0xbbe11982ee8313 0x129a18ac3d90949) (w 0x3541e443c587b2 0x61e0698186878f 0x4aa179c23305e5 0x8c4144412b81a2)) (q (w 0xbc611982f08513 0x128a117c22f04b5 0x34c0c2425b87b2 0xf261ec874c830b) (w 0xa32209c3d90951 0xf5c21a428d8462 0xa2e118828a8847 0x1d02147c231051d))))) (q (q (q (q (w 0xf541fe44358462 0xffe1ea83fe87fb 0x10e2201c3d50805 0xf5c219443987ae) (w 0x10061ea84008867 0x147223ac3d90ee5 0xf6440e44a381aa 0x129e17f84d4894b)) (q (w 0x942248c3d10921 0xf341fb42298452 0x32e065817484a3 0x46a0bac22b05c1) (w 0x3341e0411b8192 0xefe06683be85c3 0x180a066c0cd0785 0xf5c23143c1838a))) (q (q (w 0xfde3c086d08787 0x2022231c2310ff9 0x138c00044a9875a 0x6272800089ab) (w 0x35a271c4fb01ad 0x13fc06b44e589fa 0x13f628080d689f7 0x65206bc50301ad)) (q (w 0x14440ca44ff8a1e 0x8de28f8236832b 0xa4a131c52704c5 0x167c27f42938a52) (w 0xa4e2ba829289ff 0x13da27ac51b09e9 0x146c27c44f78a36 0x65628d819489f3)))) (q (q (q (w 0x141a280c5970aa1 0x166427245038b2e 0x8de2cc823689cb 0x13f227dc58709f5) (w 0x150c26a44fd8ad6 0x141e2a1852089ab 0x52000c5190001 0x35400a40cf819e)) (q (w 0x346068801481ab 0x52069c0d30029 0x185c00a40d981b2 0x144630f80148a1f) (w 0x5228cc61b0029 0x188400a451b8bc2 0x5630c80148a3b 0x39a003c00701cd))) (q (q (w 0x44073400d801a 0x39e30580e68023 0xefa170c22d05c1 0x8b406643bf845a) (w 0x8b61e582e0819b 0x332170c3cb077d 0x8d403840cd8796 0xf1e1e983c6877f)) (q (w 0x12921e5c3d30945 0xf6425344a385f2 0x35611a80d4894b 0xf0a073c6a901cd) (w 0x1aac28743c3853e 0x143e3598510894f 0x146a288c6af0a31 0x1adc28e45198bd6)))))))) (q (q (q (q (q (q (q (w 0x5635680148a37 0x1d6228ec2e30fb9 0xb54254451f842e 0x12a63b5873685ab) (w 0x109a060c4430181 0x211a213c63104fe 0x304290c62f00e2 0x30403888390a4f)) (q (w 0x14a6317863b048e 0xb3e15b82cf084d 0x178a213c1c70c4d 0x10aa29ac36d017a) (w 0x10ae060862f00e2 0x14f6006800701a5 0xb2e16882cb089d 0x4aa168c7af0e6d))) (q (q (w 0x7a407085438072 0x1a9c252841303d6 0xce600283388aa3 0x7ac2b5c039013d) (w 0x166c26881f1108a 0x191c19c834f012a 0xecc1b1838f0d4e 0x18ec31786290c4e)) (q (w 0x11cc16d84810c6a 0x14a421585270596 0x154431445758182 0x7aa2c3c63b0c5e) (w 0x86405e8003013e 0x68408281dd0d3e 0x118419c81b1036a 0x161c1db86290c4e)))) (q (q (q (w 0x7ac09c812a8673 0x161e005806503de 0xce419982ef0c52 0x90406082cb0aea) (w 0x10ac29384730a52 0x118425c83468673 0xb2c1db83b30c4e 0x18bc038883f08f2)) (q (w 0x14a41bd82410182 0x18c2038c33905d2 0x1c429042cb887e 0xbdc40740718182) (w 0x11e417c847e8673 0x11fc2c382ee8857 0xd4a25cc83f0c52 0x14c415545218a6e))) (q (q (w 0x14a622486308a4f 0x210229bc2550c61 0x1ce22bac2f705fe 0x10f441f847b05fa) (w 0x18ec1238575054a 0x18aa2c3c62f00e2 0x14d62cd84cd0a6a 0x161e03885870a51)) (q (w 0xecc038843d0e49 0x15d42c382f5076a 0x1124317863b048e 0x1a941a8457580e2) (w 0x163615b82aa8b0f 0x163e1fa83f30e79 0xeec4138565103d 0x165e1b688268acb))))) (q (q (q (q (w 0x9fc1a585650971 0xafc15544b98c7e 0x3142a085ad0a62 0x1fe41b1862b104e) (w 0x1e5c413456584fe 0xaac2f1852d06da 0xecc15b862b017a 0x18c4320827f0aca)) (q (w 0x18fc3fc8449087a 0x15962ba80710182 0x1f0c23c83bb103d 0x209c19985410aa2) (w 0x18ec317883f0972 0xd8c060863f04fe 0x15942ba82410c52 0x1c422486310c82))) (q (q (w 0x4640fe81e88973 0x15842cb840b0bc6 0xafc155852d0f2e 0x18a431588190b5a) (w 0x12e413f841b107e 0x1c431f84490c62 0x12e606086410aea 0x11642a8c7bb099d)) (q (w 0x12e421e80708acb 0x4400387608973 0x10c42a14599801a 0xe3426e81eb03d2) (w 0xe36314883f08e2 0x15d425c86470182 0x4f408785988973 0x16a607a87f68b3f)))) (q (q (q (w 0x189c314809b0ec2 0xdec1ad82ed06be 0x101a2f5c2950bc3 0x216429683bb0ac2) (w 0xd1c13b82e90556 0xafc120863b0bc2 0x112431884610766 0x191c20d88190b5a)) (q (w 0x18fc2f583b7071a 0xdec315843d0c82 0x6c2038c0710182 0x189c41f8071038e) (w 0x7fc26e40718c56 0x12e403886348183 0xbac18740718aea 0x89c02e808c871b))) (q (q (w 0x2360e2862680bb 0x12a418d85c700ba 0x190431882d7049a 0x11a43ae84cc80bb) (w 0x12a624183bd0836 0x18fc31e844500b9 0x18f424182df0952 0xc2c319405d8c82)) (q (w 0xbec1b1805d0973 0xe2432382f70602 0x18ec12383790c6a 0xec403886430c5e) (w 0x1e9c297405d8c56 0xef4167830188d2 0x18cc16f843b0c7e 0x18f403886430616)))))) (q (q (q (q (q (w 0x190c24182f705f6 0x1741c4864700e2 0x91c1bc86350c8a 0x18fa02ec62f0c76) (w 0xc2c319843b059e 0xb7c1a745618c7a 0x15663bc85588aeb 0x30c2e380770971)) (q (w 0x91c17d83b905ee 0x18ac02e862f0c76 0x1334352834c80bb 0x18fc318841b04fe) (w 0xaa22f0c4430892 0x106c13f84cd0f1e 0x17ae221863e8553 0xc1c31882490552))) (q (q (w 0x178416f863304aa 0xadc323836304ab 0xde431a82f705f6 0x1c432186450906) (w 0x18ec12383890c8e 0xaa6320805d0c5e 0xb7c15f85370c65 0x3142f082550b5a)) (q (w 0x191c24183b90c56 0x1c4321864506c6 0xbdc17d82a90c82 0x91c1c483790c6a) (w 0x10f402e862f0c76 0x208c260405d80ba 0x18ec12382ff05f6 0x166202ec05d0c5e)))) (q (q (q (w 0x95631d81d103aa 0x1ce2154c5310b19 0xe26222837980ba 0xed229bc3f50e79) (w 0xdb4254458d80ba 0x11c623884da8953 0x2f42f184a90c8e 0xc1c16d82f90c56)) (q (w 0xde422482b30c7a 0x190c1d982d30c66 0x18bc31d824700e2 0x19142c6864100ba) (w 0x12ca1bcc3890c7e 0x103c319438989d2 0xcf6195833d081f 0x18bc31d824706f2))) (q (q (w 0x12a63d9846886f3 0xb3c1de84830601 0xb5431f863d0c8e 0x18bc1db843b087a) (w 0x190c31982df0c76 0x91c2c6832b00e2 0x191402e862f0c76 0xaa42c042cf86f2)) (q (w 0x135c323848308d2 0x9fc1de82db05f2 0x117431f863d0616 0x1c4321843b087a) (w 0x18cc1d987cd0c62 0x18ec123805d05a6 0xef431f42a98c5e 0xcac169863285ab))))) (q (q (q (q (w 0x18bc31d82470552 0xaa63228379059e 0x207a167c4430c79 0x120c1de87370f42) (w 0xc06224863c85a7 0x18ca195c2e30615 0x171c195837980ee 0x91c19e83b508c2)) (q (w 0x18d402e862f0c76 0x107439e42a98552 0x4f40b8432b883e 0x167a19ec2270446) (w 0x130411382230942 0x18ac31381c70986 0x7ec112441d8c76 0xcec20e44a182ce))) (q (q (w 0x18bc31d82470552 0x13a620d8454883b 0x16361d9843b05ad 0x18ec123833b00ba) (w 0xaa420e85690c5e 0xb7c254459f888a 0x20ec2b086330a5a 0x12f41de848105f2)) (q (w 0xb5c21e845f0c7a 0xcec03886430766 0x15a4317863b048e 0x14d416f84ee8953) (w 0xc1c1de84810c66 0x106c31e85530fde 0xecc32084490566 0x1c432184a90f9a)))) (q (q (q (w 0x18ec123833b00ba 0x18d420e82a90c5e 0x11c2159c59f0c7e 0x1741598647093a) (w 0xaa4317863b048e 0x206c22f87d28567 0xcec1d9858d05ae 0xac42a9835a88bf)) (q (w 0xecc22f87cd0892 0xcec02e85690566 0x18bc31d82470552 0xdb41a7405d883a) (w 0xac60d283148553 0x2082159c7a70a7d 0x7f4314434f838a 0x117e00f830e883b))) (q (q (w 0xac626b82b109b9 0x5d2238c63b0b31 0x9fc1a941758a66 0x12a615d82aa893b) (w 0xe4e1c98395048d 0x15b426bc7910555 0x14d617d88068a67 0xac22a9c75f0749)) (q (w 0xb6c1a942b18a6a 0x116c07f84b08a6b 0x106c266456187ea 0x135e26b85448b1b) (w 0x64625a81910921 0x124624c82e508ed 0x11e20c8c191095d 0x135c1d444998936))))))) (q (q (q (q (q (q (w 0x167e104800c89af 0x13422aec4e70ab9 0x120c2c645e1906e 0x26c143835e8b1b) (w 0x18603080888bff 0x6c2301c1ff03d9 0x25c0f5460b8792 0x190415d82ac8c2f)) (q (w 0x186e04981ec8c33 0x194178461f8252 0x934182462186be 0x7ec09181ec8d4b) (w 0x149e29385408d53 0x91a355c17f035d 0x12fa1c1c3870706 0x94c18643878902))) (q (q (w 0xaac3a184588d5b 0x1ace0e382208d5f 0x622368c75b09a5 0x1c960da81b3032e) (w 0x1ce619b832d048d 0x1c9a3a0c2ff0af5 0x1302393c2fb053a 0x18841ad4743878a)) (q (w 0x127c0e084be8c43 0x10a410284dc8e9b 0x127c10084da8eb3 0x7b403181868eb7) (w 0x110c173476b83d2 0x138c281811a8ee7 0x1e3e0be81b48f03 0x130a3cbc1a50789)))) (q (q (q (w 0x1721fcc3f90396 0xf123d0c23f0482 0x1d823d3c3ff01ba 0xb7c35247cd82fa) (w 0x1f4e176847e8d4b 0xd6a3eec2db1059 0x7aa3f8c2a30532 0x10ec30c47fd82fe)) (q (w 0x93418285390a62 0x4cc16d84430c7a 0x13a615d84e88a73 0x136230cc52b0ad9) (w 0x7ec1104807885a 0x203e0bf81b09013 0x142a40cc10f07fd 0x10a426c481d89ca))) (q (q (w 0x20e61ce8458906f 0xe92420c48309a1 0x8dc29247318e62 0x149611f8398846f) (w 0x88a422c24907b9 0xbac1854847838e 0x216e0b68470909f 0x12d242bc77910ad)) (q (w 0x141c2c2485d8e62 0x217e17a82f28b0b 0xfcc210c4210751 0x9042114861858a) (w 0x21961ce845a90c7 0xc12433c2c90e96 0x60c0f5430585be 0xccc1bd862090d3))))) (q (q (q (q (w 0x5cc0d747e78fce 0x21b624d84da90d7 0x136242dc16710b5 0x92c156486f8282) (w 0x18e4244848b0656 0x13ac22a85fd0c5a 0x190c3ee81328913 0x9c41b284d10912)) (q (w 0x151c3bc85450f22 0x152c27584e90c7e 0xaec1f683110752 0x14e417486328fbb) (w 0x134424486430266 0x18d420e85e306e6 0xffc0f880f90fba 0x54c22182210c7a))) (q (q (w 0x1de4274845b0c7e 0x152c2a3879109d6 0x190415d83a90a8a 0x12ec13883ed0622) (w 0xdcc36883a48267 0x7c420e85e30913 0x18fc087841b0442 0x1904224844507fe)) (q (w 0x14e409986308a73 0x9c418886370c8e 0x7e423841338976 0x190a29cc8090977) (w 0x106c2f546d1907e 0xe942a3877909a6 0x10742f183730bd7 0x43c089822103e2)))) (q (q (q (w 0x191c32083fd0806 0x4cc13883110c6e 0xf140ce87f28227 0x18ca099c32d097e) (w 0x110c31e813310a2 0xaec323841b0c7e 0x12fc17e83c48267 0x15143c88132865b)) (q (w 0xea42a584eb08b2 0xaec11081530622 0x20fc3c141338c82 0x6bc31343fd8c52) (w 0x11c40818403907e 0x4cc25f849707fa 0xcb2099c2210c62 0x88405d817101c2))) (q (q (w 0xe1c26643fd8446 0x1de4222863f0836 0x178c1b983a50a8e 0xc44323864107fa) (w 0x106c222863e87fb 0x1d2c2a584eb08b2 0xff40b585ad0592 0x54c18886470c82)) (q (w 0x20e43a543fd8442 0x59423847dd8592 0x106c3ee85ad02d6 0x12fc24b84450c7e) (w 0xc44323864107fa 0x18dc099822102a6 0xe1c26841338226 0xf1425f43878ef2)))))) (q (q (q (q (q (w 0xe941c3854687fb 0x191c20e85e306e6 0x17821c3c31103e2 0x10742f185e186e6) (w 0xe1c09947f383e2 0x44e21381130c6e 0xaec1f788650751 0x111422186310c7a)) (q (w 0x7d439e41338622 0xb141fa848d070f 0x115c26684d30582 0x151c275877908b2) (w 0xdcc0c583a50a96 0x2ec0b285e308e2 0x18e43ee85ad02d6 0xb060a985fd0c5a))) (q (q (w 0xb0420d81330c7d 0x18dc110822302a6 0x178a41cc6450622 0xf72428c373083a) (w 0x139c1258555019a 0x18f425a80ff0656 0x111422184510c62 0x17f431686390266)) (q (w 0x106c31f841f0622 0x1de439684d3019b 0x15142a385490e52 0x123c2468373074a) (w 0x10743f985e30906 0xc4431b883903e2 0x7dc26840ff8c8a 0x13f4195851506de)))) (q (q (q (w 0x1cb425985610372 0x151c2a484eb0ef2 0x171c164874b0a96 0x29405d80b90b5a) (w 0x107c2fe862d0c72 0x32a099c48310c2 0xb84234846b05ba 0x139c27185550a1a)) (q (w 0x7cc1fa80cb8656 0x1cb426884af0e6e 0x151c2a487a90ef2 0x178c1b983a50a8a) (w 0x18e424188610266 0x107c20d85fd0c5a 0x3a41dd83de8267 0xb7641f840308f2))) (q (q (w 0x16b207fc0ff0c81 0x6f43a5847102ca 0xc44170c10b0c4e 0xfbc167436f844a) (w 0xdbc2a4872d096a 0x14a2167c1b70622 0x152c27584590576 0xdbe3a9863d0836)) (q (w 0xc44167863f05c2 0xb3e1128153036e 0x14360db831110b9 0x1432294c4830711) (w 0x17ac31e450d86e6 0x178c1b9850d07de 0xc4416781f1083a 0x8b408c8408859f))))) (q (q (q (q (w 0x110c28081e90c7e 0x190c06684e3107e 0x120c247848d025a 0x12d4259847107ea) (w 0x157c39681bd0386 0x1524313863d0e52 0xb243a5882b0a8a 0x18e405d85ad0c52)) (q (w 0x8640db83110bfa 0x33616780810b8e 0x9f6204827d0235 0x140c291822d103e) (w 0x7d427184e70a02 0xcac22184d30c7e 0x120c247848d0c7a 0x12cc1f783f507e6))) (q (q (w 0x157c3bc872d096a 0xe942a285470a92 0x18e406685e306e6 0x6dc18885fd0c5a) (w 0x134c22884b4819b 0x7dc1b884d2859f 0x139c19585150a46 0x123c246812d09fa)) (q (w 0x12cc23883f507e6 0x1cb40de81c3096a 0x151c2a486270ef2 0x29405d85ad0e96) (w 0x6dc2fe862d0c72 0x191406680fe89fb 0x18dc32386410226 0x123c246832a819b)))) (q (q (q (w 0xfd41f980ca81ff 0x12bc39b81f503e6 0x120c268858d099a 0x151c3bc85450f52) (w 0x1332065c5490e5a 0x12d2089c4830266 0x18fa280c3f50376 0x10c149844304fa)) (q (w 0x100c321427d82b2 0x40c26286450906 0x18a40fc8471021e 0x12041118227027a) (w 0xb141f9845a8527 0x1de414984d0858b 0xe9411181f10a8e 0x120426086448527))) (q (q (w 0x1de422d84d1095a 0xe9c2a5854709d6 0x11c40b585ad0592 0x4f40a9862903f2) (w 0x214414981f1044e 0x18fa149c6410446 0x106c15d850d90aa 0xfb428ac45708b6)) (q (w 0xe942a584eb0986 0x20fc0d8456182a6 0x44c41cc6430bd7 0x1de431385610c8a) (w 0x190411083a50a8e 0x191c31b80cd0526 0x3bc16e863c8ac3 0x3e407f840307e6))))))))) (q (q (q (q (q (q (q (q (w 0x18e431485390c4e 0x190c24085fd0c5a 0x120426086450226 0x7c410d87f309a6) (w 0x151c39487790ac2 0xa4c32083a50a8a 0x44e3238637019a 0xb762a584eb0a29)) (q (w 0x59423881770361 0xb741d382c90b5a 0x189c26183ed021e 0x134216ec1530c52) (w 0xfd4256832b03e6 0x13ac3bc845b08b2 0xb241d3854b0a8e 0x208405f85e30b5a))) (q (q (w 0xc7419183270b8e 0x8840a982dd0c8a 0xb762fe862d0c72 0xc7626884810981) (w 0x5cc22282d508d5 0x42420181af0c86 0xfe426184810c7a 0x18a429c86271022)) (q (w 0x1d7c1d382bb0c62 0xc742cd85a50f52 0xb5616e821b03e2 0x1de426880ff09a5) (w 0x14e41d380f90a8e 0x2fc2d686290592 0x191419183270b8e 0xb740f8821b05aa)))) (q (q (q (w 0x17f431686390226 0x18dc06682930c82 0x4cc16041138c8e 0x43c2618645064e) (w 0x20fc09b864302e2 0x88404b81eb03da 0x2e420e85c70c52 0xdcc31a85e30176)) (q (w 0x1904149811306ca 0x33606686370c8e 0x12cc2d680ff0fb9 0x1cb40b28501058a) (w 0x152423885c709d6 0xe940de81c50a96 0x17f431686390c4e 0x3fe0858153036e))) (q (q (w 0x18f4221836f0c7d 0x152439684b507de 0x109c07f86448227 0x7ec12a40ff844a) (w 0x1cb416741338c52 0x151c2a481130ef2 0x4cc32283a504ab 0x3fe0db80ff03e2)) (q (w 0x208c322811305c1 0x3fc428822502a6 0x171a07fc1b70c82 0x109c3228327011a) (w 0x8b413e40ff81fe 0x1554291850b0a06 0x139c27284e30c7a 0xfbc1f98453091a))))) (q (q (q (q (w 0x12d4259810108a2 0x1cb409880cb03e6 0x152408985e30abe 0x95427e85450a96) (w 0x17f43168639074a 0x19140db86470c82 0x18dc06680ff084e 0x109c32241138c8e)) (q (w 0xdcc2f184fd0267 0x33407f86410226 0x4ca07fc6470c6e 0x2342e380ff064e) (w 0x7b2066c637019a 0xcd418640ff824a 0x4ce3c8883c8227 0x8b61f983f50655))) (q (q (w 0x9561c7838b048d 0x196c008800d0ed9 0xa4e1b3882c84fb 0x11da13ec00704f9) (w 0x1f6a160c2fd05ea 0x148435242c585f6 0x5ec0f442cf85be 0x6462c2819085ab)) (q (w 0x1cda13ec65b04f9 0x60c3e942dd8e5a 0x11e2170c64f0eda 0x9f218ec17b092e) (w 0x7a2191c1fb03f2 0x16ba1b7c1ed00c6 0x9f21c5c661057e 0xc21fcc1cf03a6)))) (q (q (q (w 0x12f2018c0830222 0x1e9c3f740838e82 0x15f423444038af6 0xbee17d835c884f) (w 0x11a2228c57d08d5 0x91a229c7370f6a 0x66410a42fb85f6 0x217c18644e3827a)) (q (w 0x13f6133822e89cb 0x12c2281c30f0616 0xba423f450b8e5a 0x11dc0ce847e8a2b) (w 0x94c1c0452185d2 0xb6c240830f09b6 0x14e61de846f08d6 0xba4290818508fd))) (q (q (w 0x15560aa80d6830b 0x6ca17dc81505f5 0xa8c1cc456181e6 0x1c1a2c2c4db09b2) (w 0x59c40446a58f36 0x9c4134830c8e83 0x10343d2846e8f4f 0xc2c00f84fc8f4b)) (q (w 0xd2418544fd861e 0xbc417b835e8f6b 0x1ebc26747458e8a 0x1cee39d858c8f5f) (w 0x1ec23e9c0e90fd1 0x153201fc03f0082 0xafc22d40418926 0x15ce15d85728f63)))))) (q (q (q (q (q (w 0x1f6226bc2bb09ad 0x48c20b47d98506 0xee4058839e8fb7 0xd0c34147e98766) (w 0x172c32486690cea 0x46c26a85088fe7 0x34003850e8237 0x14d440b44d58e0a)) (q (w 0x10641b180c08a13 0x57c0ad80068a6b 0x57c0ad853c9047 0xfe4061876e907b) (w 0xfe60e283c10cae 0x19e400680070c0d 0x149e29383508edf 0x19fc428c27f057e))) (q (q (w 0x217622384410cfa 0xf0606183c10449 0x206a416c3171059 0x1d642518431089a) (w 0x195433384db09ba 0x193c1b1836706e6 0x15123acc11d03d2 0xeac1d387750266)) (q (w 0x19843ac82bb0cca 0x112c22086510cba 0xfe42f285af089a 0x89405f80b90102) (w 0x7140db827d03f6 0xf040e981d7039e 0x443b74081811a 0x7140408648811b)))) (q (q (q (w 0x7140ad827c8103 0x189c04081d3039e 0xbdc1794081838a 0x14cc3eb413386aa) (w 0xc520e7c2bf04fe 0x75e26e84d905fe 0xf0613f85870fa1 0x12c21fcc7b70961)) (q (w 0x1f4c23545338f5e 0x18222c3c3bd07be 0x4740928065000e 0x205c0bf81e903d6) (w 0xf2c34a85870d32 0x161e3438691088e 0x1c3acc0110c11 0x1dbe348811d024a))) (q (q (w 0x162439487a90b0d 0x1a4a2c3c3ef0962 0x6dc2c3c5870896 0x6fc0e481cd0d36) (w 0x20432586690c56 0x217e225862a8eeb 0x1a2c15f824d0e9d 0x12c00f880d0b66)) (q (w 0x182420c8431077a 0x111c01a84d90d2a 0xfbc43781510146 0x1dd4240885f0d26) (w 0x5fc0d5853d0d32 0x1a440f4836f03da 0x1dbc0e6869b0d0e 0x18ac32581bf0392))))) (q (q (q (q (w 0x1d623a7c0810cd2 0x1d663488007001a 0x1d3c3bac4410d2d 0x1d643158669040a) (w 0x20432581bf0392 0x11042c386968e9f 0x7a40bf86990906 0x1dbc0e6869b036e)) (q (w 0x6fc0e4862b0cd2 0x2043a7869d0c96 0x106c1f785328393 0x11e421583c88b0f) (w 0x2196223869490c3 0x1204241854d0d31 0x1a5434986970b0e 0x111c22584410796))) (q (q (w 0x1d3c34e81c903e2 0x73434386690d36 0x2040db862b0c96 0x7261b283c08103) (w 0x1cf20e6c7310965 0x67c0f4473183e6 0x21c639483de8e9f 0x1daa416c2df1059)) (q (w 0x1f2418a4873840a 0xa8c22084228f93 0x1d5426d84d90256 0x1d3e0cb874e8eab) (w 0x416085810502a1 0x1b1a3e4c7c904b5 0x17ea43ac2bd0592 0x11e22fdc36506ce)))) (q (q (q (w 0xb2441548778796 0x8c19b803090f3 0xd9c2f34031861a 0x112c28143378cea) (w 0x1f5c283855490f7 0xa2a280c50107e6 0x1e922aac361102a 0x11ba3d2c55f0f52)) (q (w 0x9dc16d840d0afe 0xe9c1b1835f06ba 0x15fe1de87a50a8a 0x1a3d2c0f10369) (w 0x1ed243ec1d103aa 0x1ed611e824105e6 0x218407a8415077d 0x21fe0bf87f703d2))) (q (q (w 0x17ec2f883730ddd 0x170c24185be8bf7 0xc9c24181cc9103 0xb6c18887ec9107) (w 0x221621e83be8fdb 0xdb429448878876 0x178c32386450c86 0xed43fc839e9113)) (q (w 0x222e1de865c876b 0xfc4156879104c5 0x116a131c2b90052 0x1e442bb82ad04be) (w 0xa402c84f109e6 0x7e4111425f857e 0xfc60a4874e8573 0x49c278c2a30845))))))) (q (q (q (q (q (q (w 0x89a279c4db09b2 0x2042bbc2230efe 0xee23bfc64b0b92 0x8fc1cf488d8622) (w 0x17ec2f9488f847a 0x17ee0ea82268be7 0x136a448c0770ca5 0x192a278c4d909e2)) (q (w 0xfc431348938aee 0xc441b1873a87e3 0x1cee24183b9076e 0x7e411283f11125) (w 0x110433043f18c96 0x1cb426984b5045a 0x123c2a385490ef2 0xdcc0e683a5091a))) (q (q (w 0x1964300864d064e 0xdb43ab8654845b 0x1d5e32d864f06c6 0x115425a82b71119) (w 0x168c2d084eb0e5a 0x21dc0f087570fa2 0x106c24084830cc6 0x197432f858707de)) (q (w 0x6dc327844b088e 0x19940fe85e503e2 0xc8c22086610bf6 0x195c313864b044a) (w 0x17942fd8665045a 0x8940f881fd0646 0x192c3bf8627036e 0x892116c64b0aee)))) (q (q (q (w 0x192c116866703fe 0xc8e0af827c845b 0x189c1f8822d02b6 0x9c43ca422d8c96) (w 0x130a1f8c4bf0982 0xf1417e823f0f2a 0xca4195457787e2 0x115a2fdc1bb0372)) (q (w 0x7fc110475787de 0x27601d809c8eff 0x1006232843d0801 0x189a446c1d50efd) (w 0x1e360bb81970f1a 0xf72449c09706b9 0xa403f4427884e 0x88427381b70a46))) (q (q (w 0x1cf2014c15302ae 0x71c404473d804e 0x1e7e3cf8636912b 0x225e341831b0b95) (w 0x175244cc1c70985 0x1bea2eac3170636 0x17562ea85dd0632 0x174e36783270ba5)) (q (w 0x57c44dc1c3044d 0x9bc22083fe913b 0x8fc12082d6913f 0x20c2bd83b305af) (w 0x17542e986da9143 0x228e0ce81ae8ba7 0x91a350c7890d41 0xd541bd830704d2))))) (q (q (q (q (w 0x133a134c3b30a3a 0x156c1ef451d8eba 0x15641ef455b8b02 0x56c10782208ab3) (w 0xfbc19585328ebb 0xf1e11a83c68f13 0xf0a1e5c2350795 0x19409943c38282)) (q (w 0x1e561ea87948267 0x203229ec0110a79 0x1d9c40d480d8012 0x66e0cd88589037) (w 0x46a0bac22b02e9 0x1e6c1f8411b8192 0xcae1e7832a8457 0x1f9a131c24b04c5))) (q (q (w 0xba417d433b8676 0xf3e004853885f7 0x21ea1f8c0e70a79 0x6643c64539889a) (w 0x98e19482628a7b 0x20223c6c0770b91 0xd5c14647e78f46 0x19e4046428d8076)) (q (w 0x10ac2098478811b 0x192407887248827 0x11e616f82928857 0x21660b081630715) (w 0x16b431b82bd0c61 0x154a43dc441087e 0x8822a9c59306e6 0x6640d84593837a)))) (q (q (q (w 0x70c0de8470914b 0x624002869e914f 0x22a6117830c8313 0x22ae2a387790fa1) (w 0x6cc456c0f30455 0x1c441f78722915f 0x9462ae82509163 0x21022aec8a70445)) (q (w 0xfbc38f42d185a2 0x4425348b38e1a 0x57c0ad8823001a 0x1bfc34981bd116b) (w 0x34008851a916f 0x71c45cc707000e 0x22ee085815b037a 0x1f7245ec7d70d39))) (q (q (w 0x120c36e48bf8836 0x9fc20646d98db2 0x230619381cc881b 0xba461c2f90615) (w 0xaf4399427584ea 0x231604781ea8e67 0x2252463c1ab03d1 0xbf43cb416782ce)) (q (w 0xfec3598899097e 0x5fc1f8816d111a 0x59c0e3879b0a7a 0x6c422086290c4e) (w 0x59e2208627038e 0x3843cc854303d5 0x14f40d8454383f2 0x110431381bd0c52)))))) (q (q (q (q (q (w 0x1e5e1be80c08a7b 0x7340db885b0441 0x191c40983270906 0x171c32286350c6e) (w 0x1104314825b0c86 0x1f1a12dc53d02ce 0x110442d47c782da 0x128445348138a7a)) (q (w 0x11043138629044e 0x229c313485b9026 0x1b440f4488d8882 0x142412d48c98906) (w 0x1514240809509b2 0xadc22e83a90e6a 0x6dc22086270c52 0x221c42d82190102))) (q (q (w 0xe643e2825a88bb 0x16b404a80bb0a12 0x8fc25a87330b12 0x119420083ed047a) (w 0x38c10c81b70c4e 0x171c193845d110e 0x18c413f86370102 0x223421d863f087e)) (q (w 0x18d4314881310b6 0xe660b384410c8a 0x10b40f4817f04b5 0x20431383990276) (w 0x18a442d888d0432 0x1f841bc425b8882 0x10b421788010fd2 0x18bc3d087f50276)))) (q (q (q (w 0x1204285439981c6 0xe7c41384d90a7e 0x8f413883b306c6 0xe64232840107da) (w 0x96c05e87a10fea 0x18d42e3843f0c62 0x18a431786450c7e 0x10ec40981670882)) (q (w 0x216c10c8081036e 0x218212dc88d01c6 0x2024238439982fe 0x14f4220862904b6) (w 0x165c165425b9026 0x120c268859b012a 0x3bc1df42cb86da 0x1b441cfc6ab0826))) (q (q (w 0x191c2f182cb0c86 0x70c322863f0c6a 0xe7e0bf839e8597 0x1dfc0f8841d0595) (w 0x10ec12d81c30442 0x59c22086270c52 0x189a12dc8130a7a 0x10be22082cb8366)) (q (w 0x133c16d84ef0b35 0x10de20c84370fe2 0x11ac22ec1730361 0x1e843fa44ef8f52) (w 0x166c26883730c6e 0xef421b846509de 0x178c321863d0906 0x18bc322863f0c8e))))) (q (q (q (q (w 0x189c217810901de 0x20243bf825b02ce 0x88420e81f10c52 0x10ec06f84411026) (w 0x107421d839e883b 0x1dfc29e81670c4e 0x11c422088130c52 0x14f422086291012)) (q (w 0x1f24403439f9026 0xb6c25c441d885a 0x1ea41ee8469049a 0x120c25885890e52) (w 0x191c1cc8643077a 0xfb413883b306fa 0x18c423284010c7e 0x1fd421d83bf0c7a))) (q (q (w 0x204c3d0843d087e 0x38c0db862904b6 0x189c1cf81c3111a 0x59c22086450c5e) (w 0x2184091888481c7 0x21ea200c17f03d2 0x7341b985e30176 0x100432184830e6a)) (q (w 0x8640db86290c8e 0xc9c313888d10b6 0x59c32280e30c6e 0xe7c04084410b8e) (w 0xd8c24081cc8803 0xc9c20084dd100e 0x8640db80e30c6e 0x59c322888d10b6)))) (q (q (q (w 0xe7c04084410b8e 0xc9c1b981cc81c7 0x1cc019811a8803 0x16043e18409080e) (w 0x10f431e83bd08d6 0x1b443b08483002e 0x18fc323809b02e6 0x10b440081e906de)) (q (w 0x38c20c813b084a 0x4b431686450b8e 0xe7c0408219111a 0x18a40b3885b04b6) (w 0x1fb43f840e38882 0x210c25841678626 0x18f431883ef057e 0x59c2198443088a))) (q (q (w 0x12ca12dc4190c82 0x1684185872d0622 0xdb403b84cd0c66 0x5cc12d863505e6) (w 0x191c07181e906de 0x178c31481fb0f42 0x119c06285ad017a 0x189c453813b0832)) (q (w 0x18c4428863e84b7 0x18fa1cfc4490886 0xd442c682770fb6 0x16242c580950ef2) (w 0xb9c31e83ef0962 0x18a4233836d073e 0xb9c1418416884b 0x51404d8443008e)))))))) (q (q (q (q (q (q (q (w 0x10b60fd81230d52 0x92431882bf0559 0x18cc31e830d0892 0x12c4188831b07de) (w 0x16843c8872d0966 0xca429b442f8b36 0xa221bc4b30962 0xafc02a805700f6)) (q (w 0x115c130873c80ab 0xecc188802900fe 0x13ac02a8631059a 0x16542c884f509ee) (w 0x7cc05380a9086e 0x133c1b1837506ee 0x18fc20d842f099a 0x96c2128635085a))) (q (q (w 0x191c071864108ce 0x18b431c85fd0c76 0x7ec09687a10c5e 0x8743148627114e) (w 0x3142d680bd0bc6 0x48443f87608053 0x11ec0f581e900ca 0xa403dc6430da2)) (q (w 0x7ec25587a10792 0xa63148627114e 0x1fe39d82b70fad 0x18fc20b835708c5) (w 0x1fe3d0863b00fe 0xc2c12dc38f0fc1 0xb7c2f18633016e 0xeec03f8635084a)))) (q (q (q (w 0x1bc236846b05b6 0x7a41b781730da2 0x18ec07186411002 0x6f403c87a10c5e) (w 0x50409f813702a6 0x7ec11281650b5a 0x1ea431388a70c52 0x1be2c884eb0b12)) (q (w 0xee43fc826500b9 0x12cc188831b0c66 0xa6323802900de 0x11c4037c1030365) (w 0x89c111813d03f2 0x6c203fc6270c52 0x2de0d980ed0f9a 0x106c31a863f0bfe))) (q (q (w 0x133c238836306da 0x1de40f881f90712 0x5c209fc4b30b16 0x190409f822100de) (w 0xddc0f9858e827f 0x1334267845706ea 0x18f41f787b084c3 0xb3622284430c62)) (q (w 0x54c130841b0c7e 0x13ac09f812d1012 0x12cc2c585910ef2 0x38c32086270c52) (w 0x16b431686390bfa 0xfbc1808630827f 0x106c3eb8457057e 0x8da166c2cd0c7e))))) (q (q (q (q (w 0x15c01282290086 0x18c415f8059055a 0x12c41f7863d0892 0x15c427a87910e5a) (w 0x18e416685790ada 0x9ac01540258c5a 0x14cc1f6811707d6 0x110c31f83c70836)) (q (w 0xae0f880ef0d56 0x7bc1b6809b0c69 0x13fc3bc817309a2 0x18fc035858b0252) (w 0xfbc2c387890962 0x2dc001802b0c7a 0x20240f881f908e2 0x940a981570442))) (q (q (w 0x4fc18d83290642 0x2f406285e30b5a 0x38c320862900fe 0x18b431c85fd0c8e) (w 0x9601480790c4e 0xd8c31a83a30c41 0xcd441285291112 0x1aac04586430622)) (q (w 0x7f42388103021a 0x88c0f8813d03f2 0x18ec0408461044e 0xa625587a10c5e) (w 0x18a401480250b8d 0xde2012c6470c4e 0x5fc1e280f70666 0xd0c2e387a10f06)))) (q (q (q (w 0xff2014c1c701c2 0x374081810f0d56 0x7e406282228057 0xa4015847102e2) (w 0x6ca021c1c70f42 0x1e841e284bf0212 0x1dea03cc1f9038e 0x1e43558071067e)) (q (w 0x1acc44a81f908e2 0x189a021c1c70086 0x1564267407f8bd6 0x105a05bc41b077a) (w 0x42614387d90872 0x424179850306f1 0x5f40f081df0ec2 0x3b43d084450362))) (q (q (w 0x2dc31f80ef05ce 0x7c432180e907de 0x18a4077863d0c82 0x3b632286270c8e) (w 0x115412483ed07d5 0x168c3c884eb055a 0xafc084c4cf0b36 0x18fc1e386310836)) (q (w 0xb2a08bc4430892 0x11c42e3807f01da 0x202411381f90186 0x191401281b70442) (w 0x38c31486270086 0x1aac08b85ac81db 0x7e4238810302d6 0x190431481f1027a)))))) (q (q (q (q (q (w 0x1f5a08bc62701c6 0xfac15f82490c32 0x112431f83c70c62 0x40c08786ab0886) (w 0x4fe31381530c52 0x26c31a836d073d 0xdbc16580f50ec2 0x38c32086291002)) (q (w 0x16b405e85e30c4e 0x5c409b8223018a 0x88c06285ad027e 0x45e0718641022e) (w 0x191401281b70595 0x38c31486270086 0x116c163832a827f 0xe1c267422988ae))) (q (q (w 0x1cb439b85fb0652 0x8a42b785710ef2 0x6e41f7837506ee 0x1cdc19085fa8453) (w 0x15c43bc872d099a 0x106c28642378ade 0x8a411b84570f62 0x3b4081813e8453)) (q (w 0x171c0dd8228827f 0xcf405e80c30bc6 0x18b431c85fd027e 0x45c31e83ef02a6) (w 0x191401281b701da 0x18a431386470086 0x45e02980e30c82 0x5ac0b284bb0445)))) (q (q (q (w 0x3b408b85ad018a 0x10c3228025036e 0x9607186270c52 0x59423888a70571) (w 0x7ec453404382d6 0x10c076c227044a 0x4dc4644043818a 0x71c45382170c8a)) (q (w 0x19142418642822f 0xcf4081802b0d56 0x5c2076c0ed022e 0x120c322802b0052) (w 0x1e8402180ed043a 0x10c076821d1072 0x120c32240298f42 0x11c403f864300f2))) (q (q (w 0xa4110880903f2 0x18a43138647004a 0x120c03d402981c6 0x71c45382190c8a) (w 0x120402180ed0052 0x189c32387a1004a 0xe62012c0e30c52 0x1c22014c1c70796)) (q (w 0xae38387050906 0x146c35d848309a9 0xac003800d0022 0x1cc140811a8087) (w 0x14c43e182ab0812 0x1dc36d40798b02 0x1e423782db09fa 0x5cc20d83bd057e))))) (q (q (q (q (w 0x7a438787150d96 0x5442258447089a 0x56c096801701e2 0x1e635a811d03f6) (w 0x11e21980470289 0x54203dc11d1001 0x3b601a807f918e 0x1c6c2e080790bb9)) (q (w 0x204071848300f3 0xa042704117838e 0x1e44155807304f2 0x106c15f84550ada) (w 0x1b242ed848d04c6 0x22cc38685bf0e26 0x1c64358861d0e3e 0x11340288017022e))) (q (q (w 0x204071844b088e 0x7ec08e807f07a2 0x71c0e1804302b6 0x3b411280c5037a) (w 0x56c0fd811d00f6 0x71c0e180290086 0x16208bc025037a 0x55c01387b10e8e)) (q (w 0x98c148850701ae 0x111c4588711008e 0x113436682bf0896 0x177c2e18485090e) (w 0x1c8c31186b90e42 0x1ec07681170e3a 0x47411280bd018a 0x10c096815b03f6)))) (q (q (q (w 0x6f404080e307a2 0x9401481c3038e 0x12c41de87b6804f 0x1c8445887110e2e) (w 0xd6a08bc71d0e46 0xa8414d83b30fda 0x1e41bd8167028a 0x56c11280c501c6)) (q (w 0x7ec08e81e902e6 0x106c15f884280f3 0x16fc38986c90962 0x1e438c871f1166) (w 0x7a40238173022e 0x1404f844b088e 0x2040db80e300a2 0x1fc0138029038e))) (q (q (w 0x2f408e807b01da 0x940ad8225018a 0x11e012844d03f6 0x540f481f10b0d) (w 0x146c253851101a2 0xfc400680110d76 0x352028c0e7000e 0xf4c003800d0022)) (q (w 0x207c153845480f3 0x1ca42af84eb07ba 0xfbc25885890b22 0x1c2437f841b077a) (w 0x1b0c38187070e0a 0x111c22680510e02 0xa401380470896 0x6dc0de81c70386))))))) (q (q (q (q (w 0xfc2012c02501c6 0x56c404402782ee 0x1c7424187188053 0x17e41b686ec808f) (w 0x1e640a3822080a3 0x1eac22b407b83f2 0x3b61de83ef08d6 0x7da08bc12f0f01)) (q (w 0x98408dc4fb0a26 0xfd43d4859b099e 0x4be2c084eb08ae 0x11642bc84f500ad) (w 0x2f432b85af0592 0x7d409a85e50176 0x19241168131083e 0x15e32580e30cc2))) (q (q (w 0xba40fb818b030d 0x224c28b81eb00ce 0x194c32a8507012e 0xc7c1b1836506e2) (w 0x1d2c1d38319064a 0xb2432c864d03e2 0x97424582508263 0xe0c2bf846d0b1a)) (q (w 0xd7c33182db06c6 0x9dc0ab87d506c2 0x106c20587d708aa 0x46409381730cbe) (w 0x25c0f681eb0f96 0xb2432d86590c02 0x55c0c9811a826b 0x46e20d87d7099a)))) (q (q (w 0x46c09fc4470cbd 0x189c09a865506ca 0xb2432c860103e2 0x13ac2a287a90abe) (w 0x4c42a387790a96 0x2ec2d780b90b92 0x179411680bd0cae 0x192c071866100ae)) (w 0x2e42e488910c92 0x1924116864b0bca 0x237 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(18,9298172429181195329719),(19,8412557571359201657000),(20,869297544769167533),(21,1135043461781430389),(24,616559126632667573607080247431),(31,16616688715103144019930474951534026758),(32,9335174031210079281335),(33,76171477310752275358351477),(35,9298249016208954138736),(40,9150566931049000927325),(42,115198979169087870541229536758169298569063942894722805207872446476),(43,100063947235373),(46,123708749971630),(48,65289816507437976481112200),(55,101167352127657),(56,133605763907758),(60,124806650757288),(61,58337570707452373950128295),(63,465521978879489530049099808910),(64,1515673),(65,76171514204269013838307544),(70,102266662387880),(72,86322065752154),(74,3383643),(78,914332989407846546),(80,539802914745270831757384581259),(81,1572942),(91,2535588437306359771240771785031718),(96,1139540462862344379),(101,480499473734255572127530993747382554083357),(102,1135039062526664878),(103,873790146729820294),(104,873792345753075846),(105,873796743799586950),(106,124804368777350),(107,14905419600110310195234),(108,873793445264703622),(113,1974465),(115,107214464712872),(118,2454458798891753094050231674617904),(123,1121530462130938039),(127,846779546028163211),(130,833262149740863630),(132,38386042613893747362376040610110496828),(137,123709488152729),(139,30225396227353544740847626),(141,100063947235356),(149,1053937981860438154),(151,4136958395617817537554577163590864634114310178),(153,133055739748507),(154,19084657644379352453679459430247731454170429573225673098887185),(159,12215246954),(186,282280555275775397087943393298),(193,8965991420966902775942),(194,73450582456316567458594962),(195,1089971177462849682),(196,599232499111751435999570624679),(200,511805285337479959051515661745160391819330),(202,130870499888155476302905364),(205,9298276039463033012434),(228,37783101309056312618377276),(230,4464634536726975152184),(231,37783101309053013277933585),(235,9335169527061367193780),(236,229254281969738),(277,9187577558973266985127),(278,12550848672),(279,1035941177416278150),(298,8412728729037172129949),(301,68917073748281861346967709),(303,4169319985164316778513),(305,4464575980034939101201),(306,14430118089),(308,38718390323764521716186893381057134747),(314,1049431082355728518),(318,100067639132328),(322,106115221553213),(324,981897982156300426),(325,1053955576194228362),(326,1053963822531436699),(327,1053962173398212746),(329,436899197540253725),(340,1558314196654506013),(344,9335169527061367455961),(345,3039579),(348,869297544769216672),(352,133605831155925),(354,68917073748282960992862402),(359,34760417753075723381891146),(360,2535600817009057893944520178597948),(361,309521584070648513799190675530),(362,1094478076094881962),(363,1080981022584717456),(366,15532703509397612847192),(368,73450582456301174027010182),(375,981902380739747986),(376,1089988771796639890),(377,1089990970819895442),(381,601707775945064151078778978458),(386,12618090910408166268998),(393,130307229155533),(394,1117027414004367540),(398,1121529913046163637),(401,7121262966551994556588),(405,2535581007851665260734022372622370),(406,76171514204269013099806900),(407,8412692696941886718105),(411,1008908581582119003),(412,133605831188693),(413,616567287988934789903635005634),(414,72542670448848202592682128),(423,869298094457725081),(439,103366643761299),(448,9335079443522806939842),(453,1080963975791386703),(454,133605092802707),(457,9335079443521531822237),(460,76171477315281164759933111),(461,1135030266232520860),(462,3023201),(469,299615645461932318731236999185),(474,76170628652458287555674268),(479,15705358563),(480,37783101309053563839307836),(481,130307833077937),(482,1135041812513849524),(483,16242262243),(484,1135043461982617785),(485,1859759),(487,503659944503287296246762243224889155444786),(504,1026919683100868776),(507,7121285487298574753916),(508,36574286205938771480215602),(511,1080992019110232232),(512,37783396497493886268317721),(513,5111783787408652626005325860470984),(518,13355924648408021327914),(519,14362722456),(521,9298276039463032750258),(526,76473708765689468830515373),(528,4464634540575601393744),(529,1080994218401956012),(531,35063091988392191936053318),(533,1089973376150290567),(537,1135039063399416012),(538,1026940026280878283),(539,34346637830270525305691522727291511717613986398233),(552,1616856045618741298),(553,299616552599090951114170499154),(558,12349530163),(559,118211594018951),(560,123706736386201),(568,98967724851368),(570,1117027414004408500),(572,4243188036150737166365),(580,4612172460519363936285),(584,1139544311555875029),(588,1139544311555596466),(590,1558304301049856079),(592,1085473625619144864),(593,136355885244595),(594,136355885326525),(595,1035908187906162790),(596,1504264404458922058),(618,8929034874177625145458),(619,508960090113040458),(625,9298023808193931911324),(626,8929206034605851328658),(627,15089887040847405711394),(628,111225787599529900205940815),(629,3481969),(630,235851754471504),(632,9335151511563211866284),(633,626471413208682846405227020459),(634,3547409),(635,3547417),(636,3547421),(638,1035946125889749135),(640,154695908942040670056164735454049429049322831961492369447328096273),(641,1035946125889749126),(642,1139547611231617208),(643,14942313105852063088706),(647,1089951383434608754),(648,1080944184179867760),(650,1094498968963571890),(652,702641815480746012),(653,1116972981198831736),(654,1670904189016703036),(655,8412584596255769239727),(656,1094498968963571893),(657,15052993570294320398402),(658,8265136760399987286172),(659,414381198866505802),(661,227054520492102),(664,3481935),(666,1139516821147066461),(668,118211594281094),(669,209463139852370),(673,70729281732942006387622062),(678,1099011914909311159),(679,13208413754460270772294),(680,1661896989761962044),(681,1697925785505693725),(682,8634062630277010899082),(683,436899746692022289),(685,1670892643272114214),(686,7121289989798824870048),(687,3383659),(688,127005942538415),(690,37783212016548399215509552),(692,123706736386193),(693,981878737481195666),(697,4169450606599229603919),(698,1558308699163549783),(699,5111783787408652626005323712725159),(701,76171514204269013838266580),(702,3039591),(706,76473561110659443088392348),(707,309521584107542001946609549368),(710,114852565094406983399596124),(713,869298094457921712),(715,12765709907790410670109),(716,1026919682765324456),(718,869295345343209638),(719,68915893012521213693763723),(724,1094501715594895495),(738,684627416971264024),(743,106115020226720),(745,1117015867252736089),(746,1117015863091470423),(748,9150666047626010296409),(752,4612208489316382900253),(761,1135030266030686301),(769,1139516821147566234),(771,102264380407942),(772,105562915291270),(773,9298276040561604878514),(774,927821796849270862),(775,963869287847886934),(777,981864992377716826),(778,1008886590141939808),(779,986391685037965469),(781,846779545692643467),(783,1058449279075721355),(784,8929215044004330766538),(786,1135006073687965820),(847,1035923583082487942),(848,824239005419749462),(850,15369437304),(851,9335079445721964413122),(853,1094477526137757862),(854,118761685852295),(855,4169450593403881996336),(857,1121502422705299632),(861,1134987379708313724),(876,9298249001915302977622),(914,1089973376687325330),(915,1026942225639678146),(916,3383655),(917,9150621011627119288416),(918,3449209),(919,3088753),(920,170157800514327138535910292742315400511517),(922,4464634536726706651192),(923,13872496542763753201752),(924,9187505488733838868674),(927,1094495670428688586),(928,1085473625619234989),(929,76171514204260216671240372),(930,599229175598864247485581377675),(932,1094478076094898346),(933,1585329197751664657),(934,1139547610493149365),(935,102816753819818),(936,36574175493949131160223792),(937,309521583996834513706558095408),(938,9335151508261589835914),(939,13577348635934797389872),(940,105565197271208),(941,1139547609687875765),(942,1139516820946280621),(943,3514721),(944,95667310641286),(945,1085473625417785504),(946,2892123),(947,14765744323),(948,3383639),(949,8929070911221921120426),(950,100065357152390),(951,7084391996402578055336),(952,1139516820342284448),(953,16242270435),(954,12886335600),(955,1121529913046130869),(956,3416445),(958,963876435814391894),(959,1139516821147680944),(960,30225064149931420949954570),(961,869297544769192109),(962,1135013221050491004),(963,16980418748),(965,1761475),(966,12215058519),(967,102816619479187),(968,3383631),(969,1612380482799722594),(970,1080992019110232231),(971,9335115474518849102011),(972,869297544702107818),(973,16711983288),(974,102816686727315),(975,1117015867252916313),(976,15101239470),(977,1116994424628682904),(978,100617260753031),(979,15638126793),(980,3383667),(982,102816753819802),(983,1697925786780926012),(984,13577312602188029493265),(985,3416435),(986,614091407762758549366939779218),(988,977373487780929670),(989,3121521),(990,37783212016548400826384464),(991,14020088509751603503133),(992,990912328639144083),(993,3481963),(994,76473708765686722736128212),(995,1085473625686335657),(996,9150688575525389566132),(999,1139544860908855483),(1000,14020088508102268911676),(1001,12281339943),(1002,1094495120404332698),(1003,13577366650333239574576),(1006,4169450602750334599185),(1007,8412710712439907877058),(1008,8412728726839155589314),(1009,12886409382),(1010,12886261817),(1011,74960522101592658407694488),(1012,623989789920938291659305222299),(1013,9150449853405299318936),(1015,75264635363109006095352008),(1016,130306826453197),(1017,102262635233304),(1019,133603213631654),(1021,9150598488137598763160),(1022,1094478076094898330),(1023,1094477526070542490),(1024,869297544030929050),(1025,106115221528736),(1026,123709823721632),(1028,869297544769175725),(1029,133605361385687),(1030,8412683683694915035271),(1031,133603213639863),(1032,136905573990569),(1034,120410617782426),(1035,1094498968359362743),(1036,1080992019110232241),(1037,8634067138824709456076),(1038,11252964273515818975266),(1039,13356005721448725102666),(1040,869298094524833945),(1041,8412584591307564245127),(1043,1558304301117038671),(1044,134702725243050),(1045,36574175471427284195803161),(1046,4464630033127347806295),(1047,3579064711052628934726),(1048,13577312604388730871887),(1049,1585333595798208537),(1050,1035925232752582790),(1051,1139544861915447469),(1053,136904298914002),(1054,564559297937638673671957897362),(1055,16308920494),(1056,14020088512500852293692),(1058,1612398074985767010),(1059,1121502422705299616),(1060,1585329197751697487),(1061,616567892894588977933727752392),(1062,1121520017039089872),(1063,133605160050835),(1065,1585329197751697425),(1066,15772008526),(1067,1878135743177392220),(1068,7121262964902592127055),(1070,6862976975938385469457),(1071,1892544),(1073,1080994218402029740),(1074,12886335594),(1075,4169432588351825117201),(1076,73449401725068866288173190),(1077,101167352037427),(1078,1139544311153000629),(1079,1139544858761240749),(1080,1860043827621675046),(1081,76473487157030168680571050),(1082,1080977166776803345),(1083,1099011912761753775),(1084,36574175471427282584936465),(1086,9187505475537685807239),(1088,9298248963432396005392),(1089,37783396492990289057087513),(1091,1974499),(1093,1035927977571737699),(1095,1135028616763613340),(1096,14362787865),(1098,9187347846252058771629),(1099,1116994972370542679),(1100,1121523865061171383),(1101,869295345208991904),(1102,869295345141883040),(1103,1049465171041706152),(1104,41875732786451682386022610691887317136),(1105,1103483076057931942),(1106,103916198355125),(1107,869296445190422700),(1108,8486475169637231820934),(1109,13023964328121953124412),(1110,75264635363083714307678375),(1111,9187577558970179969199),(1112,9298276032309361516649),(1113,9150675058121249792105),(1114,69521647212432485109850214),(1115,8486335540454650929254),(1116,1116991675178483832),(1117,7121276479000144109688),(1118,111230473428312291730391088),(1119,37783101309056312416796689),(1120,4464634536726974890009),(1121,134704671678677),(1122,846779546229514387)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154098c44d0ca1 0x19642d785c902cf 0x13d427b864d0c02 0x46413b840b0ace) (w 0x198431381ed06be 0x192c06180c501c6 0x13120c5c649045a 0x51443e419387da)) (q (w 0x90414c829b0792 0x6ee1ac828b08ee 0x6ec1ad82e91121 0x11341e5874f030e) (w 0x196c04c809b0442 0xcec0c941f783d2 0x4bc275866508ae 0xd6c16d846d0b02))) (q (q (w 0x1964300864d0ece 0x1972097c6630cb6 0x207c32883bd0892 0x13d427b87c300aa) (w 0x180432685830b02 0x112c32e40558cb2 0x15423583bd0327 0x674331812f04ee)) (q (w 0x54c10e883d02f6 0x131c0f4817303ee 0x16bc04c87670cbe 0x8b406185c9018a) (w 0x13dc0b340558cb6 0x199421b859509ea 0x52411081b710fa 0x172432d8055023a)))) (q (q (q (w 0x193430086590b5e 0x62c04d80990eda 0x7c407186610c4e 0xddc1b181f300ae) (w 0x132405480a706ea 0x192c06180c50996 0x8b432f836d0caa 0x46c1b986570c92)) (q (w 0x199202ac627088e 0x189a053c6630906 0xafc35740a9888e 0x189c2d7844d0ca2) (w 0x197c20d8277018a 0x38c3308649045a 0x2164328412f8c96 0x4ba0b3c64b0c4e))) (q (q (w 0x2a43a7822102a6 0x4be325864903e2 0x8820c5c44d0c4d 0xa2c121883d0376) (w 0x61c22583bf0316 0x26c3b680a9025e 0x131c0f4836f03da 0x192c0f886270c92)) (q (w 0xbec0c3412f8462 0x11ec053418783ca 0x61c0f583590377 0x208c110887d068e) (w 0x120408e822d0186 0xecc1208243047a 0xa2c1bd864b052a 0x189c09280d1024e))))) (q (q (q (q (w 0x6ea0c3c2310c92 0x7ac0d4835910fa 0x6a6240864b0c92 0xd74053884d05e1) (w 0x61c0d481e502f6 0x2940f880d100da 0x47411880c30236 0x102c2af859b099a)) (q (w 0x197c20d811904ee 0x1540718661045a 0x192c14a82410486 0x494093828b06f6) (w 0x1b63248627025e 0x2643e0806703d5 0x7c4145837b00da 0x19240978127024a))) (q (q (w 0x57c11040678c4e 0x1134033406d83aa 0xec04f40678c4e 0xa3a097c36f03da) (w 0x4bc0928127089a 0x2940f8862700ce 0x882033c6490236 0xfb425b845502ce)) (q (w 0x59e32580e30cc2 0x4740f484730615 0x59c450849704fa 0x106c26685a309d6) (w 0x131c19984470cbe 0x31402a80e30cc2 0x7c40368649045a 0xf64240864b0c4e)))) (q (q (q (w 0x192c071838a82cf 0x6a644885c8830f 0x1924325822d0186 0x4fe20d813e8377) (w 0x47440082690fd1 0x8e411e823f04de 0x7441ea83ff04fa 0x59c26084bd0896)) (q (w 0x192426381bb0666 0x7c4036806701c6 0x1daa033c64b0c4e 0x189c324827d023a) (w 0x189c226806682cf 0x7561f784b080cf 0x11dc41382e90ca9 0x11341e5865f0ca2))) (q (q (w 0x15b404a81bb088e 0x198431383ef08aa 0x7de332864b01c6 0x197210bc44b0c4d) (w 0x1204053821703ee 0x38c330813f00aa 0x1134328818700ce 0x192411680c50c4e)) (q (w 0xfbc33241f78c96 0x7dc3de844b0cba 0x19c2268651030e 0x8b431380c5027e) (w 0x192c07186610c92 0x54c110406780aa 0x31c040813f08b2 0x46c05281f10c4e)))))) (q (q (q (q (q (w 0x21242a584eb0576 0x198402a8649045a 0x19c32b864b01c6 0x40440e8158814b) (w 0x4fc15d883108b2 0x180432c80a500a6 0x46c0f980570c4e 0x154424854b09d6)) (q (w 0x195c32580e30cc2 0x14e313813100ce 0x38c330813f0c4d 0x31432b40558c96) (w 0x192411682bb030e 0x15e32580e30cc2 0x198a033c06508fd 0xf02052c65f077a))) (q (q (w 0x38c330810186da 0x62c32880530c96 0x195208dc0a90cbe 0x7b432b80970392) (w 0x192411681fd017a 0x14c32580e30cc2 0x62c32880a90cbe 0x1ac00b803e827f)) (q (w 0x2b4055876d00d2 0x19241b781ed0136 0x1a4035803e802f 0x11da01fc0ad0156) (w 0xb4c332406985d2 0xc4419982810cc6 0xc3c186800105d2 0x92c127852300e6)))) (q (q (q (w 0x197c07186610492 0x172432c86010152 0x1944324822d0186 0x19741ba83770316) (w 0x46c32a81bb0896 0x1934325813f0bca 0xccc45040018c4e 0xfb41f780690cca)) (q (w 0x15b426784550902 0xab429687910ef2 0x38c33084c70002 0x196c02b805500a6) (w 0x1944324822d018a 0x112c1df865d0316 0x179408d86550376 0x2a4313864b027e))) (q (q (w 0x199419984c28003 0x197412683ef0ca6 0xfb400b82190896 0xab422c845502ae) (w 0x168c27c879109d6 0x43e885a70b36 0x31406185af0b92 0x1984324822d0c4e)) (q (w 0x154029864b01c6 0x194402b80a90cbe 0x195432c86010316 0x193409f85e50236) (w 0xdcc45588488003 0x4fc2f280010cae 0x2a432f818b0ca2 0x14c32580e30cc2))))) (q (q (q (q (w 0x1d7c42481308003 0x38c33087d10b4a 0x49c32f80530c96 0x5e31386490002) (w 0x157c205827706bd 0x65c13e40ab8b36 0xc9c33288110982 0x4d444840ad8622)) (q (w 0x5542af87a909d6 0xea43ee85450a96 0x2ac2678481015a 0x16bc2e481eb0592) (w 0x7f405d80b9012e 0xdcc1b285e50caa 0x1984116801706c6 0x154029864b01c6))) (q (q (w 0x49c32f811d0232 0x5e31386490002 0x199424784ad0a01 0x11540a9822110fa) (w 0x1964300864d08b2 0x62c32840ab8cb6 0x3142d782bf015b 0x38c3308649045a)) (q (w 0x46e00b86570c96 0x113432a827f0ca1 0x112c32e80a50faa 0x9dc32f86270376) (w 0x166c2af84090816 0x14c07186610fa2 0x49c32f811900aa 0x5c32b86270002)))) (q (q (q (w 0x15ea098c6490c96 0xba417180a70666 0x133c1ae865b098e 0x11541f680530b36) (w 0x9dc205855f0ada 0xdb432a836306be 0x195c05e85e50262 0x197c08c822d002e)) (q (w 0x189c3248001024e 0x38c330811b00aa 0x30c2e488910c96 0x8b432580170cae) (w 0x30c3c640a78c92 0x8b432580170cae 0x2ac26741318c92 0x157c396856d0b36))) (q (q (w 0x1db405284090ac6 0xdd432a80990a2a 0x38c330837706da 0x49408c805500a6) (w 0x2f42f2865f023a 0x30c2e480c50b5e 0x7940f1811b045a 0x194c22583bf0cba)) (q (w 0x192c00b86570262 0x19240008127014e 0x55c22c40998c4e 0x1d427c84eb007e) (w 0x2643e885a70b46 0x17942d785c90236 0x195c05e80c50186 0x19343008659002e))))))) (q (q (q (q (q (q (w 0x192c0718661045a 0x49c32f805500a6 0x631386490002 0x9a00bc7bb0fad) (w 0xfe0f781ed0406 0x9a029c773082d 0x79a02ac16502d6 0x6c203ac1fd011e)) (q (w 0xe743eb4099804e 0x128c09984da814b 0x1e2c13387de814f 0xc52055c30b061e) (w 0x46e27881d710c6 0x4c619382c90e69 0x4ba099c1a10235 0x740d9412f86ae))) (q (q (w 0x9bc13684c2803b 0x5fc0bb83c4826b 0x56622883de827f 0xb7c1b6853b1081) (w 0x62e20d80ec830f 0x2de24183ef016d 0x65e08d814103ad 0x6c40d980ef004d)) (q (w 0x72619688988377 0x30c113810d0115 0x74c06182268117 0x78e28e846a821b) (w 0x7960e081cb00f1 0x4ec22584110255 0x7de10081ea83cf 0x175c00680110b89)))) (q (q (q (w 0x52101c5d7000e 0x1c04008800d000e 0x86608e836e802b 0x8a6008800701a1) (w 0x71c0e180790825 0x8de24984be8463 0x8e6360827f0dbd 0x1362125c1ff03d1)) (q (w 0xacc237424f83fe 0x44003861484a3 0x1dc338425d801a 0x1bc412e42618b96) (w 0x4400384a684bb 0x88a134c6ff001a 0x4426a42818416 0x2054055835c850f))) (q (q (w 0x5ec24c428b85d2 0x48e0918748851f 0x12f2148c1c7035d 0x1c2a14ac3d907aa) (w 0xab4155824d04fe 0x8cc11d819a8533 0x4843a4423b846a 0x5fc23d42a183f6)) (q (w 0xb2e07087ea854f 0x6c2166c2ed0f81 0x74426042d38302 0x643dc42e3892e) (w 0x67c0d18087010a 0x21624984da8033 0x15da043c2bb1055 0x20620d1c22b033a))))) (q (q (q (q (w 0x8de282823704e2 0x127c1ff82710981 0x5e424c42e78e9a 0x6640cf81ae85db) (w 0xbee07581b285e3 0x66406e80190359 0x66608e80268033 0x852180c1250c35)) (q (w 0x4e60f581ef0272 0x21d42da82bb0b79 0xc7e00086668633 0xc9640481371001) (w 0xe9416483170e35 0x32c4294335874e 0x2c40f5433b86e6 0x34114433f816a))) (q (q (w 0x3404f422981ce 0x21c42a243438022 0x5a40b783f0868f 0x5be382828682d3) (w 0x1c00680cf035d 0x1c741b286e8850f 0x170c1b285b886b3 0xde607781b286e3)) (q (w 0xe0e1e883cd095d 0xe1e0018005013d 0x7de006802703ed 0xa1a0cec19d07e1) (w 0x5e40d8428787e2 0x5f446241bf837e 0xe2e09f84c08713 0x3400380110a31)))) (q (q (q (w 0x1c0088510871f 0xd94373439d801a 0x8143ac439f8e2e 0xeee24b84be8747) (w 0xfc21e0c1370451 0x7fc3c3811b02da 0x19fc0ea868282db 0x4414343c58cf6)) (q (w 0x1840d8428781ce 0x374070817080c3 0x3400386128793 0x1c0c1ce43cd8022) (w 0x174419386ca873b 0xf3637183cc87a3 0x92a1e9c3270d05 0x1e1c01383d58452))) (q (q (w 0xf4e1e985ca87bb 0xff639183730bf1 0x40c08786ab0391 0x1762205c1c301ba) (w 0xe941d383d10576 0x70c3b143d18742 0x1afc23c86c88823 0x1baa20bc6bd0bda)) (q (w 0x1bbc30886e90196 0x32e35186ed0be2 0x16d436388790d89 0xfc220fc5d10d96) (w 0x7ec09144258d4a 0xc3c0108502885b 0x9041a4442f8366 0x8c60de8230886f)))))) (q (q (q (q (q (w 0xe641f4c3e9077d 0x5fc0d887f7038e 0x10fe106859e8873 0x10ca228c1770a85) (w 0x9c43a144638f6a 0x5dc0e483ff047e 0x1bfa232c1c70362 0x22e401380430e6e)) (q (w 0xe1a236c177073a 0x13c2245c0b106aa 0x83c41b44a390de 0xc3c1338348895b) (w 0x21e42d844b38616 0x12de341867b0cfe 0xc5421882f91035 0x12b217cc4db09ba))) (q (q (w 0x12b610784290f92 0xc5219bc3370ce5 0x203a18ac4751186 0x105417682290386) (w 0x1d243c3844f085a 0x122c068441583fe 0x136a245c0c1044a 0x9a25cc3150156)) (q (w 0x1dfc0d881b30206 0x122a25dc1ff0f0e 0x7ac09b813b00ca 0x5fc1508749102e) (w 0x5040b842a183fe 0x2e421f821e82e3 0xf240d286b2843f 0x1e6c2bb81b28793)))) (q (q (q (w 0x122e010869e887f 0x6cc172810700c1 0x6240d940618616 0x2fc2e041078362) (w 0xb962fa838e8313 0x7fc3c387410131 0x16ac16485f68133 0x131620d8488871f)) (q (w 0x100225bc4b70b95 0x1a0434185e70906 0x2302265c5cb0d0a 0x134610188b90086) (w 0x171428d88830d75 0xa5c14644d58a1e 0x45608a8274851b 0x12b213ac6ff1169))) (q (q (w 0x74c04544ad81c2 0x74e0cf88a48117 0x10aa20ec0e10839 0x3243c0442b800a) (w 0x326064811689b3 0x72200cc19f0031 0x4bc0f64117838e 0x67e3cd81a2825f)) (q (w 0x642065c6e10195 0x10ac31441918706 0x1ee0de807a8347 0x1efa0e4c0370e89) (w 0x189402182e50836 0x13921c1c015073a 0x8a2215c45f003e 0x11e42fb44e18276))))) (q (q (q (q (w 0x139638c86e90dae 0x16c21eac3f107a9 0x219a277c67f0fba 0x2542ba44f787de) (w 0x19cc19b88330a8a 0x19c434086830b96 0x5ac44d43378742 0xa060de828089f3)) (q (w 0x1b0436f8239059d 0x12bc1ed84688473 0x1da43d4872d060a 0xb3e16f859b0b42) (w 0x203a182c1c30efd 0xc12118c42d0462 0x7ac270813b02da 0x7fc0eb87870c06))) (q (q (w 0xa841f481b482db 0x3041be809f0026 0x7ac01c812b0276 0xc160ff817f0e92) (w 0xd741ad81810139 0x6f415c409d88fe 0x5e00b858c8573 0x179a1adc4eb0ead)) (q (w 0x1d21b6c67306da 0x70c046407582fa 0x82410688b887b7 0x7ec0fc88b887d3) (w 0xedc21a8620885b 0x33c14842c5858a 0x1094003800d0022 0x12ac0fc840b01ce)))) (q (q (q (w 0x4609e81c70f36 0x39e06e810f022d 0x10a427080270495 0x45e3c381d7032e) (w 0x1d24112813707b9 0x1ba09bc28103fe 0x21ac0f1440b8386 0x120c20d83bd01d2)) (q (w 0x191c31e81e3816e 0x190c32086450c7e 0x8840f882fb084b 0x70c1bc81c30816) (w 0x1d5c39787368853 0x1bd411c86f289f7 0x1cda11cc6cf0df2 0x1ec442a44ff8f5e))) (q (q (w 0xfbc39b859109d6 0x110c2e3863d0636 0x18cc2d6848308c2 0x190c32080cd0c8a) (w 0x54c0af878502d6 0x332280c42901ba 0x61c31a4505888e 0x61e32186470bc6)) (q (w 0x162412682bf0a55 0xc6c22284af0c62 0x18f42e3848307de 0x191432386330b5a) (w 0x31422386430c82 0x14042148505021a 0x19d2086c4290886 0x134412e4337866e)))))))) (q (q (q (q (q (q (q (w 0xb3a268c1b70853 0x5bc1e68383062e 0x56c13a860f0086 0x56c01381770de2) (w 0x7a40a381ac859f 0x292167c2cf028f 0x1c542e083350592 0x1bec36d87230e36)) (q (w 0x19c44168680814b 0x29416786750ce6 0x8740a981610be6 0x1cb42368146859f) (w 0xcd62e983a50a92 0x1c14381818b0dfd 0x5cc013802b0e12 0xcd41cf81470057))) (q (q (w 0x120c27d418b82a6 0x1bdc37a86f30836 0x62c19ac6fd0df2 0x19fa0c5c1530ba6) (w 0x13bc33e86850836 0x54c19a818b073f 0x22fc2e0418b8ba6 0x1bec391871b0e2a)) (q (w 0xb3c05c85d30316 0x54c0ad821d02c2 0x1b643c882988317 0x139415d85450196) (w 0x8e420b83a5039a 0x6dc08e807f009a 0x32e2e983370be6 0xb3e36d80770bb9)))) (q (q (q (w 0x17cc06384d10196 0x120c38640cb838a 0x220402383ab0e22 0x4c41014047839a) (w 0x22ca098c043073a 0x1cb425a88b10906 0x1d2c16485490e6a 0x11e023837106b2)) (q (w 0x120c16f83bd08a5 0x1bdc37a86f30dbe 0x11c37e86cf0df2 0x174c06580bb059e) (w 0x164c11081b7038a 0x11e066810d0316 0xae013802b0e01 0x31c1cf809703d6))) (q (q (w 0x56c0a985d3066a 0x1ec0d640cb82c2 0x1cb41c1846d0317 0x56c2a385490ef2) (w 0x170a0d6c8210442 0xe3c1b9871d0e96 0xe7c0d683a50752 0x2084110816102a6)) (q (w 0xdcc16487bc835b 0x17bc2db841b07de 0x1b7436b86d50da6 0x5840d683170db2) (w 0x62a0d6c8210442 0x97433a818b804e 0x8840ad81ad0de2 0x11c08680cb019a))))) (q (q (q (q (w 0x1752065c0cd0442 0x106c1fe87dd0172 0x1c6c38a85c1014a 0x32c37d86db0e46) (w 0x334110815302c2 0x4c42dd8228814b 0x12dc04b81ed023a 0x6b60db80c70197)) (q (w 0x1fc024804b09a9 0x6dc268811d0432 0xb920e6c1c5037a 0x10c31282030802) (w 0x12402580d88453 0x8a408e821900fe 0x132c0e683630ece 0x2ec0e281bd036e))) (q (q (w 0x71410e81bd035a 0x5cc08e81e8835b 0x1cac1de83f90cea 0x1bdc37a86f30906) (w 0x6b412e86fd0df2 0x31a0d6c1bd036e 0x26c04b80d90096 0x47410c807f03da)) (q (w 0x1adc45c868301b3 0x6f410e81c5035a 0x3340868047014a 0x19d2023c0cd0896) (w 0x19fc33d85b109ee 0x19c418b8674814b 0x111c02341ad814a 0x54c1ad4047819a)))) (q (q (q (w 0xc6c39b82210b22 0x171c24180250836 0x18fc32386330c7a 0x73632186410c8a) (w 0xa40a9802b028d 0x4340e680250442 0x30c16780470186 0x11343374147808e)) (q (w 0x30c0a38260839b 0x111c2074147808e 0x51e02380c3028e 0x30c0a3844b081d) (w 0xcec2f34047808e 0x19ac30286750b62 0x1a14340867f0cee 0x189418b85e0828f))) (q (q (w 0x974172860f0086 0x7c40fe81f903f6 0x179c18b84c485cb 0x19c4342867f0cea) (w 0x83404643358cfa 0x7c417283350412 0x214c0c485d485cb 0x134c2d2875f0912)) (q (w 0x1c8c37d83fd0bf2 0x1c6c38a841b07d2 0x7c417286db0e46 0x11c08680cd088e) (w 0x1cb439b82688313 0x106c18d84cf0b42 0x10c312839d0406 0x7e40fd80150c1e)))))) (q (q (q (q (q (w 0x120c27f426983e2 0x19fc33d841b112e 0x19f433886850d02 0xb3c0f8826905cb) (w 0x7ec2238470859f 0xb3e167826103f2 0x18a40fc81fb08e1 0x30c167844b066f)) (q (w 0x11e08680470312 0x11a086c4cb0ce9 0x12242f3404781c6 0x9720c4c6850cea) (w 0x6f445d833b8452 0x56c0af8223036e 0x111c134842c86b3 0xd660af835906b7))) (q (q (w 0x70c12e82291171 0x89411381fb036e 0xb721acc3590b9e 0x10c13a85a1062e) (w 0xe7412e83831172 0x57c0fc84470efa 0x71411382230052 0x5216ec0cd06b2)) (q (w 0x1e14223839d0ea6 0x54c0ad88b70ba6 0x6dc0de810b1176 0x7f41118225069e) (w 0x334023844b05ba 0x57c0de808c8217 0x51c34142dd82b6 0x84a0a3c5d302c2)))) (q (q (q (w 0x71411180198032 0x51e0b0815b028e 0x89c0db81c50219 0x824046410d828e) (w 0x43416e8223028f 0xf6a1a7c15b02be 0x173c1128227041a 0x334085810d069e)) (q (w 0x7c4420410b808e 0x162c01287790446 0xc6c402873706c6 0x18f42e3805d0906) (w 0x190432286470c66 0x11c08587fb0c86 0x183c18d8752821b 0x543c28203073a))) (q (q (w 0x6dc0de88bb116e 0x57c0a98223088e 0x4340af835b02b6 0x13e42d6410d808e) (w 0x18c440182bf0b32 0x11242288025002e 0x191c02e880506c6 0x190c320863b0c8a)) (q (w 0x434221844b0c7e 0x54c08580470ff6 0xd04162818680bb 0x19143d083370116) (w 0x7c4085862f0c76 0x22e02381c50446 0x5420d85510ead 0x7c40a98275088e))))) (q (q (q (q (w 0x4f40fc815f073a 0x10b4021844b021b 0x1df43c2808b02be 0x714111813d03f2) (w 0x88a02ec04700ba 0x11c02e81fd004a 0x111c134405d8216 0x70c45388b90896)) (q (w 0x89411381fb038a 0x176023805d0b9e 0xb74111815f059d 0x11c02e86290896) (w 0x56c0b080188117 0x57c0a381c50446 0x88c02e862902b6 0x66023808b038a))) (q (q (w 0x1a0c0f8844705c9 0x714112805d0c52 0x112c0238019044e 0x157200cc05d0c52) (w 0x1762088441066e 0x17425084410c51 0x6c200cc0470032 0x11e066817f004a)) (q (w 0x176209807b0d55 0x5fc02383cb0732 0x5e40a581ae808f 0x56c0af821d011a) (w 0x22e00c80470c52 0x2ec25a85530bcd 0x19d433d84b707de 0x42e34186850cfe)))) (q (q (q (w 0x11c11081c504c1 0x982045c0190116 0x141a0a3c019008e 0xcd43414187858e) (w 0x7c40a380b90186 0x11c31484470116 0x39428f408b8032 0x2340e282270446)) (q (w 0x714113815f02b6 0x11c314808b028e 0x6ba00cc0e30032 0x15b40b987290f26) (w 0xef420d845701da 0x322023c3ef0906 0x12c407e8033031e 0xf7c2038409099e))) (q (q (w 0x1ca42af87790e5a 0x115c2b6856f0ae2 0xfbc20d83bd0906 0x191c31e86430c7e) (w 0x54c32086390c8a 0x32614284248117 0x39604580cd004a 0x164258807d095d)) (q (w 0x15e42b884f50e5a 0xb4202cc2bf0f62 0x1f624183750642 0xcac28383770f79) (w 0x11740ca40ed81ae 0x6e403584b10b2a 0x8840f8807d01da 0x1640a9815502ae))))))) (q (q (q (q (q (q (w 0x178c2d682bf04c6 0x17f431c80bd018a 0x1ae24183ef0c5a 0xcdc27c80590b59) (w 0x1ac113822302a6 0x120c32083ef019a 0x18c401286470c86 0x33432285c70c7a)) (q (w 0x104a035c0e5088a 0x8c40bf83bf08a2 0x22e2035c06b02fe 0x5243cc81e90056) (w 0xa410d815f02a6 0x2dc37f402b80d6 0x3ac00a816f004e 0x7c40d881b301d2))) (q (q (w 0x1f417d862480fb 0x1f417d839c80fb 0x1f417d842c80fb 0xa4015822103f2) (w 0x10c086402b80d6 0x7e40af8785085a 0xa40158223044e 0xc9c3a9402b80d6)) (q (w 0x541ce820304ba 0x56c45b88bb0f0a 0x70c0de81b702a6 0x2ec06585b880fb) (w 0x10a4114813106ca 0x118c0a240b784ba 0x1d440080af012e 0x1d608e8225018e)))) (q (q (q (w 0x90411783490619 0x12c0a28433047a 0x1fc03a804d00b6 0x6dc11280b7023a) (w 0x9403e81c3037a 0x7ec0fe833a80b7 0x1fc02686cc815f 0x20ac08e80750576)) (q (w 0x1c7438885df0c4a 0x6dc057805b0dfa 0x9403e81c3037a 0xf443b2882680b7) (w 0x13402886ed0d96 0x1d406c807f0176 0x1c5445c8225023a 0x1bec35b8723085a))) (q (q (w 0x70c012807d00b6 0x1ac00c802b037a 0xe640bf805c8057 0x1ac22383bf0056) (w 0x3240bf808a8057 0xac0e281b102fe 0xfbc1de8158809b 0xe7402180270dfe)) (q (w 0x3ac45c801502de 0x5dc0b9804d0052 0x6c40bf81b301d2 0x33200ac02b038a) (w 0x40c34f80210226 0x332010c1c50366 0x111c01082270186 0x6401581c5002a))))) (q (q (q (q (w 0x56c0af808c802b 0x19f4023867a8043 0x54c34286810cfe 0xae00a8683002a) (w 0x19fc33e81e30cf5 0x1a1434181f10d02 0xae01580150442 0x6f400a80210c51)) (q (w 0x3ec01984d88087 0x101c20487570067 0x1ca42af84eb07be 0xfe42c48591031a) (w 0xef42c3812d078a 0x23424183ef0836 0x19fc33b867d0cf6 0x6dc00a86850d02))) (q (q (w 0x1a0c01581c3037a 0x15cc337402b802a 0x2f433a83d3089a 0x19d2023c0db0426) (w 0x1362e58189064e 0x134c240806906d9 0xafc0e64051899e 0x1442d184eb08aa)) (q (w 0x83402680c50b62 0x8840f88047011a 0xac1df8021044e 0x1a1433e841b07de) (w 0x11e00c80150c52 0x166c16d80950551 0x6942f3805108fa 0x52c11081f10412)))) (q (q (q (w 0x5e429081af0ce6 0x106c01583bf008e 0x5431486850cfa 0xb2427640478032) (w 0x16c433a85a506e6 0x30c0f885e700a2 0x89c110821f017e 0x8407880eb01a6)) (q (w 0x6c40df81b30302 0x19f420d8629008e 0x6433c86850cda 0x19ec0158015077e) (w 0x8600a867f002a 0xf4c08540438086 0xb6c18540478cea 0x120403486730552))) (q (q (w 0x15c404a872d0962 0x1d4c3ab83110ada 0x13620d83ef036e 0x16e24683750999) (w 0xd4202ec2c3030d 0x1a4291867304f6 0x12d424084c90652 0x15c404a872d0962)) (q (w 0x139c02e84550ada 0x19dc20d81f301ae 0x1340ab86050cd6 0x16c42f3805b00a2) (w 0x6dc02380c5017a 0x7142e5841b07de 0x70c0de808d025a 0x7c41068050808f)))))) (q (q (q (q (q (w 0xefc00c8047044a 0x23420d80430056 0x5401081c3037a 0x55c02e80d68033) (w 0x19d41dc80c50b62 0x12342478311064e 0x115425884b5056e 0x1684275872d08ae)) (q (w 0x172c09680190b46 0x19dc3358605011a 0x7140de81b7002a 0x106c1f780210386) (w 0x5434280150cfa 0x5433f80150cf6 0x18a200cc0150d06 0x5600a8019088e))) (q (q (w 0x66106815b0441 0xdd41bb81f50e61 0x106c12f80170aca 0x42200bc2bf0906) (w 0x5c0a9822103e2 0x120c20d80f901de 0xfd400b4021857e 0xcdc110815300b2)) (q (w 0x120c2e385ad0042 0x18b43188461018a 0x178c32186390bfa 0xf1c224863f019a) (w 0x5e32380150886 0x5c010c0250199 0x18a400a844b0c82 0x960e18378802f)))) (q (q (q (w 0x5e00a844b002d 0x5c31484430871 0x5e00a844b002a 0x4f419e80df0375) (w 0xcdc0b58223044e 0x5c00a82270446 0xac0e982128057 0x5c1118227027a)) (q (w 0x5422586290042 0xae05e80cc802f 0x7f401580210445 0x542258629002e) (w 0x38c00a844b0c8a 0x5e0e182fa802b 0xf7c20380330811 0x121c2c487290abe))) (q (q (w 0xc6c1fc84b50ea2 0x71412585c702e6 0x202420c84e1036e 0x65c1de80db025a) (w 0x114431f811b03ae 0x190c31c81ff0f0e 0x86322864107de 0x8425688a70975)) (q (w 0x8631e80150c66 0x138412580a70971 0x46c0eb80db0862 0x7fc3c3845102da) (w 0x12b410e84ba8057 0xce00a80210056 0x1dfc2c981c307b9 0x8401584ad0066))))) (q (q (q (q (w 0x45a010c01503fe 0x89415c82230386 0x8600a81ff0042 0x205c019c2330541) (w 0xe422283bf0256 0x5fc3a4841503d6 0x8600a81ff0042 0x10741ee81bd0131)) (q (w 0x4aa021c1ff0f8e 0x7ac23f80390066 0x10ec0bf8749077e 0x540ff80210086) (w 0x65c0a487988043 0x62c0cb403383fe 0x1e1c10e815b02be 0x10e00a802103fe))) (q (q (w 0x185430683ef0ae5 0x11e28884a70a36 0x1e4436d82990dd9 0xea424085450e6a) (w 0x2c420f831909b6 0x12c06c80c70472 0x6dc2e980470012 0xbe2023c0350432)) (q (w 0x11c05e809f06fa 0x86403f8035089a 0xf740b6841909c2 0x164c0e281c303ae) (w 0x7fc3c380430efe 0x13f2021c021002a 0x1384125807f014e 0x164c0e181d702da)))) (q (q (q (w 0x1e1c22680330efe 0x65a019c44703fe 0xcc02182250572 0x54010844703fe) (w 0x4742ce83dc8067 0x1d241df8499029a 0x1104019844702fe 0x8600a81ff0042)) (q (w 0xdf404e40338c52 0x6b4341404385d2 0x1361058592808f 0xbec023808d02a6) (w 0x9840e280bf0eba 0x52c45184f0808f 0x11c061826080a3 0x11e0198021002a))) (q (q (w 0xa043b8889d0119 0x8400a804700b3 0x58405240478066 0xaec0e6405b82a6) (w 0x2343ae81b71056 0x172c341867b0cea 0x1740e2875c80bb 0x1a0c02d804d011a)) (q (w 0xcc0108017002a 0x82c028804c80b7 0x1760de80e100a3 0x16e010805b0cfd) (w 0xb6c074855b08dd 0x6c418581b302e6 0x172c1de83ef038a 0xc9c340867b0cfa))))))))) (q (q (q (q (q (q (q (q (w 0x11c223805b0622 0x8433a80210066 0x11bc3e983e080d3 0xc2c18682db0492) (w 0x84034868280d7 0x1843ae808c80d3 0xc9c2e581c50172 0x1a0c33a80150622)) (q (w 0xefc010806905da 0x540198047088e 0x8433f805900b6 0x1aa02dc0150066) (w 0x12d42c487290f52 0x144046406187de 0x5c03081b70eba 0x111c33e8681077a))) (q (q (w 0x83c21884de80a3 0x1f8402e808d08ea 0x19e43368051075e 0x19ec00a8447002e) (w 0x84019804700b6 0x64200bc0210d06 0xdac1b4852f0e5a 0x9fc131885d0556)) (q (w 0x16c4339866f057e 0x19ac33e85cb0bce 0x119c26383ef089a 0x5c021867b0d06) (w 0x11c22383bf0042 0x30c05e80150066 0xeca00bc05b018a 0xc341b1822f04ca)))) (q (q (q (w 0x19bc339885d0346 0x108c10782f880a3 0x1f141e18313009a 0x1441be83b305ae) (w 0x11342d88679088e 0xcc02380170622 0x8402d80c5002a 0x1cc0ba81d880a3)) (q (w 0x2174155836b0a5a 0xc84194827f057e 0x179c2d886730cde 0x113433b867d0b96) (w 0x10c34184470606 0x31400b805108ce 0xefc01080bd0186 0x540198047088e))) (q (q (w 0xcc010805900b6 0x5e010867f002a 0x5e00b84410065 0x148c1248279105d) (w 0x121c24283eb09ce 0x6ac1f683f507e6 0x92c15d85730e6a 0x18dc3188643036e)) (q (w 0x18b4320863f0f3e 0x4ec32286390bfa 0x46c20c877f025a 0xf1c01581d7032e) (w 0x1124221845103fe 0x171a010c017002a 0x71432286371182 0x1e0c2408363036e))))) (q (q (q (q (w 0x79c09587550182 0x5fc3a481eb0072 0x5c22181ff0042 0x4da010c629002a) (w 0x89411181970386 0xce314828103fe 0x110c182802b081d 0x30c05e8015002e)) (q (w 0x110c01986290042 0x5c2258015002e 0x12ca00bc017087a 0x213c0c0847b05fa) (w 0x5c315402185d6 0x1aac0a688288057 0xf2c43b83990826 0x28a019c23b02fe))) (q (q (w 0x10e1f7841b0ae6 0x1a52019c0330c55 0x111c349869d0086 0x10e00b862b0d2e) (w 0xef412482db084d 0xc3418583ef0906 0x1a4c34e86990d2a 0x18ac34b84470d16)) (q (w 0x5c0218311062e 0x19a2019c0170066 0x1a22019c033002e 0x3ac22687e5010e) (w 0x7b410281f68087 0xc3c3948844808f 0x1a2c16d83bd0a8a 0x11e414986951066)))) (q (q (q (w 0x17a4346844706ce 0x10c02380930136 0x10e1f78691024a 0x3ac0ee814d0e9d) (w 0x18240be878f0362 0x1a4c00b85cd0086 0xef41a34043802e 0x111c1b38695074a)) (q (w 0x24c04d85e90d1a 0x1a4407480eb008e 0x1822028c1b3024a 0x1a4c02880598f3a) (w 0xe2430440518102 0x10a02dc2070602 0x5c34983ef00a2 0x11c10280a68087))) (q (q (w 0x34c075876f001a 0x6c40d9879d02ee 0x1a2c2e6830b0102 0x1a441888317064e) (w 0x5c34c80430d0e 0x3ac08286aa801b 0x81404d80350686 0x4943a481ef0402)) (q (w 0x1dc345404382fe 0x173402186090042 0x8602d86910742 0x5fc01080810361) (w 0xcc00b802b001a 0x5c34b80170cd2 0x11c09081f6801b 0x7ac0be80d08043)))))) (q (q (q (q (q (w 0x1274344402b83da 0x1a6a019c6950d1a 0x22a2006c017001a 0x10e179823f05ea) (w 0x5c023c4410c55 0x10c281400d801a 0xae07f802a8087 0x146133826b0111)) (q (w 0x10aa02dc06300cd 0x223c3ca405d800a 0x18605e88990522 0x11fa031c4951095) (w 0x352033c18105d6 0xac2034c3c7071a 0x1ae19987e1053e 0x1fba00fc01f0619))) (q (q (w 0xf8c23b4073852a 0xbfc03ac307097a 0x9fc40f407d85ee 0x21e129880c80ff) (w 0x1a9a045c23d0a49 0x5fc30540998662 0xefc325809d8a9a 0x2aa04fc66910be)) (q (w 0x27c122824105ee 0x296223862a813f 0xe6c04f844700e1 0x5418f409f911e) (w 0x112c0384015813e 0xe6c2208070813f 0xe1c4544071911e 0x125c19986690272)))) (q (q (q (w 0x20ec199807308e6 0xe6c00a888f10be 0x1f403140a780e2 0xc7a031c333052a) (w 0x1cc41d847300c2 0x18c1da80a7013e 0x54199888f00e2 0x9fc2ab40158736)) (q (w 0x5ec08e83f080c3 0x2c405a833f03da 0x1c6180886880c7 0x1ff401c808f01a1) (w 0x38c023407d8e92 0x18e0318224808f 0x1fe2a087c300fd 0x60c04780d103d1))) (q (q (w 0x6ba038c30100e2 0x23e0bf81e501de 0x18a40fe807d0c4d 0x27e00a885f0896) (w 0x112c31485a90c4d 0x5c116409f813e 0x96c1dc40a7817a 0x19d415b8669017a)) (q (w 0x150427584e908aa 0x9fc20d83ef069a 0x1a1433f86830cf6 0xd8c33c866f0cfa) (w 0x2bc04e831e815f 0x66c16d8047002a 0x27604f83bf0672 0x1952053c0a70d19))))) (q (q (q (q (w 0xaec3de84810a9a 0x106c1f780a70dbe 0x1b9c37486ed0dca 0x27435f86ef0ce6) (w 0xefc023801506c6 0x1e9c25e409d813e 0x1b405a889c814f 0x1ddc3148019011a)) (q (w 0xefc3348649038e 0x23609280d08033 0x1f422780b30ffe 0x192c1df86ad00ce) (w 0x64199829504aa 0x54023809f013a 0x113c4118070815f 0x2bc0fe80bd044a))) (q (q (w 0x6418e8333052a 0xefc04e8015008e 0x2340f740af813e 0x5fc3d2807d0166) (w 0x6432580670c56 0x27c1df8015013a 0x1b44118062811b 0x23406681fd00e2)) (q (w 0xc7405783970486 0xce402380150032 0x5604e809f077e 0x18e3148019888e) (w 0xa9a038c0190c4d 0x18aa046c2f705fe 0x64038817f0462 0x34200ac01500c6)))) (q (q (q (w 0x92c0f58125070e 0x660ff82eb08e6 0x7fc27884a30fcd 0x18c00c830a80c7) (w 0x7fc3c380990033 0xd2400c40718882 0xf2c24880710116 0x5432586490882)) (q (w 0xa3c19140198c4e 0x2041e5877f0eba 0x2a400c40718c4e 0x192400a864b00e2) (w 0x197c03085ae8033 0x194432b8603024e 0x2c405d86550c4e 0x192c11680190722))) (q (q (w 0x66324801506c6 0x1d2038c7a70d4d 0x22c2c2807305ee 0xa8c39c84bd00e2) (w 0x38c0ff824f0f0e 0x6424986490c96 0x1ce40534071802a 0xe5424982070f0e)) (q (w 0x1c410387870726 0x6600a86490032 0x12943fe856b0e91 0x1c644380670a9a) (w 0xe63fe80390e91 0x15343d284a50d42 0xc0c42f83bf089e 0x64334807102fe))))))) (q (q (q (q (q (q (w 0x1a41f3850280e3 0x1400582eb00ce 0xb2a033c01900e2 0x203c123812b010e) (w 0x1d243c380390f4a 0x19c1ca820700fa 0x54334817f011a 0x81409140678032)) (q (w 0x5c052806680d3 0x23c03c40678032 0x35401c8201040a 0xa9c17580410b52) (w 0x7940d840398926 0x5fc01c83bf00d2 0x22bc31440398082 0xe433481c701c6))) (q (q (w 0x5400c80670926 0x4c40b876c802b 0x8d41198009001e 0xaba004c0150cda) (w 0x662009c5410a62 0x6cc39281510396 0x1600280f10f4a 0xfa00ac7a707fd)) (q (w 0x9cc0174019812e 0xe60978052805f 0x9fc15280130065 0x4e1a5824d080a) (w 0xce04080770b99 0x7ba020c7ad0cd1 0x5f407580410ede 0x18ac07880cf0f3a)))) (q (q (q (w 0x106334864b0d0e 0x33c02080650a71 0x18ac32580f10d0e 0x19e3d4846e8083) (w 0x62034c545077a 0xcc34540198ede 0x1ce2be854e80e3 0x1d632582fb0c55)) (q (w 0x19a40f482010745 0x1f603f859680f3 0xb6c16f842f0d15 0x11bc159835280ff) (w 0x1a541de827f00fe 0xa9404d868d088e 0x6c40b985610d26 0x192c31586690d32))) (q (q (w 0x1fc1288596810f 0x158434983bd054a 0x6ca03fc64b0c56 0x9c0a1803d029e) (w 0x6c400186870056 0x1d4348864b024a 0x1dd201ec62b0cd2 0x1f0c01e8277103e)) (q (w 0x1a541de869d0b02 0x1d43488021088e 0x18ac2b086930cd2 0x54201ec6990c96) (w 0x1a6c0e48441115a 0xb6c2408483085e 0x1a3401e846f08d6 0x111c34a83bd00fe))))) (q (q (q (q (w 0xac34e85e909c6 0x1a1c0438021007e 0x1a4c0058003054a 0x1a640d881730ac2) (w 0x1a44325862b024a 0x19a4407866900ea 0xb7c009403d8c96 0x3c402c40138d16)) (q (w 0x18ac334803d0fc6 0x1c401ec0a30c96 0x192c0da804100b3 0xce019803c8083) (w 0x18ac25a83ef0ee9 0x6203ac03d036e 0x19c2c440198d22 0x1a6c34a8075077a))) (q (q (w 0x640e58067888e 0x17422f831105b6 0x1a4c34c8173003e 0x5f434380d30896) (w 0xf4020817f02ee 0x1a2c334862b0c96 0x924039405d8066 0xb6c011869b08de)) (q (w 0x642aa81110396 0x1a5c2268173012e 0x111c34a83bd0882 0x34c225869300ba) (w 0x5dc0d5817d0d0e 0x5fc34c862b007a 0x8e334864b0082 0x77c3aa84830d39)))) (q (q (q (w 0x7741f7810507f2 0x5cc0db869b062a 0x110434b80330d16 0x1a4c2238695077a) (w 0xf404081770896 0x1040bf86990c56 0x1372039c6690c96 0x73c293869d06c6)) (q (w 0x5040ae85b3057e 0x140038153027a 0x1a3413f80730396 0x28c34a86970046) (w 0x1a4402e84470882 0xf40bb817f0c56 0x1040be868701a6 0x22f2011c6690c96))) (q (q (w 0x1e443d9856d079e 0xafc12482ad0a5a 0x7b42d98031070e 0x1dbc0a9813d02ba) (w 0x72c0028697000e 0x1cc22080a30d2a 0x1a4c34c8173088e 0x5f434380d30896)) (q (w 0x1040bf81770356 0x19a4315864b007a 0x8c019868b0d22 0x1a5c034874a800b) (w 0x111c220868f0d2a 0x1e188862b0666 0xc442d982db00ce 0x1400f804b08be)))))) (q (q (q (q (q (w 0x112c34980330d16 0x5fc0be80d30d32 0x19a4343804102e6 0x852002c64b0c56) (w 0x1eb4015837d06fe 0x10c009401f86be 0x34347801f0d1a 0x19a4343844b0d26)) (q (w 0xd400580030c96 0x18ac0278689006e 0xf404082cb000a 0x3631588650d32) (w 0x5416d80070105 0x1a340e4836106be 0x1a5434983bd00fa 0x1104223844b0d2e))) (q (q (w 0x7bc01f81730bd2 0x13c34480370016 0x1a7434c80490b66 0x1ffc00681cb0042) (w 0x192c01e862b024a 0x19a400280350d22 0x6ac2718150800f 0x6401081ef0056)) (q (w 0x192c34386910136 0x1d3c00381050006 0xf43158005024a 0x10c02c400d8cd2) (w 0x112c00580030ffe 0x19a400281250c96 0x4e006862b089a 0xf40bf804300e1)))) (q (q (q (w 0x192c225800b0006 0x18ac2268669000a 0x7c4080400b801a 0x2c03c81e90d3a) (w 0x1a3400980930bd2 0x11040518697001a 0x49401e8007020a 0x21943158669000a)) (q (w 0x111414640058c56 0x2e1d88007856a 0xe942a584eb09d1 0x130425f831107da) (w 0x4e14b8288801b 0xeea00ac74f0ed5 0x14d422c401983a2 0x13c200fc2c910a6))) (q (q (w 0xbba010c0e1093e 0x8e17b835500ca 0x12015c22d0c91 0x5a018c02b0186) (w 0xcb42614033838e 0x211c0088226806b 0x227c02f4011838e 0x9c41c54037822a)) (q (w 0x5fc01a83ff047e 0x4a401c403d82ee 0x72c1fd80348073 0x6cc0dd819e806b) (w 0x5fc1f881cb006a 0x38c066403582ee 0x71c3528286807f 0x7fc00840418956))))) (q (q (q (q (w 0x3ac0134011908e 0xcc0d981b10052 0x14056844d0d86 0x1400b80ac804f) (w 0xa7409a82d88067 0x122c060801d000e 0x40c02a8141106a 0x1dfc25d8449064a)) (q (w 0x6c40d9863b007e 0x740054007838e 0x119441a848b0182 0x36c00884491002) (w 0x5c41e081c71012 0x2e0e380db1012 0x15a400584bb0069 0x6c441f8177000e))) (q (q (w 0xcc0e380110366 0x38c01386310c76 0x18a2003c005015a 0x211a003c007039a) (w 0x1aca005c0bd0422 0x1e5200ec20f02ca 0xb8c00c829104e2 0xbc4111401982f2)) (q (w 0x6f40d84027837a 0x39c01e403382ee 0x71c35981b1101e 0xfe0e381b2807b) (w 0x1382021c0e110e5 0x81c30b404b87ae 0x1560238660809f 0x11da02bc057000d)))) (q (q (q (w 0xa5420140598926 0xe630f803880bb 0x1aa032c1c105cd 0xdf41c34067875a) (w 0x1ae105886c80d3 0x1c60ff878707a9 0x5a020c041002d 0x112c0324073807e)) (q (w 0x18a203ac01701ba 0x69445680170022 0x89c09e8041004e 0x1bc00b8847038e) (w 0x9e00b81c7044e 0x36c08782130d65 0x9bc02e83ff0032 0x130c00382a505ae))) (q (q (w 0x1fca02ec017038e 0x5c25583a100ee 0x1de223867c80df 0x21341b187bd0836) (w 0x130c02e848107da 0x1bc338833301ee 0x18a434285b1057e 0x2f40628017038e)) (q (w 0x17633f8007004e 0x17602e844b0c51 0xf2409f87830081 0x3bc25f889905fa) (w 0x5c0e381b301e6 0x1acc0fc804080df 0x1ba03cc017112a 0x6cc01380c507ca)))))))) (q (q (q (q (q (w 0x9e00b81c700ba 0x9c02e803d002d 0x7ec01a81b0804f 0x12ac352805d004e) (w 0x18a2013c017038e 0x83c039804101d6 0x71c359804d0efe 0xf600b8027006b)) (q (w 0x194020875d020d 0x5c0e382370816 0x20d403484dc80bb 0xf043ae81410c06) (w 0x8ac081849f0082 0xf402e81b303fe 0x2c0e384ab0d4a 0x130a005c017004e))) (q (q (w 0x5c426e83af07ca 0x7fc08180f3018a 0x5c0e381b30022 0x46314800b004e) (w 0xf63ae80750081 0x5c0e3840b0022 0x940204011804e 0x44359804d041e)) (q (w 0x2e00b80270016 0xf2008c035002d 0x442058017038e 0x18431a40258c52) (w 0x26c31b85ad0c7e 0x110c1b1801d000e 0x180c02081410182 0x2c0a580330782)))) (q (q (q (w 0x6cc08184ab0d4a 0x9400b8011038e 0xf041b780f50ec2 0x12ac352814b0066) (w 0x5c0e381b30206 0x7601281ff0022 0x14c01c83570025 0x504060801d089e)) (q (w 0xf0402086030e92 0x7fc081814b0066 0xa9400880250366 0x71c25586a5000e) (w 0x2c0668011802e 0x5c079803e8027 0x5c0e382d2803b 0x6402080290c0e))) (q (q (w 0x3c40758017038e 0x66009801d00e6 0x4400c819f0361 0x1cc00b801d038e) (w 0x2c33a40198026 0xd940308076803b 0x1a1400580cd0ce6 0x13a2012c0070022)) (q (w 0x1e44261856d07da 0x1c26b84a90622 0x179a013c017038e 0xd8c1b9835f0122) (w 0x215c2a340338696 0x9dc01983a7001a 0x111c33e841b004e 0x19fc34285b1004a))))) (q (q (q (q (w 0xa9400e8319019a 0x2c00b81c7000e 0x3600c80030022 0xa4075807b0081) (w 0x71c00681b30026 0x58403c400d802e 0x71c0d9801301d6 0x282009c00d002e)) (q (w 0x1c9c21a83450e7e 0x2264017805f04da 0x12540a68045006e 0x3ac0d2843f0082) (w 0x2c25586a50456 0x4c00780030022 0x2ec35980190092 0x71c0b08227017e))) (q (q (w 0x84a001c00d002e 0xc1788151023e 0x12435982270176 0x4400b81c702c2) (w 0x334009800d0032 0x332001c0110016 0x44001807301e6 0x14001c0470016)) (q (w 0x19243e7831e8017 0xc7a006c0050006 0xc324400f8016 0x189a009c0050023) (w 0xc4c21140178006 0x76445865e8033 0xb52012c2e908bd 0xc331402783f2)))) (q (q (w 0x78426e402f800a 0xd628a802e8067 0x7e2b68545003d 0x6a201bc13309e1) (w 0x88426383f70006 0x16201ec1ff0073 0x1e8a011c0850046 0x47440080230102)) (w 0x88400183cb007a 0x126c279402383fe 0x57c0ad8071004e 0x8e0ff802302c6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491069),(1,1581239),(2,192),(3,78),(4,1094496220117393614),(5,183),(6,1999068),(7,252),(8,1581242),(9,186),(10,8929070911222122463402),(11,1581230),(12,8855504637150233297068),(14,1053968768856645731),(15,1020139064050529419523300655121),(16,9335174029561348718773),(17,9335146993667181863087),(18,1094495120403849351),(20,869297544769167533),(21,1491104),(23,1982578),(24,15100985497),(25,9335115471767922434203),(26,1017933926738837618),(27,626472622208523650349258973356),(28,76472454166386937714573484),(33,9335142475223409205418),(35,241),(37,130304208887976),(39,1139531114798792861),(40,905332938857717908),(42,1491056),(43,1491025),(45,133605830647955),(49,5132063721736688653471193010454680),(51,626470808303217831003182211266),(53,1139544311153041589),(54,1121502422705234089),(56,9334921798841533825192),(64,1515673),(66,1139547611231649980),(74,3383643),(85,1026942225505468620),(96,1139540462862344379),(141,626472622208523650349258932396),(179,1089974476131958952),(180,8892357563211104788625),(194,73450582456316567458594962),(201,12215246950),(205,9298276039463033012434),(206,1103507265045233832),(212,14362787992),(234,13872496542763753201720),(267,1892534),(278,12550848672),(318,100067639132328),(325,1094500068475199642),(352,133605831155925),(358,1094495670428459155),(368,73450582456301174027010182),(399,2064566),(407,8412692696941886718105),(448,9335079443522806939842),(479,15705358563),(518,13355924648408021327914),(528,4464634540575601393744),(538,1026940026280878283),(539,9150593986187239162008),(570,1117027414004408500),(601,9150593985088197378200),(632,9335151511563211866284),(637,36574286196933771584536624),(656,1094498968963571893),(687,3383659),(918,3449209),(924,9187505488733838868674),(927,1094495670428688586),(941,1139547609687875765),(942,1139516820946280621),(949,8929070911221921120426),(950,100065357152390),(959,1139516821147680944),(971,9335115474518849102011),(977,1116994424628682904),(980,3383667),(1008,8412728726839155589314),(1016,130306826453197),(1029,133605361385687),(1034,120410617782426),(1043,1558304301117038671),(1044,134702725243050),(1047,3579064711052628934726)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x58c0ff844709e1 0x9c0a48828804f 0x7fc01c815f00e2 0x9c08e8042804f) (w 0x8e00b80030046 0x224028801b0059 0xf640ce40278612 0x861058020805b)) (q (w 0xe600280030cc9 0x11d201ec2e9005d 0x66c017403f88ce 0x10e160802e8083) (w 0xba022c185005d 0xb8401740498a42 0x146405802e809b 0x46a029c46702cd))) (q (q (w 0xa2c017405988ce 0x186042802e80bb 0x19a032c2cd005d 0x16c017406788ce) (w 0x26004802e80b7 0x52034c73f005d 0x119c3b5401588ce 0x1ae035802e80df)) (q (w 0xda012c025005d 0x111c3d1802f88ce 0x31c0b081ff0efe 0xebc0238627000a) (w 0x197a01bc00f045a 0x111c32a8071904e 0xdc1978627070a 0x1c327865b001e)))) (q (q (q (w 0x195c1d28545012a 0x8b41888363075e 0x189c2238070806f 0xe1432a8363000e) (w 0x254327865b0e72 0xebc32b83a50a8a 0x1c6015831106c6 0x1c4011c0230009)) (q (w 0x1b402940718c92 0x189c029c00503fe 0x1924038875b00e7 0x8c18f4071863e) (w 0x13ec0c940238c92 0x10640d0877f02a6 0x340608481007e 0x189c18f8055000a))) (q (q (w 0x1c43328023006e 0x1ba01bc3110c92 0x3043ad806d0096 0x8f421b403f83fe) (w 0xedc05e864a8097 0x193c0d4839100ce 0xdc00086670cb6 0xc32e40018062)) (q (w 0x11402d805c8063 0x16bc0b4805e808b 0x196c15d82bd0cc2 0x1fc4019881480b7) (w 0xccc3f0804106f6 0xce0218035007a 0x2aa020c03d061d 0x196c01e800f070a))))) (q (q (q (q (w 0xa6c02d882e80bb 0x10d412386510cae 0x6c18880430066 0x94028825304ae) (w 0x9dc04d8249009a 0x174034835d0082 0x193c01a8049008a 0xc3a00dc03d0cb6)) (q (w 0x6c14183bf04b2 0x3200dc03d00d2 0xcbc3f084b305fa 0x196c327801b0e72) (w 0x4a00dc051007a 0xec00d876d00ca 0x4e01e806906ba 0x196c0098381001d))) (q (q (w 0x8f4055401b8c9e 0x196c01e80130036 0x108424080628027 0x15c19783ef088e) (w 0x189c0238055000a 0x199410b865d0046 0x195c32d864f0622 0x8a00dc6490002)) (q (w 0x193c18f801b0e72 0x2e4025401b8cb6 0x3c0028395007e 0x401b802b0c92) (w 0x8a000c6270036 0x15200dc0050006 0xb6c013400b8016 0x69c06387a908d2)))) (q (q (q (w 0x16bc13e804f003e 0x5840af8481005a 0x1d743bf84f102a6 0x74000800b045a) (w 0xc02381ff088e 0xe8400b800f0896 0xbc0d08052803f 0xc00a811d09e2)) (q (w 0x5600781ff008e 0x7c32b80190f2d 0x422380150eba 0x5c0238003001e) (w 0x1ca000c0030c92 0x4402380030042 0xc313800f088e 0x15b42af840c8033))) (q (q (w 0x54c414845b0232 0xa43bf805909e2 0xfbc00a865f003a 0x11c0038031088e) (w 0x15c005800f03fe 0xe400080030caa 0x112c00c8011002e 0x2040ed4001802e)) (q (w 0x4600180db0eba 0x752000c0010035 0x1dfc2b881b70e5a 0x9f41f7815f08aa) (w 0x120420c80110072 0x34060806100d6 0x4c22580090062 0x2c011805703fe)))))) (q (w 0xc00382a5001e 0x192400186270002 0x50006 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h13 h15 h16 h31 h95 h119 h123 h125 h143
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := negOk (f:=f) (i:=143) (fun eq => h143 ((endpointIff z 14 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u11 := (R (R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47) u143 143)
  have u32 := (R u63 (R u31 (R u15 Z1563 15) 31) 63)
  have u29 := (R u63 (R u31 (R u15 Z1569 15) 31) 63)
  have u27 := (R u63 (R u31 (R u15 Z1572 15) 31) 63)
  have u23 := (R u63 (R u31 (R u15 Z1573 15) 31) 63)
  have u75 := (R u11 Z512 11)
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1533,Z2697,(R Z3983 u27 27)⟩,⟨Z610,Z1868,Z2965,(R Z4062 u29 29)⟩,⟨(R u18 Z983 18),(R u98 Z2161 98),Z3493,Z4144⟩,⟨Z1277,Z2361,Z3839,Z1277⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1654 u95 95) u128 128),Z2778,Z4014⟩,⟨(R Z667 u79 79),(R u98 Z1944 98),Z3007,Z4082⟩,⟨Z1057,Z2239,Z3639,Z4166⟩,⟨(R u82 Z1329 82),Z2435,Z3876,(R u82 Z1329 82)⟩⟩,⟨⟨Z261,(R u98 Z1739 98),(R u127 (R u119 Z2841 119) 127),(R Z4030 u23 23)⟩,⟨Z821,Z2025,(R (R Z3120 u123 123) u128 128),Z4105⟩,⟨(R u82 Z1115 82),Z2267,Z3738,(R u82 Z1115 82)⟩,⟨Z1424,Z2512,Z3916,Z1424⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z1815 34),Z2897,(R Z4046 u27 27)⟩,⟨(R u82 Z910 82),Z2088,Z3317,Z4125⟩,⟨Z1216,(R (R Z2328 u111 111) u125 125),Z3803,Z1216⟩,⟨Z1479,(R (R Z2620 u55 55) u59 59),Z3942,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1538,(R (R Z2722 u55 55) u61 61),(R Z3988 u32 32)⟩,⟨(R Z615 u75 75),Z1900,Z2971,(R Z4067 u32 32)⟩,⟨(R u82 Z1000 82),(R (R Z2218 u75 75) u111 111),Z3524,Z4152⟩,⟨Z1286,Z2367,Z3858,Z1286⟩⟩,⟨⟨Z159,(R u34 (R u1 Z1663 1) 34),Z2788,(R (R Z4018 u23 23) u29 29)⟩,⟨Z691,(R (R Z1979 u47 47) u55 55),Z3017,Z4090⟩,⟨Z1069,Z2243,Z3675,Z1069⟩,⟨Z1337,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3881,Z1337⟩⟩,⟨⟨Z329,Z1746,(R u127 (R u119 Z2849 119) 127),(R (R Z4034 u27 27) u29 29)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2031,Z3196,Z4111⟩,⟨(R u119 Z1159 119),Z2275,Z3760,(R u119 Z1159 119)⟩,⟨Z1428,Z2539,(R Z3923 u27 27),Z1428⟩⟩,⟨⟨Z460,(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),(R (R Z4050 u29 29) u32 32)⟩,⟨Z917,Z2102,Z3333,Z4129⟩,⟨Z1224,Z2336,Z3810,Z1224⟩,⟨(R (R Z1495 u95 95) u125 125),(R u119 Z2633 119),(R Z3946 u32 32),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1542,(R u119 Z2730 119),Z3997⟩,⟨Z651,Z1905,Z2990,(R Z4072 u32 32)⟩,⟨(R u82 Z1010 82),Z2223,Z3570,Z4157⟩,⟨(R u18 Z1303 18),Z2371,Z3862,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z193 u66 66),(R u98 (R u65 Z1692 65) 98),Z2799,(R Z4022 u23 23)⟩,⟨Z701,(R u119 Z1987 119),(R (R Z3093 u59 59) u64 64),Z4097⟩,⟨(R u18 Z1087 18),Z2254,Z3684,(R u18 Z1087 18)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),Z2476,(R Z3902 u29 29),(R (R (R Z1390 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R Z348 u79 79),Z1770,Z2872,(R Z4038 u27 27)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2051,(R (R Z3200 u61 61) u64 64),Z4117⟩,⟨(R Z1176 u95 95),(R (R (R Z2300 u13 13) u47 47) u61 61),Z3765,(R Z1176 u95 95)⟩,⟨Z1433,(R u34 (R u18 Z2561 18) 34),Z3928,Z1433⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z1839 98),Z2947,(R Z4054 u29 29)⟩,⟨Z960,Z2114,Z3392,Z4134⟩,⟨Z1231,Z2343,Z3828,Z1231⟩,⟨Z1500,Z2655,Z3951,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1644,Z2753,Z4008⟩,⟨Z663,(R u98 Z1937 98),Z2997,(R Z4076 u32 32)⟩,⟨Z1023,Z2230,Z3613,Z4162⟩,⟨(R u82 Z1319 82),Z2377,Z3868,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1730 98),Z2805,(R Z4026 u23 23)⟩,⟨Z815,Z2018,Z3113,Z4101⟩,⟨(R u82 Z1107 82),Z2258,Z3721,(R u82 Z1107 82)⟩,⟨Z1410,(R (R Z2486 u111 111) u128 128),Z3908,Z1410⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),Z1792,(R (R Z2883 u55 55) u64 64),(R Z4042 u27 27)⟩,⟨(R u82 Z902 82),Z2063,(R (R Z3225 u125 125) u128 128),Z4121⟩,⟨(R (R Z1203 u23 23) u32 32),Z2320,Z3786,(R (R Z1203 u23 23) u32 32)⟩,⟨Z1440,(R u98 (R u82 Z2587 82) 98),Z3936,Z1440⟩⟩,⟨⟨Z565,Z1855,(R (R Z2960 u123 123) u125 125),(R Z4058 u29 29)⟩,⟨Z970,(R u98 Z2151 98),Z3458,Z4138⟩,⟨Z1265,Z2356,Z3832,Z1265⟩,⟨Z1527,Z2682,Z3959,Z1527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1534,Z2699,(R Z3984 u27 27)⟩,⟨Z611,Z1886,Z2966,(R Z4063 u29 29)⟩,⟨(R u82 Z997 82),Z2170,Z3495,Z4146⟩,⟨Z1280,Z2362,Z3841,Z1280⟩⟩,⟨⟨(R Z139 u75 75),(R (R Z1655 u95 95) u128 128),Z2782,Z4015⟩,⟨(R Z668 u79 79),(R u98 Z1948 98),Z3013,Z4083⟩,⟨Z1058,Z2240,Z3641,Z4167⟩,⟨(R u82 Z1331 82),(R (R Z2456 u47 47) u64 64),Z3877,(R u82 Z1331 82)⟩⟩,⟨⟨Z262,(R u98 Z1740 98),(R u127 (R u119 Z2843 119) 127),(R Z4031 u23 23)⟩,⟨Z822,Z2027,(R (R Z3122 u123 123) u128 128),Z4107⟩,⟨(R u82 Z1119 82),Z2268,Z3756,(R u82 Z1119 82)⟩,⟨Z1425,Z2513,Z3917,Z1425⟩⟩,⟨⟨(R u65 Z449 65),Z1824,Z2901,(R Z4047 u27 27)⟩,⟨(R u82 Z912 82),Z2091,Z3325,Z4126⟩,⟨Z1217,Z2329,Z3805,Z1217⟩,⟨Z1481,Z2623,(R Z3943 u23 23),Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1539,(R (R Z2724 u55 55) u61 61),Z3992⟩,⟨(R Z616 u75 75),Z1901,Z2972,(R Z4068 u32 32)⟩,⟨(R u82 Z1007 82),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3546,Z4153⟩,⟨Z1288,Z2368,Z3859,Z1288⟩⟩,⟨⟨(R Z189 u66 66),(R u34 (R u1 Z1668 1) 34),Z2789,(R (R Z4019 u23 23) u32 32)⟩,⟨(R (R Z694 u13 13) u16 16),(R (R (R Z1982 u7 7) u47 47) u55 55),Z3071,Z4092⟩,⟨Z1072,Z2250,Z3680,Z1072⟩,⟨Z1369,(R (R Z2461 u16 16) u64 64),Z3896,Z1369⟩⟩,⟨⟨Z332,Z1752,(R u127 (R u119 Z2850 119) 127),(R (R Z4035 u27 27) u32 32)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2039,Z3197,Z4112⟩,⟨(R u119 Z1162 119),Z2276,Z3761,(R u119 Z1162 119)⟩,⟨Z1429,(R u34 (R u18 Z2551 18) 34),(R Z3924 u29 29),Z1429⟩⟩,⟨⟨Z471,(R u98 Z1829 98),(R (R Z2934 u59 59) u61 61),(R Z4051 u29 29)⟩,⟨Z948,Z2106,Z3335,Z4130⟩,⟨Z1225,Z2338,Z3823,Z1225⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z2644 u123 123),Z3948,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1551,(R u119 Z2738 119),Z3998⟩,⟨Z652,Z1929,Z2992,(R Z4073 u32 32)⟩,⟨(R u82 Z1011 82),Z2224,Z3601,Z4159⟩,⟨(R u18 Z1306 18),Z2374,Z3863,(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u98 (R u65 Z1694 65) 98),Z2800,(R Z4023 u23 23)⟩,⟨Z707,(R u119 Z1990 119),(R (R Z3094 u59 59) u64 64),Z4098⟩,⟨(R u18 Z1089 18),Z2255,Z3697,(R u18 Z1089 18)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R Z2482 u111 111) u128 128),(R Z3903 u32 32),(R (R (R Z1392 u75 75) u95 95) u123 123)⟩⟩,⟨⟨Z353,Z1781,Z2878,(R Z4039 u27 27)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2052,(R (R Z3201 u61 61) u64 64),Z4118⟩,⟨Z1182,(R (R (R Z2302 u13 13) u47 47) u61 61),Z3773,Z1182⟩,⟨Z1437,(R u98 (R u82 Z2577 82) 98),Z3929,Z1437⟩⟩,⟨⟨(R u15 (R u11 Z513 11) 15),(R u98 Z1840 98),Z2948,(R Z4055 u29 29)⟩,⟨Z961,Z2115,Z3397,Z4135⟩,⟨Z1235,Z2345,Z3829,Z1235⟩,⟨Z1519,Z2664,Z3952,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1646,Z2755,Z4010⟩,⟨Z664,(R u98 Z1938 98),Z2998,(R Z4077 u32 32)⟩,⟨(R (R Z1044 u23 23) u29 29),Z2233,Z3620,Z4163⟩,⟨(R u82 Z1322 82),Z2378,Z3873,(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1732 98),(R u127 (R u119 Z2834 119) 127),(R Z4027 u23 23)⟩,⟨Z817,Z2019,Z3117,Z4102⟩,⟨(R u82 Z1109 82),Z2261,Z3733,(R u82 Z1109 82)⟩,⟨Z1414,Z2488,Z3911,Z1414⟩⟩,⟨⟨Z381,Z1795,(R (R Z2884 u55 55) u64 64),(R Z4043 u27 27)⟩,⟨(R u82 Z906 82),Z2064,(R (R Z3226 u125 125) u128 128),Z4122⟩,⟨Z1210,(R (R Z2323 u111 111) u125 125),Z3789,Z1210⟩,⟨Z1444,Z2597,Z3937,Z1444⟩⟩,⟨⟨(R u11 Z574 11),Z1860,(R (R Z2961 u123 123) u125 125),(R Z4059 u29 29)⟩,⟨(R u18 Z971 18),(R u98 Z2154 98),Z3488,Z4139⟩,⟨Z1268,Z2357,Z3833,Z1268⟩,⟨Z1528,Z2691,Z3960,Z1528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1535,Z2700,(R Z3985 u29 29)⟩,⟨(R Z612 u75 75),Z1892,Z2968,(R Z4064 u29 29)⟩,⟨(R u82 Z998 82),(R (R Z2191 u47 47) u59 59),Z3496,Z4148⟩,⟨Z1282,Z2363,Z3848,Z1282⟩⟩,⟨⟨Z146,(R (R Z1656 u95 95) u128 128),Z2783,Z4016⟩,⟨Z671,Z1958,Z3015,Z4084⟩,⟨Z1063,Z2241,Z3644,Z1063⟩,⟨(R u82 Z1332 82),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3878,(R u82 Z1332 82)⟩⟩,⟨⟨Z276,(R u98 Z1742 98),(R u127 (R u119 Z2846 119) 127),(R Z4032 u23 23)⟩,⟨Z823,Z2028,(R Z3123 u128 128),Z4108⟩,⟨Z1126,Z2271,Z3758,Z1126⟩,⟨Z1426,Z2537,Z3921,Z1426⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1826 98),(R Z2911 u128 128),(R Z4048 u27 27)⟩,⟨(R u82 Z914 82),Z2093,Z3327,Z4127⟩,⟨Z1222,Z2332,Z3806,Z1222⟩,⟨Z1490,(R u119 Z2627 119),(R Z3944 u27 27),Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1540,(R (R Z2726 u55 55) u61 61),Z3994⟩,⟨Z617,Z1903,Z2977,(R Z4069 u32 32)⟩,⟨(R u82 Z1008 82),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3553,Z4155⟩,⟨(R u18 Z1293 18),Z2369,Z3860,(R u18 Z1293 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u34 (R u1 Z1669 1) 34),Z2794,(R Z4020 u23 23)⟩,⟨(R (R Z695 u13 13) u16 16),(R (R (R Z1983 u7 7) u47 47) u55 55),Z3085,Z4094⟩,⟨Z1076,Z2252,Z3682,Z1076⟩,⟨(R (R Z1388 u75 75) u95 95),Z2472,(R Z3900 u23 23),(R (R Z1388 u75 75) u95 95)⟩⟩,⟨⟨Z336,Z1763,(R u127 (R u119 Z2852 119) 127),(R Z4036 u27 27)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2042,(R (R Z3198 u61 61) u64 64),Z4113⟩,⟨(R u119 Z1168 119),(R (R Z2297 u47 47) u61 61),Z3762,(R u119 Z1168 119)⟩,⟨Z1430,(R u34 (R u18 Z2557 18) 34),(R Z3925 u32 32),Z1430⟩⟩,⟨⟨(R Z507 u66 66),(R u98 Z1836 98),(R (R Z2935 u59 59) u61 61),(R Z4052 u29 29)⟩,⟨Z951,Z2109,Z3337,Z4131⟩,⟨Z1226,Z2339,Z3826,Z1226⟩,⟨(R (R Z1497 u95 95) u125 125),Z2647,Z3949,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1552,(R u119 Z2739 119),Z4000⟩,⟨Z653,(R u98 Z1932 98),Z2994,(R Z4074 u32 32)⟩,⟨(R u82 Z1012 82),Z2228,Z3602,Z4160⟩,⟨Z1311,Z2375,Z3864,Z1311⟩⟩,⟨⟨(R u65 Z231 65),(R u98 (R u65 Z1695 65) 98),Z2802,(R Z4024 u23 23)⟩,⟨Z713,(R Z2006 u111 111),(R (R Z3096 u59 59) u64 64),Z4099⟩,⟨(R u18 Z1093 18),Z2256,Z3716,(R u18 Z1093 18)⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R Z2484 u111 111) u128 128),Z3906,(R (R (R Z1393 u75 75) u95 95) u123 123)⟩⟩,⟨⟨(R (R Z375 u7 7) u16 16),Z1789,(R (R Z2880 u55 55) u64 64),(R Z4040 u27 27)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2054,Z3222,Z4119⟩,⟨Z1198,Z2309,Z3774,Z1198⟩,⟨Z1438,(R u98 (R u82 Z2583 82) 98),Z3931,Z1438⟩⟩,⟨⟨(R u15 (R u11 Z517 11) 15),(R u98 Z1841 98),Z2958,(R Z4056 u29 29)⟩,⟨Z963,(R u98 Z2145 98),Z3399,Z4136⟩,⟨(R (R Z1256 u27 27) u29 29),Z2348,Z3830,(R (R Z1256 u27 27) u29 29)⟩,⟨Z1520,Z2665,Z3954,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1649,Z2767,Z4011⟩,⟨(R Z665 u79 79),(R u98 Z1942 98),Z3003,(R Z4078 u32 32)⟩,⟨Z1051,Z2235,Z3632,Z4164⟩,⟨(R u82 Z1323 82),Z2379,Z3874,(R u82 Z1323 82)⟩⟩,⟨⟨Z244,(R u98 Z1735 98),(R u127 (R u119 Z2837 119) 127),(R Z4028 u23 23)⟩,⟨Z819,Z2020,(R (R Z3118 u123 123) u128 128),Z4103⟩,⟨(R u82 Z1113 82),Z2262,Z3735,(R u82 Z1113 82)⟩,⟨Z1421,Z2499,Z3914,Z1421⟩⟩,⟨⟨Z398,Z1799,(R u119 Z2888 119),(R Z4044 u27 27)⟩,⟨(R u82 Z907 82),Z2074,(R (R Z3227 u125 125) u128 128),Z4123⟩,⟨Z1211,(R (R Z2325 u111 111) u125 125),Z3800,Z1211⟩,⟨Z1446,(R (R Z2615 u55 55) u59 59),Z3938,Z1446⟩⟩,⟨⟨Z585,Z1862,(R Z2962 u123 123),(R Z4060 u29 29)⟩,⟨(R u18 Z972 18),(R u98 Z2157 98),Z3489,Z4140⟩,⟨Z1273,Z2358,Z3835,Z1273⟩,⟨Z1529,Z2694,(R Z3981 u23 23),Z1529⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1536,(R (R Z2721 u55 55) u61 61),(R Z3986 u29 29)⟩,⟨(R Z614 u75 75),Z1898,Z2969,(R Z4066 u32 32)⟩,⟨(R u82 Z999 82),(R (R Z2217 u111 111) u123 123),Z3517,Z4150⟩,⟨Z1285,Z2364,Z3854,Z1285⟩⟩,⟨⟨Z158,(R (R Z1657 u95 95) u128 128),Z2787,(R (R Z4017 u23 23) u27 27)⟩,⟨Z690,Z1959,Z3016,Z4086⟩,⟨Z1064,Z2242,Z3652,Z1064⟩,⟨(R u82 Z1334 82),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3879,(R u82 Z1334 82)⟩⟩,⟨⟨(R Z295 u66 66),(R u98 (R Z1745 u66 66) 98),(R u127 (R u119 Z2847 119) 127),(R Z4033 u23 23)⟩,⟨(R Z825 u79 79),Z2030,Z3177,Z4110⟩,⟨Z1156,Z2273,Z3759,Z1156⟩,⟨Z1427,Z2538,(R Z3922 u23 23),Z1427⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1827 98),Z2912,(R Z4049 u27 27)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2096,Z3328,Z4128⟩,⟨Z1223,Z2333,Z3809,Z1223⟩,⟨(R Z1494 u95 95),(R u119 Z2632 119),(R Z3945 u29 29),(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1541,(R u119 Z2727 119),Z3996⟩,⟨Z650,Z1904,Z2978,(R Z4070 u32 32)⟩,⟨(R u82 Z1009 82),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3564,Z4156⟩,⟨(R u18 Z1299 18),Z2370,Z3861,(R u18 Z1299 18)⟩⟩,⟨⟨(R Z191 u66 66),(R u98 (R u65 Z1689 65) 98),Z2795,(R Z4021 u23 23)⟩,⟨Z699,(R (R (R Z1984 u7 7) u47 47) u55 55),(R (R Z3092 u59 59) u64 64),Z4096⟩,⟨(R u18 Z1081 18),Z2253,Z3683,(R u18 Z1081 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2474,(R Z3901 u27 27),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z342,Z1765,(R u119 Z2855 119),(R Z4037 u27 27)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2045,(R (R Z3199 u61 61) u64 64),Z4115⟩,⟨(R u119 Z1174 119),(R (R (R Z2299 u13 13) u47 47) u61 61),Z3763,(R u119 Z1174 119)⟩,⟨Z1432,(R u34 (R u18 Z2560 18) 34),Z3927,Z1432⟩⟩,⟨⟨(R Z509 u66 66),(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61),(R Z4053 u29 29)⟩,⟨Z952,Z2112,Z3341,Z4132⟩,⟨Z1227,Z2341,Z3827,Z1227⟩,⟨(R (R Z1499 u95 95) u125 125),Z2652,Z3950,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z88,Z1643,(R Z2751 u125 125),Z4006⟩,⟨Z654,(R u98 Z1936 98),Z2995,(R Z4075 u32 32)⟩,⟨Z1021,Z2229,Z3603,Z4161⟩,⟨(R u82 Z1316 82),Z2376,Z3866,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 (R Z1729 u2 2) 34),Z2804,(R Z4025 u23 23)⟩,⟨Z723,Z2011,Z3112,Z4100⟩,⟨(R u82 Z1103 82),Z2257,Z3718,(R u82 Z1103 82)⟩,⟨Z1394,(R (R Z2485 u111 111) u128 128),Z3907,Z1394⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),Z1790,(R (R Z2881 u55 55) u64 64),(R Z4041 u27 27)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2060,(R (R Z3224 u125 125) u128 128),Z4120⟩,⟨Z1201,Z2311,Z3784,Z1201⟩,⟨Z1439,(R u98 (R u82 Z2586 82) 98),Z3933,Z1439⟩⟩,⟨⟨(R u15 (R u11 Z519 11) 15),Z1852,(R (R Z2959 u123 123) u125 125),(R Z4057 u29 29)⟩,⟨Z966,(R u98 Z2148 98),Z3439,Z4137⟩,⟨Z1262,Z2349,Z3831,Z1262⟩,⟨(R (R Z1521 u29 29) u32 32),Z2671,Z3957,(R (R Z1521 u29 29) u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1653 u95 95),Z2768,Z4012⟩,⟨(R Z666 u79 79),(R u98 Z1943 98),Z3004,Z4080⟩,⟨Z1052,Z2236,Z3633,Z4165⟩,⟨(R u82 Z1325 82),Z2380,Z3875,(R u82 Z1325 82)⟩⟩,⟨⟨Z249,(R u98 Z1736 98),(R u127 (R u119 Z2840 119) 127),(R Z4029 u23 23)⟩,⟨Z820,Z2021,(R (R Z3119 u123 123) u128 128),Z4104⟩,⟨(R u82 Z1114 82),Z2266,Z3737,(R u82 Z1114 82)⟩,⟨Z1423,Z2511,Z3915,Z1423⟩⟩,⟨⟨Z402,(R u34 Z1802 34),(R u119 Z2891 119),(R Z4045 u27 27)⟩,⟨(R u82 Z909 82),Z2076,(R Z3229 u128 128),Z4124⟩,⟨Z1213,(R (R Z2326 u111 111) u125 125),Z3801,Z1213⟩,⟨Z1478,(R (R Z2616 u55 55) u59 59),Z3939,Z1478⟩⟩,⟨⟨(R Z591 u16 16),Z1866,(R (R Z2964 u123 123) u125 125),(R Z4061 u29 29)⟩,⟨(R u18 Z981 18),(R u98 Z2160 98),Z3491,Z4142⟩,⟨Z1274,Z2359,Z3837,Z1274⟩,⟨Z1530,Z2696,(R Z3982 u23 23),Z1530⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
