import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2577346 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 126458199326806) (lf 155655) (lf 155655)) (lf 102816619602099) (lf 137453853434010) (lf 8657969249)) (node (lf 1677910035) (lf 106115288719529) (lf 1108016365787996326) (lf 3211577)) (node (lf 157231907782670) (lf 9298010295745849426076) (lf 62129454063665) (lf 3342697)) (node (lf 3288703019) (lf 63228026216531) (lf 70926621024313) (lf 123155503644696))) (node (node (node (lf 2885787659) (lf 133055940280416) (lf 2885787659) (lf 2885787659)) (lf 12416622771) (lf 139103322218653) (lf 3383707)) (node (lf 14362787991) (lf 33539064487963) (lf 136905372803303) (lf 3506497)) (node (lf 368681) (lf 869298094524989600) (lf 1990771) (lf 3391859)) (node (lf 15906349229) (lf 48934106587159) (lf 1121531562716496056) (lf 131951865233436))) (node (node (node (lf 122891) (lf 138554706460786) (lf 122891) (lf 122891)) (lf 1396146674501828630) (lf 1827035) (lf 3359007)) (node (lf 1946378251) (lf 1126002723126591642) (lf 1126030764565946538) (lf 3162451)) (node (lf 12215189671) (lf 5436448843) (lf 68727597867123) (lf 3416479)) (node (lf 4362477585) (lf 53332287348809) (lf 14020102025498824900668) (lf 105565599039546))) (node (node (lf 1812111379) (lf 35737953558569) (lf 1013431976714764496) (lf 3359023)) (node (lf 1286173) (lf 106115557187765) (lf 139104396091565) (lf 3318163)) (node (lf 15637881001) (lf 62128917192781) (lf 138555110105268) (lf 117657408552976)) (node (lf 1080969475564863656) (lf 123159866687640) (lf 1056863) (lf 128655746220096)))) (node (node (node (node (lf 2617368583) (lf 136353804124246) (lf 2617368583) (lf 2617368583)) (lf 102266796671155) (lf 68725987057755) (lf 3187075)) (node (lf 47832447000599) (lf 136901614297257) (lf 135255904018598) (lf 3391803)) (node (lf 157236471185422) (lf 11806492703664571351088) (lf 13577380161131920359472) (lf 3244397)) (node (lf 7315267629) (lf 12470404365078758055954) (lf 13872528070710125068344) (lf 133051108442136))) (node (node (node (lf 2885902347) (lf 131956831289446) (lf 2885902347) (lf 2885902347)) (lf 12685090997) (lf 138553499295900) (lf 3375377)) (node (lf 48929945346057) (lf 1414163272303001642) (lf 131957033582760) (lf 3195205)) (node (lf 1482921) (lf 1468229558448218118) (lf 1666395641519816754) (lf 3277173)) (node (lf 3288653839) (lf 12617996333166656798742) (lf 16980599003) (lf 102266795671606))) (node (node (lf 44533509398543) (lf 101717107957911) (lf 106390194929471084095537232) (lf 3490079)) (node (lf 3959644179) (lf 35738222026781) (lf 68727060930667) (lf 3408215)) (node (lf 3825541159) (lf 7315529805) (lf 68727597867093) (lf 3383707)) (node (lf 62126769446957) (lf 66526426882073) (lf 139105067245757) (lf 123157785346106))) (node (node (lf 3422740499) (lf 66524279136281) (lf 63229100089443) (lf 3506479)) (node (lf 10478164998020038606860) (lf 103916399665309) (lf 16175194347) (lf 3490145)) (node (lf 58827831877675) (lf 53331750363153) (lf 16712130743) (lf 128652524994576)) (node (lf 1466419) (lf 51133398278171) (lf 2056415) (lf 138551351017536)))) (node (node (node (node (lf 4765048839) (lf 128657491050586) (lf 4765048839) (lf 4765048839)) (lf 133053390700723) (lf 53332555767837) (lf 3293443)) (node (lf 3691175943) (lf 136901614280857) (lf 62129454243881) (lf 3522875)) (node (lf 123705863938201) (lf 106115557171377) (lf 132507057856689) (lf 3375473)) (node (lf 11879686315) (lf 6241820755) (lf 136905775456441) (lf 102265050841116))) (node (node (node (lf 9887797121270329483274) (lf 131957099724906) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 16443220149) (lf 794719) (lf 3227925)) (node (lf 101715631349909) (lf 103916399648939) (lf 59930565173323) (lf 3342661)) (node (lf 3691323431) (lf 4899528713) (lf 138005152948403) (lf 3375481)) (node (lf 166029477363726) (lf 122060287959190) (lf 16846315707) (lf 119858981978166))) (node (node (lf 97317584773263) (lf 828762948696850582) (lf 123710025212121) (lf 3227941)) (node (lf 6107389979) (lf 68723570860061) (lf 68726792478765) (lf 3539287)) (node (lf 3825541129) (lf 7315496973) (lf 13724936103172250435636) (lf 3506559)) (node (lf 106114751766673) (lf 66526963769417) (lf 139104664527037) (lf 133053390143546))) (node (node (lf 5570453523) (lf 66524816023577) (lf 1892455) (lf 3309875)) (node (lf 121508719730843) (lf 139100906021021) (lf 1958123) (lf 3309923)) (node (lf 58827831861259) (lf 16175079633) (lf 16577781975) (lf 138548129792016)) (node (lf 63225475784723) (lf 12765570287955624935450) (lf 137455464202462) (lf 1884262)))) (node (node (node (node (lf 92919001391241) (lf 138553095848026) (lf 92919001391241) (lf 92919001391241)) (lf 7852171315) (lf 105181121517887267174711324) (lf 3449251)) (node (lf 84023517546404981246148614) (lf 136901614182553) (lf 66528037642281) (lf 3350935)) (node (lf 123708011454617) (lf 106115490054320) (lf 1085498367919587504) (lf 3482023)) (node (lf 12685025453) (lf 7852499029) (lf 136904835801273) (lf 119857237147676))) (node (node (node (lf 11544002701) (lf 133057014022256) (lf 11544002701) (lf 11544002701)) (lf 31339772796951) (lf 15101321435) (lf 3244315)) (node (lf 7969822190145161576596) (lf 846779546229620890) (lf 1630361895557480490) (lf 3244363)) (node (lf 6912663591) (lf 5973286921) (lf 135256306770098) (lf 3187075)) (node (lf 4362477613) (lf 135254830145686) (lf 2072701) (lf 131953610063926))) (node (node (lf 7674638256168252850316) (lf 1107986125593821334) (lf 123709890961617) (lf 3162407)) (node (lf 120409073885339) (lf 68723839311917) (lf 13429788191944845393964) (lf 3490139)) (node (lf 15637749927) (lf 130856783577230) (lf 139104933028021) (lf 100065222246416)) (node (lf 132504104607913) (lf 136904298930391) (lf 1139548161054703804) (lf 117660629778496))) (node (node (lf 10470228117) (lf 94300641436780481642561560) (lf 1612345848116068390) (lf 3424567)) (node (lf 8117414157133615939732) (lf 139101174472877) (lf 62129722695761) (lf 3457383)) (node (lf 15704883371) (lf 131956429430928) (lf 2039929) (lf 105563317338136)) (node (lf 63225878437907) (lf 122060556427418) (lf 8658067521) (lf 2031736))))) (node (node (node (node (node (lf 141838208024582) (lf 128657222615126) (lf 141838208024582) (lf 141838208024582)) (lf 133602945179827) (lf 1810525) (lf 8657969217)) (node (lf 1677910023) (lf 106115288719513) (lf 130857454854310) (lf 3277113)) (node (lf 1288081172219478030) (lf 9298023808193998979228) (lf 13577380161132188991568) (lf 3391851)) (node (lf 4094009387) (lf 50033618214931) (lf 66527500640313) (lf 126454038577176))) (node (node (node (lf 1812062219) (lf 136354475212896) (lf 1812062219) (lf 1812062219)) (lf 12685058227) (lf 123160135155868) (lf 3211529)) (node (lf 1253401) (lf 33539064422427) (lf 132506789404841) (lf 3522881)) (node (lf 434217) (lf 178126521466952) (lf 64329148555315) (lf 3424627)) (node (lf 15906218125) (lf 47834326425623) (lf 1121530463204868280) (lf 133051376877596))) (node (node (node (lf 122887) (lf 138555109113976) (lf 122887) (lf 122887)) (lf 1396146674501730326) (lf 1827031) (lf 3408159)) (node (lf 3959660571) (lf 1548349) (lf 137454793089194) (lf 3293523)) (node (lf 15436415143) (lf 6241755211) (lf 66528306159701) (lf 3441021)) (node (lf 7583834161) (lf 66526963769431) (lf 14020102025498824769596) (lf 1523770))) (node (node (lf 3422724115) (lf 35737953558553) (lf 1013431976714764448) (lf 3408175)) (node (lf 51129237069845) (lf 106115557187757) (lf 131957302050988) (lf 3375457)) (node (lf 1400875) (lf 53331750395921) (lf 16712130803) (lf 119856431841296)) (node (lf 1080961228892078224) (lf 136354006220952) (lf 25636634718) (lf 131954281152576)))) (node (node (node (node (lf 4764852231) (lf 138552827412566) (lf 4764852231) (lf 4764852231)) (lf 1089973376620331187) (lf 53332555816989) (lf 3195139)) (node (lf 3691175955) (lf 136901614297241) (lf 1908841) (lf 3440955)) (node (lf 1288081172219478030) (lf 1441222253865304120) (lf 132507192107185) (lf 3309933)) (node (lf 4094009357) (lf 12470512451469814947858) (lf 13872528070709319761976) (lf 136349643374616))) (node (node (node (lf 5033517067) (lf 133056342933606) (lf 5033517067) (lf 5033517067)) (lf 12416622741) (lf 1826911) (lf 3457297)) (node (lf 10330573028832560988180) (lf 1414163272303001626) (lf 136355080093864) (lf 3227973)) (node (lf 1482925) (lf 5436416071) (lf 1666395641519685682) (lf 3309941)) (node (lf 2886000655) (lf 12617996332616565440534) (lf 16980598971) (lf 105565330604086))) (node (node (lf 10035244958226898321416) (lf 135802102669491) (lf 12987084341976450695256) (lf 3522847)) (node (lf 6107127827) (lf 68723839311931) (lf 62129722712141) (lf 3424599)) (node (lf 3825606697) (lf 5436448781) (lf 68727597867061) (lf 3408255)) (node (lf 35737416572945) (lf 66526963769429) (lf 139105067180253) (lf 126456320278586))) (node (node (lf 5570224147) (lf 66524816023605) (lf 194620672491619) (lf 3522863)) (node (lf 88521223397517) (lf 139100906021045) (lf 16175194343) (lf 3514795)) (node (lf 3959775243) (lf 62127843385361) (lf 16577880295) (lf 131951059927056)) (node (lf 32439284441139) (lf 50033349713947) (lf 2023663) (lf 1753174)))) (node (node (node (node (lf 22541666230281) (lf 131956025983066) (lf 22541666230281) (lf 22541666230281)) (lf 3825639475) (lf 68725987057741) (lf 3326211)) (node (lf 5838659591) (lf 106115288604825) (lf 66527500755017) (lf 3178813)) (node (lf 106113677893777) (lf 106115557171361) (lf 132507057660081) (lf 3408241)) (node (lf 12684992683) (lf 7852433491) (lf 136905641238745) (lf 105563585773596))) (node (node (node (lf 95118293082253) (lf 133056611369066) (lf 95118293082253) (lf 95118293082253)) (lf 9002857885867424759956) (lf 6376087639) (lf 3211543)) (node (lf 119307817394325) (lf 103916399648923) (lf 1630362445917470794) (lf 3162439)) (node (lf 6912548903) (lf 5973352521) (lf 137455464251635) (lf 3424633)) (node (lf 166029477330958) (lf 1108007568621101206) (lf 16846250203) (lf 123157516910646))) (node (node (lf 114909770817677) (lf 1107986675685277862) (lf 123710025212065) (lf 3260709)) (node (lf 50031738707987) (lf 35738221977629) (lf 68727060930637) (lf 3359067)) (node (lf 7046897705) (lf 15973728464) (lf 139104933028083) (lf 3539327)) (node (lf 132504104607917) (lf 53332287234073) (lf 139104664395965) (lf 136351925076026))) (node (node (lf 1220629) (lf 66524279021593) (lf 57731273482279) (lf 3326259)) (node (lf 121506840682637) (lf 106115557138589) (lf 1958119) (lf 3342691)) (node (lf 10994736881380184383498) (lf 15101206673) (lf 16577781943) (lf 85772107743256)) (node (lf 32439284424723) (lf 12765570287405265141786) (lf 8658067577) (lf 1917034)))) (node (node (node (node (lf 11275468937) (lf 126458870415456) (lf 11275468937) (lf 11275468937)) (lf 4094107701) (lf 139103322218715) (lf 3482023)) (node (lf 118209782161559) (lf 9150418326558640242840) (lf 13282160193960348811304) (lf 3375425)) (node (lf 123708011454609) (lf 106115490054304) (lf 1085498367919390896) (lf 3506545)) (node (lf 11879686285) (lf 6241820693) (lf 1121531563521933528) (lf 123155772080156))) (node (node (node (lf 1171471) (lf 136355548954736) (lf 1171471) (lf 1171471)) (lf 31339772698647) (lf 15101321431) (lf 3391773)) (node (lf 7969822186296669536392) (lf 1126003273486450858) (lf 131407546245291) (lf 3342667)) (node (lf 6912532487) (lf 58829979607051) (lf 137455330025650) (lf 3219847)) (node (lf 7583703085) (lf 1777753) (lf 68727329235005) (lf 133053121708086))) (node (node (lf 7674638256168252850312) (lf 1515577) (lf 123709890961569) (lf 3211559)) (node (lf 12483526811) (lf 68723839311901) (lf 13429788193594314162220) (lf 3539291)) (node (lf 12416589993) (lf 130856783577230) (lf 138555110105330) (lf 102264245534736)) (node (lf 132503030800529) (lf 123709622509721) (lf 1139548161054572732) (lf 119859653066816))) (node (node (lf 12080840853) (lf 106115288719541) (lf 1612345298024710182) (lf 3473719)) (node (lf 8117414155484147122316) (lf 139101174472861) (lf 62129722695729) (lf 3178857)) (node (lf 128655344107691) (lf 50033618231379) (lf 66528306077785) (lf 1245208)) (node (lf 11289668611578937106450) (lf 1126021967399051418) (lf 8658034801) (lf 2064508))))) (node (node (node (node (node (lf 4764803079) (lf 131955757547606) (lf 4764803079) (lf 4764803079)) (lf 133603213615283) (lf 53332555817045) (lf 8657838145)) (node (lf 3691192343) (lf 136902151184567) (lf 135255501365414) (lf 3309881)) (node (lf 157236471218198) (lf 1581121) (lf 13577380161132188991536) (lf 3457387)) (node (lf 7315234859) (lf 63227757748243) (lf 13872528070710125199448) (lf 128653061865496))) (node (node (node (lf 2885804043) (lf 138553498501216) (lf 2885804043) (lf 2885804043)) (lf 12148170901) (lf 1135030266232520860) (lf 3227913)) (node (lf 48929945346069) (lf 32439015923739) (lf 136904835915945) (lf 3547567)) (node (lf 160532187676712) (lf 56630687899719) (lf 64329148424243) (lf 3506547)) (node (lf 8707709976289488486540) (lf 12617996333166656897094) (lf 16980599027) (lf 136349911810076))) (node (node (lf 1179791) (lf 1396146124410372118) (lf 1843297) (lf 3440927)) (node (lf 6107144219) (lf 35738222026805) (lf 137454927306922) (lf 3342675)) (node (lf 1384489) (lf 7315497035) (lf 66528306159669) (lf 3539325)) (node (lf 7583703057) (lf 53332287348761) (lf 14020102025498287898684) (lf 117660227125306))) (node (node (lf 5570207763) (lf 66524816023607) (lf 1013431976714698912) (lf 3440943)) (node (lf 51131384569883) (lf 106115557187741) (lf 138554371817644) (lf 3408225)) (node (lf 3959791659) (lf 62127843418129) (lf 16712130791) (lf 123154966773776)) (node (lf 1080969475564863632) (lf 136354476007576) (lf 2056439) (lf 133053792796736)))) (node (node (node (node (lf 2617434119) (lf 123159932829786) (lf 2617434119) (lf 2617434119)) (lf 133053122248883) (lf 68725718605853) (lf 3227907)) (node (lf 5838659603) (lf 106115288703129) (lf 66528037642343) (lf 3473723)) (node (lf 88521223381137) (lf 1441222253865304112) (lf 132507192074417) (lf 3342701)) (node (lf 7315365933) (lf 12470512453668838203410) (lf 136905775554745) (lf 138548666662936))) (node (node (node (lf 15944059559947) (lf 136354877866086) (lf 15944059559947) (lf 15944059559947)) (lf 16443187381) (lf 6510338139) (lf 3522833)) (node (lf 10330573028832560988168) (lf 1414163272302936090) (lf 136355549880488) (lf 3260741)) (node (lf 12081004712) (lf 5973286983) (lf 1666395090623021106) (lf 3342709)) (node (lf 1360113478563840014) (lf 122610110881943) (lf 16846315755) (lf 1490998))) (node (node (lf 10035389090457605750796) (lf 101717107859607) (lf 12987084341976450695248) (lf 3178789)) (node (lf 3959644171) (lf 68723570860085) (lf 62129722712109) (lf 3473751)) (node (lf 3288670217) (lf 7315628109) (lf 13724918087124272185396) (lf 3441023)) (node (lf 62126769446953) (lf 53332287332377) (lf 139105067180221) (lf 128655343566906))) (node (node (lf 3422773267) (lf 66524279119897) (lf 194621209362531) (lf 3162419)) (node (lf 121506840682651) (lf 103916399599773) (lf 1974511) (lf 3539297)) (node (lf 7181131819) (lf 62128917192721) (lf 16577880279) (lf 133050571571216)) (node (lf 63225610018867) (lf 12765570287955625001034) (lf 2023647) (lf 1785946)))) (node (node (node (node (lf 40133852274697) (lf 133055537627226) (lf 40133852274697) (lf 40133852274697)) (lf 4094074931) (lf 53332555702301) (lf 3350935)) (node (lf 5838921751) (lf 136902151184553) (lf 66527500754985) (lf 3277117)) (node (lf 123708011454621) (lf 106115557105825) (lf 132506789224625) (lf 3441009)) (node (lf 11611234445) (lf 5704933397) (lf 136905641238713) (lf 1277980))) (node (node (node (lf 10470162573) (lf 136355146301546) (lf 10470162573) (lf 10470162573)) (lf 1499191) (lf 778331) (lf 3424537)) (node (lf 119309428072601) (lf 138001394393267) (lf 1630362445917470762) (lf 3211591)) (node (lf 56628540153895) (lf 7047094345) (lf 1126035163149394098) (lf 3449251)) (node (lf 166029074677774) (lf 135254427492502) (lf 16846250171) (lf 126456051843126))) (node (node (lf 114910844690577) (lf 1107986675685277846) (lf 123710025179345) (lf 3309861)) (node (lf 50031738707979) (lf 68723839311925) (lf 68727060930605) (lf 3391835)) (node (lf 11879653543) (lf 14899871886) (lf 136905641320629) (lf 83572547584016)) (node (lf 132503030833297) (lf 66526963769369) (lf 139104127525053) (lf 138550948364346))) (node (node (lf 10182981059645553156114) (lf 94298575369917379513745432) (lf 1612345848116297798) (lf 3359031)) (node (lf 121508719763613) (lf 139101174472885) (lf 1974385) (lf 3408231)) (node (lf 129205167038635) (lf 16174948497) (lf 16577650871) (lf 100065759117336)) (node (lf 63225878470707) (lf 122610379350171) (lf 8658067569) (lf 1966192)))) (node (node (node (node (lf 11275534473) (lf 128657893703776) (lf 11275534473) (lf 11275534473)) (lf 7852204085) (lf 123709890977949) (lf 3514795)) (node (lf 12215058583) (lf 1531963) (lf 13282196222757367775272) (lf 3408193)) (node (lf 1008894837687255184) (lf 106115489988768) (lf 1085498367650955440) (lf 3539313)) (node (lf 15906250925) (lf 7852433429) (lf 1121531563521933496) (lf 126454307012636))) (node (node (node (lf 1140973579) (lf 138554572243056) (lf 1140973579) (lf 1140973579)) (lf 30239992635415) (lf 1843423) (lf 3490077)) (node (lf 1269787) (lf 1126003273486450842) (lf 138004616011947) (lf 3244369)) (node (lf 10847144912192706764806) (lf 1486237360156401674) (lf 137455464243378) (lf 3375485)) (node (lf 4362477609) (lf 53332287348821) (lf 68726792364093) (lf 136351656640566))) (node (node (lf 7674638256168252833928) (lf 35737953558581) (lf 123709890896033) (lf 3326247)) (node (lf 14631010459) (lf 95509714816837451367415836) (lf 139104396091627) (lf 3244381)) (node (lf 11879653513) (lf 15973728398) (lf 136355885498548) (lf 105562780467216)) (node (lf 132504104607889) (lf 136903762043033) (lf 1139548160517701820) (lf 123158187999296))) (node (node (lf 12080873621) (lf 101717107974297) (lf 131407277777063) (lf 3506487)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 62129722499121) (lf 3211625)) (node (lf 15704998059) (lf 63227757764691) (lf 66528306077753) (lf 117657945423896)) (node (lf 11289920813158069854226) (lf 1126021967399051418) (lf 8658034785) (lf 119861129461846))))) (node (node (node (node (node (lf 1543626759) (lf 133055269191766) (lf 1543626759) (lf 1543626759)) (lf 133603213631667) (lf 53332555817037) (lf 3162371)) (node (lf 5838675991) (lf 101717107875993) (lf 1108016365787996326) (lf 3359035)) (node (lf 157236471218190) (lf 35738222010417) (lf 13577380161132188794928) (lf 3178861)) (node (lf 4094042157) (lf 63228026183699) (lf 13872528070710125199416) (lf 131951596797976))) (node (node (node (lf 5033287691) (lf 128658296356966) (lf 5033287691) (lf 5033287691)) (lf 16443154611) (lf 138553297944732) (lf 3244301)) (node (lf 31337759301641) (lf 11584825526706189451290) (lf 136905372803241) (lf 3178821)) (node (lf 1417385) (lf 1468220762355195910) (lf 1666395641519816786) (lf 3539315)) (node (lf 3288686607) (lf 12617996333166656897046) (lf 16980599019) (lf 138548935098396))) (node (node (lf 1187857) (lf 101717107957927) (lf 53332555800657) (lf 3473695)) (node (lf 50031738724379) (lf 35738222026797) (lf 1941613) (lf 3359063)) (node (lf 3288670247) (lf 6241787981) (lf 68727329415253) (lf 3359103)) (node (lf 35737416605713) (lf 66526426882121) (lf 139105067245789) (lf 119859250413626))) (node (node (lf 1812127763) (lf 66524279136297) (lf 1013431976446263456) (lf 3457327)) (node (lf 10478164998020038606868) (lf 139101174472891) (lf 138554573168812) (lf 3440993)) (node (lf 7181017131) (lf 62128917192777) (lf 16712130775) (lf 126453501706256)) (node (lf 1080969475564830864) (lf 1794139) (lf 2056431) (lf 136352327729216)))) (node (node (node (node (lf 4764917767) (lf 126458467762266) (lf 4764917767) (lf 4764917767)) (lf 133053390684339) (lf 68725987057749) (lf 3260675)) (node (lf 47832446984211) (lf 136902151184565) (lf 62129454243913) (lf 3506491)) (node (lf 106113677893785) (lf 1441222253865271344) (lf 132507057856721) (lf 3285391)) (node (lf 7315234829) (lf 5973385299) (lf 136905775456473) (lf 100066027552796))) (node (node (node (lf 24740957921293) (lf 138553901154406) (lf 24740957921293) (lf 24740957921293)) (lf 12685058197) (lf 6510338135) (lf 3178773)) (node (lf 119307817394327) (lf 1414162721943142426) (lf 1925227) (lf 3293509)) (node (lf 1368103) (lf 7047028807) (lf 135806129692851) (lf 3252619)) (node (lf 166029477363750) (lf 135254830153943) (lf 16846315739) (lf 117659958689846))) (node (node (lf 10035389090457605750792) (lf 100617327796375) (lf 12987084341976450662480) (lf 3195173)) (node (lf 6107127819) (lf 68723570860077) (lf 68726792478797) (lf 3490135)) (node (lf 7046832169) (lf 6241755149) (lf 13724936101522781667380) (lf 3473791)) (node (lf 62126769446929) (lf 66526426865689) (lf 139104664527069) (lf 131953878499386))) (node (node (lf 5570256915) (lf 66524816023593) (lf 194621209395299) (lf 3277107)) (node (lf 121506572230805) (lf 139100906021037) (lf 16040943847) (lf 3162467)) (node (lf 7181000715) (lf 12396716465226405969936) (lf 16577880247) (lf 136349106503696)) (node (lf 63225878454323) (lf 12765570287955625000986) (lf 1958111) (lf 1835104)))) (node (node (node (node (lf 9740205152083120300038) (lf 136354072559706) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3557187605) (lf 68725987057693) (lf 3416479)) (node (lf 47832446984199) (lf 136902151184537) (lf 66528037642313) (lf 3309885)) (node (lf 106113677861009) (lf 106115288670369) (lf 1085498367919587536) (lf 3457393)) (node (lf 15906218155) (lf 6241853525) (lf 136905641107641) (lf 117658213859356))) (node (node (node (lf 11543904397) (lf 138554169589866) (lf 11543904397) (lf 11543904397)) (lf 31339772796967) (lf 778327) (lf 3490073)) (node (lf 6789122479188201341064) (lf 102816351084699) (lf 1630362445917274154) (lf 3342663)) (node (lf 3691307015) (lf 5436416009) (lf 1126035163149394098) (lf 3539321)) (node (lf 1450033) (lf 1108007568621101206) (lf 16846119099) (lf 128655075131446))) (node (node (lf 7674566190327676371080) (lf 1107986675685179542) (lf 123710025179297) (lf 3326245)) (node (lf 85232590957988797898440714) (lf 35738221912093) (lf 13429734148749316948012) (lf 3440987)) (node (lf 12416524455) (lf 15973613710) (lf 139104664576181) (lf 85771570872336)) (node (lf 106114751733905) (lf 66526426767385) (lf 1139548161054703836) (lf 1572928))) (node (node (lf 99516339658901) (lf 94300641405253634983526424) (lf 1612345848116297766) (lf 3408183)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 70926084186217) (lf 3424615)) (node (lf 12483657899) (lf 132506252353681) (lf 9150697582724241866934) (lf 102264782405656)) (node (lf 63225610002451) (lf 137453853442267) (lf 8658067553) (lf 1982578)))) (node (node (node (node (lf 1006739467) (lf 131956428636256) (lf 1006739467) (lf 1006739467)) (lf 7852236853) (lf 139103053766813) (lf 3547567)) (node (lf 14362542231) (lf 33539064487979) (lf 13282196226605859799080) (lf 3440961)) (node (lf 1008911880453062800) (lf 106115221553312) (lf 1085497268139327664) (lf 3359091)) (node (lf 12684992653) (lf 1761367) (lf 1121531563521802424) (lf 128653330300956))) (node (node (node (lf 139279) (lf 136355683172466) (lf 139279) (lf 139279)) (lf 1396146674501828646) (lf 14967070935) (lf 3522845)) (node (lf 1946378259) (lf 1126003273486385306) (lf 137454927315179) (lf 3260753)) (node (lf 127005875314855) (lf 1486246156249423882) (lf 2007157) (lf 3391869)) (node (lf 7583703081) (lf 66526426882133) (lf 14020102025498824900700) (lf 138550679928886))) (node (node (lf 1543675923) (lf 66524279136309) (lf 123709622460577) (lf 3162411)) (node (lf 14631256219) (lf 95509714830349899516968988) (lf 139104127639725) (lf 3293533)) (node (lf 15637815465) (lf 1712209) (lf 138554908754100) (lf 1179664)) (node (lf 864788446778294416) (lf 136904298930329) (lf 1139544861982818492) (lf 126456722931776))) (node (node (lf 1237015) (lf 136901614297269) (lf 135255904026855) (lf 3522871)) (node (lf 1812127759) (lf 139100905906333) (lf 70926084153393) (lf 3309929)) (node (lf 1417261) (lf 63227623530515) (lf 66528305946681) (lf 119856968712216)) (node (lf 11289920815357093109778) (lf 137453719216282) (lf 8658034753) (lf 123159664394326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d72422c1c50ec9 0x6c2423c1c50386 0x1d243204849807e 0x1992426c69b1097) (w 0x214637b884f8e6a 0x214e40d848d1045 0x1a6a42ac3d50f05 0xf543c348578e92)) (q (w 0x41242cc83b103e 0x1f4c216885b81a2 0x187c351485d902e 0x20b442a881a8d47) (w 0xc3c30e86a090ab 0x1cd4399485f8c92 0x1c52431c69f10c3 0x1f2238ac7330e6a))) (q (q (w 0x1d24330486581a2 0x219e42587308cc3 0x1ccc373c7350dcd 0x21a6218844e8e67) (w 0x1f2a435c48d0b09 0x1b8a436c80f01a2 0x1d1c2f1486f9096 0x1d2439848718c42)) (q (w 0x21d63a486e290e7 0x1b8c43bc7490e8d 0x113c43dc5e310f3 0x1a1e3a4868690fb) (w 0xdb43b3487f8dc6 0x186c37c48819052 0x1cc2441c47b0df3 0x22162f1887790ee)))) (q (q (q (w 0x12b2439c8730ce9 0x1d24388488782b2 0x1622445c7471113 0x187c325488d8e66) (w 0x19443978708911f 0x4e40d744d989b2 0x2f40b182be9123 0x225633087109127)) (q (w 0x1e8244bc1c3061d 0x178a44cc8130816 0x187c3a9489b8ea2 0x191a325c64b0bc6) (w 0x1e8244ec6670e32 0x1fc12a489f8592 0x228e1b6844e9143 0x1ee2452c0d1020d))) (q (q (w 0x6c2453c829027e 0x160c28448a982da 0x1b8c388830f089e 0x1ce433648ab8d36) (w 0x4940fe864d0cdb 0x22be132823e915b 0x1582184c2cb0611 0xb342e048b1845a)) (q (w 0x1412459c5f30a96 0x141245ac1bf0932 0x1324246858b0e2a 0x227408347158be6) (w 0x22e61108208916f 0x22ee0c981970bb1 0x22f608781110fb9 0x18c245fc4dd0a2d))))) (q (q (q (q (w 0x154c29b46318e5e 0x230e26e84be9183 0x2316186884d0211 0x119a463c28d0259) (w 0x1bac37448c986e2 0xc7a466c6a11197 0x186433c48cf83b2 0x2346437844c8c33)) (q (w 0x1a72081c4310206 0x1b4a34ec73f0e82 0x234e37186d38e92 0x1a2246ac0d90fd9) (w 0x236632188d78e82 0x236e3e086050f91 0x1f6a46ec5f91049 0x1f0a46fc80d0c0a))) (q (q (w 0x1b4c39e48d591aa 0x238e30a86b091c3 0x178a472c6570646 0x67418e474d8e9a) (w 0x231a473c2f90bba 0x15b41d748c78526 0x23ae30d866691d3 0x1622476c7490ce9)) (q (w 0x15d412a48ef90c6 0x23ce0f482aa91e3 0x1924121861d0cf9 0x23de39a86ca91eb) (w 0x23ee1d488f98c8a 0x1cc4363c7490d8d 0x2226444864091fb 0x1d3a47fc6190c89)))) (q (q (q (w 0x199e2f186670e32 0x187c33549018366 0x1ebc1e187bc8cd7 0x1d0439f49038f66) (w 0x241e30e8648920b 0x4b2484c3dd0b3d 0x994411490b82b2 0x193a486c7b30fba)) (q (w 0x1a0609286810e76 0x187630e86e90899 0x195a487c6a70645 0x17c230ac1250c2a) (w 0x154c2cf46578ade 0xc640c882ba9223 0x1554485491385c6 0xaf248ac59f0b42))) (q (q (w 0x1984371491785ce 0xc3248dc1b31233 0x136409248cd919a 0xaac46b867689b3) (w 0x16a42f8491d848a 0x248621e85f0923f 0x1b52491c42f0899 0x249e36489258e82)) (q (w 0x24a641784a11079 0x24ae2b185530b35 0x24b640284a11001 0x24be2fb85f31045) (w 0x24c62fd86011045 0x24ce3ee85fd0fcd 0x24cc30285ff1045 0x1ecc2fe87bc9267)))))) (q (q (q (q (q (w 0x1b3637c86cc926b 0x4b233cc84f0cf1 0x167c2d0823102be 0x74c18e484f8332) (w 0x168249cc2f9126f 0x15a4427493b87b2 0x46418d831f07be 0x23ec084484f8506)) (q (w 0x10dc21a87fc91f7 0x24fe21b87ea927b 0x250616582c90f4d 0x178c18688570e8d) (w 0x1f2c164879c8e8f 0x217e42f810890af 0xee2340c68104ed 0x11a440e49438aea))) (q (q (w 0x1f6112807c928b 0x251e3cd80c51019 0x252640d85fd1059 0x252e0d9889d0211) (w 0x83a4a6c4ab0a31 0x1e72298c2270a62 0x1d424a7c7cb0186 0x192632487518dd6)) (q (w 0x20ea4a8c64b0211 0x24c6498881f0bfa 0x254e17082010575 0x203230dc61b0e2d) (w 0x1c5e3cd8825081a 0xb444aac16d0559 0x49c095829a92af 0x256e0e0830e92b3)))) (q (q (q (w 0x1c8a4aec5ed0761 0x257e34587238e6a 0x14624b0c1790575 0x1d2438f496389ca) (w 0x1d2626385188e3f 0x203a34ec69d0615 0x1fba4b2c7b10272 0x1d0433b49678862)) (q (w 0xaea4b5c72112d3 0x25be0b1896d83d2 0x162a4b8c2290601 0xd7c1ad49738e62) (w 0x25de2f5896292eb 0x25e611082290579 0x6d24bdc69b0615 0x1ce4303497d8cf2))) (q (q (w 0x494001864d12ff 0x260e0b3816f1303 0x9024c2c7410e41 0x5b40da496b92d6) (w 0x1ebc2b78806930f 0x15d42b687ba9313 0x181c00147bb9312 0x64418c46078c12)) (q (w 0x18260be817905c6 0x90237ac8d70de9 0x1c4a310c6210cea 0x23ac0d74713920a) (w 0x90c439858a9313 0x262e3a0866290e7 0xc0418c498d8d12 0x49c094898f83b2))))) (q (q (q (q (w 0x264e0b687d29323 0x26562f685e50801 0x171230fc61f0d21 0x1a1c39e4691898e) (w 0x266620b85be932f 0xc3a4cdc4c70b81 0x1ccc2c5499d84ca 0x268626e84c0933f)) (q (w 0x175a4d1c36d0a11 0x9943fc49a589ba 0x157445d49a78fae 0x176a4d4c5e50256) (w 0x262c39049ab844e 0x262e4d481788e43 0x176a4d4c03f0ec9 0x26be20189ad8a7e))) (q (q (w 0xaaa382c7190e09 0x1d0438149b183ea 0xc624d9c6770e07 0x144c27149b58502) (w 0xb0c34482ac8a27 0x131c2ee46178c2e 0x26de30f82a88d13 0x145a44ac8950361)) (q (w 0x1ce436049b9898e 0x11824ddc6a70d83 0x122c24149bd86e2 0x270617385da937f) (w 0x270e0e181c10ed5 0x9524e2c4c90b89 0x16bc20049c783d2 0x272e26485069393)))) (q (q (q (w 0xd7237bc7350ded 0x13cc1a949cd89e6 0x146c0af84aa939f 0x19e40d749d18a2e) (w 0x25a64b486d493a7 0x157a4eac16d0f81 0x275e2cd85a1045a 0x7924ecc3c90b11)) (q (w 0xb020f2c1e7024e 0x11a43f041e783d2 0x122c2d049db8fbe 0x58425449dd84b6) (w 0x14124efc59b0b3e 0x225428349e188e6 0x27961b8835293c7 0x16d425f49e789da))) (q (q (w 0x9540ab814293d3 0x17ac1d749eb84b2 0xc7c114831c93db 0xc4bf86a693df) (w 0x88c18d46a78646 0x27c645c820912ff 0x27ce0f581f31301 0x27d62e982310ac1)) (q (w 0x27de17382e5084d 0xc7418d815b0535 0x27ee0a1825293f3 0x179c4fec2e3057d) (w 0x2396472812493ff 0x280618f81990635 0x1fa24e9c9d30489 0x112a501c5f70c0a))))))) (q (q (q (q (q (q (w 0x1bac38d48cd919a 0x24462b18910940b 0x176a503c4f106a5 0x5842cf4a098836) (w 0xfc3ac4a0b8b36 0x283e437844a941b 0x21c0824a11820a 0x81c29e4a13886e)) (q (w 0x190a50bc5b1142b 0x21dc2c44a198e82 0x286e2a088778bc6 0x1d2a50ec87b0895) (w 0x178c1f68a1f924a 0x288621685f70812 0x4e00982730159 0x7d41f789690481))) (q (q (w 0x236415649698702 0x28960618a131447 0x175a513c3d90765 0x23fc0844a298342) (w 0xb6c1854a2b8482 0x23bc1854a2d8bf2 0x14fc2c248ef8bfe 0x1462518c48b145f)) (q (w 0x13242594a3383b2 0x28de21e89e6946b 0x28e62f784a10a39 0x1b5251dc10f0635) (w 0x3441f8885b1432 0xe0c1bd86a68dab 0x28f62b2859c9433 0x147428b819d09c9)))) (q (q (q (w 0x89c11882ba947f 0x290e437844e9483 0x17c2522c0c30209 0x7402e4a478b62) (w 0x17622183b8803b 0x112a524c40907e1 0x41a469c3ef11a6 0x1aea324c5e30c92)) (q (w 0xc19f86130d32 0x1ba650286e89497 0x123e24783670a05 0x112a502c8ff0481) (w 0x422365c6cb0dce 0x412373c3a711f2 0x102c50e4a439486 0x293e0eb831e949b))) (q (q (w 0x1b3a528c1550285 0x1d461d485e30ea2 0x2872529c74b0bc5 0x102450e4a55882e) (w 0x29661728a3a94af 0x178c39f87410e95 0xc8a3a5c5bf0e7f 0xbec51d46b18d62)) (q (w 0x297639e85c094b7 0x90422588750ce9 0x297e287859a8ceb 0x1d42367c6eb0d9d) (w 0x187c3a94751812a 0x298e2f182af14c3 0x299637686a31459 0x1d4c33fc6a50cfd))))) (q (q (q (q (w 0x9a4533c5e30482 0xb441554a698112 0x29b608c831a94d7 0x41a537c3bb075d) (w 0x4a40a14a7190de 0x2540824a7384a6 0x222e44585e294eb 0x94a53bc48d08e9)) (q (w 0x80c29a4a798502 0x1aac1914a7b8aaa 0x140c38985be8d57 0x11fc443848894fb) (w 0x29fe06882ae910f 0x190632088751245 0x170a43ac1590951 0x3441f849238a7e))) (q (q (w 0xee404d83e49503 0x1abc19143e5875e 0x2a0e21a85e28d5f 0x14cc29e82270ac1) (w 0xc8c471865c950b 0x238e39985848cbb 0xc8a543c4570635 0x1bac36c49bb9376)) (q (w 0x298653085e28db3 0x112a544c0950481 0x29841554a6594ca 0x2a0c43c844c9517) (w 0x287c1f748798812 0x64c0bb4a1f8bc6 0x10f44de42b18562 0x2a0e2458584937b)))) (q (q (q (w 0xc3a546c4a10a2d 0xa142cf4a8f84c6 0x2a4e21f89c89523 0x285a54ac443139d) (w 0x15c402e4a178ade 0x21ae2fd886a952f 0x216a54cc60510d1 0x16a4504485b886a)) (q (w 0x291e2b78a469413 0xfda524c42d1491 0x18044514a9b8882 0x22d62fd88b49147) (w 0x229248ac5631229 0x18144664a9d8862 0x295e2168a56919b 0x234a521c4311485))) (q (q (w 0x10f41a948d3885a 0x21e62188878953f 0xa455c5ff1155 0x184c00146118c22) (w 0x182e30580028c27 0xa306c60d0005 0x193409240038c1e 0x193632781248c1f)) (q (w 0x492327c6510249 0x195409246518ca6 0x194e3548322824b 0x178a191c6ad0645) (w 0x1d3c2f146558ea6 0x18ee3a0863a8bc7 0x18aa31ac7350c69 0x1bac31b462b8e32)))))) (q (q (q (q (q (w 0x18f6375863c8c6f 0x18fa316c6a50c59 0x1ce4377463f8d4a 0x1aa639c86b28d4b) (w 0x197a32cc7390cb1 0x1cec305465f8e72 0x193639d864c8c17 0x1892329c73b0ca5)) (q (w 0x1cbc30646258e5e 0x193e397864e8c1b 0x1afa355c72f0d55 0x1c3c00146ad8e1e) (w 0x194638786508007 0x1b0a191c70f0645 0x1b8436f46b38dc2 0x184637086108d7f))) (q (q (w 0x19ca357c6e10d5d 0x1a6430946738d32 0xc262fc83088c27 0x1b5234cc43714e9) (w 0x10ec1dc46c3886a 0x1b7e2fb8a568dab 0x25a2370c4370ea1 0x17dc43c46eb8866)) (q (w 0xf1c1df86ae8ddf 0x1c3e255851c878f 0x161a38cc0c714d5 0x1cc428285c1060e) (w 0x294c438861b120a 0xccc472472f8bc6 0x124c24a88e48e6b 0x1cee06e82bc8e73)))) (q (q (q (w 0x141a3a0c8710d35 0xc0418d474f9116 0x162447e83a68ea3 0x21e606286988ea7) (w 0x178a4b4c4eb0be1 0x2343094a578e0a 0x42453ac09314d7 0x2a8e16c86149543)) (q (w 0x1702552c2f70639 0x1d0418747138e26 0xc3c431858a954f 0x2aa60f4853690c7) (w 0x284a555c16911c9 0xb9c2ee4aad818a 0x2ac604a885e955f 0x94a559c4c90e9d))) (q (q (w 0x2f41fd4ab582aa 0x2ae61b88464956f 0x2aee44d89070209 0x170a55ec6a30615) (w 0x2243a94abf8e7a 0x2b063a0830a8ea7 0xfb429384b10b7d 0x14941f743ed920a)) (q (w 0x170a258c5c30e32 0x65c2734ac38a4a 0x2282562c4bf098a 0x9a43a94ac783d2) (w 0x2b2635786fe8ea7 0x2b2e1e480870dcd 0x2b3627585730be1 0x63426b86af0e15))))) (q (q (q (q (w 0x2b3e01d835a8e17 0x2392568c4f106b9 0x78a569c4d509a6 0x2b5618f831b0332) (w 0xc7256bc2c30635 0xc7a56cc1d305c6 0x222c2814adb8a2a 0x2b7e27885f095bb)) (q (w 0x1adc1944ae1887a 0x14fc2cf4ae38c26 0x103406384b095cb 0x31420683ee8963) (w 0x2ba611885dc95cf 0x2bae05e81e90579 0x28ea576c7230dad 0x26ec1c54aef8506))) (q (q (w 0x26ee30a870c8717 0x135a578c4c90b7d 0x77418e44d78e12 0x162c10e854e95e7) (w 0x26c1db454f8b0a 0x2bde2ab853495eb 0xe3257cc26f0249 0xe361d283a900d6)) (q (w 0x1b7635586dd0831 0x12ca45fc4e9117d 0x1c0257dc34d0686 0x15045784afd8c2a) (w 0x2c0629f853495ff 0x2c0e16082ef02f1 0x832582c2e7057d 0x2c1e16082bf0446)))) (q (q (q (w 0x902584c8d10209 0x1a6c1874b0b83d2 0x2c3e1658746961b 0x170a4b4c56b12d1) (w 0x21c4a8457f8afe 0x2c4e0c881789623 0x13144f4817509cd 0x2c5e2698502962b)) (q (w 0x1d2258cc07f0765 0x77418f4749836e 0x187630e889a9637 0xfea58ec2850631) (w 0x8841074b1f8b52 0x167a590c25904ae 0x287412d8b238776 0x13bc2f84b258616))) (q (q (w 0x17c2594c565164f 0xa5c18f4b2b89d2 0x2cbe14b85a0965b 0x2a602780a90211) (w 0x1672598c2cb0615 0x176a599c55904fe 0xaea59ac55905d6 0x1c8c2934b37841a)) (q (w 0x9fc2cf45278e9a 0xba410082bc9673 0x2cf6118855e9677 0x168259fc2ff0bb9) (w 0x2d062b284a50512 0x2d0e25481290abd 0x14725a2c5b50be1 0x155459c4b4786be)))))))) (q (q (q (q (q (q (q (w 0x1a742e14b398ac6 0x2d260d085da8d3b 0x167a5a5c0850209 0x81429b4b4d8516) (w 0x13842ec4b4f8aaa 0x2d4e171831896a3 0xfba5aac20713f5 0xb442584b5781fe)) (q (w 0x2d660af84a88963 0x11fa5adc53f0b39 0x65c0bb4b5d89e6 0x129c250814296bf) (w 0x2d8e26f85d896c3 0x2a825b2c03b06b9 0xaf25b3c1070182 0x1ba42834b698462))) (q (q (w 0xe94007832896d7 0x15042e1400f874e 0x1cce399844a96db 0x1852329c6530d69) (w 0x11da5b7c1c9039a 0x42209ac495026a 0x44c18d4495812a 0x2dce142831a96e3)) (q (w 0x2dd6357872b0a99 0x216a5bbc48b090d 0x88c1044b79812a 0x2df626389e896f7) (w 0x11fa5bfc66f03f5 0x1abc3954b818942 0x2e162508b5c9707 0x113a5c3c44106b5)))) (q (q (q (w 0x1b3c39248e391c6 0x2e2e29f852a9713 0x159425282990b41 0x2e3e0aa8140971b) (w 0x113c2c58501061d 0x21c446588610d36 0x14225c8c89b0e9a 0x1ba61b688a30dd2)) (q (w 0xe925c9c381074d 0x150447743a58702 0x21c1c086e6972b 0x2b162d98ac48dcf) (w 0x1ac25cbc1e904a5 0x1baa5ccc1fb0ce6 0x28aa375c089018e 0x187c1564b9b810a))) (q (q (w 0x2e7e33f8242973b 0x17625d0c2950b41 0x6dc18c4ba3833a 0x2e9e2af859c974b) (w 0x2ea627885ad0be1 0x2dae1b68b6b1145 0x13bc5d5c56b0be1 0x31c1f74bad8b5a)) (q (w 0x2ec62b485a0975f 0x5ce307865f02e5 0x102c3df82f10f1d 0x105c532465f8812) (w 0xb6c20b88cc94cb 0x2ed616885c49767 0x2ede24b849915a5 0x184a5dcc06d1159))))) (q (q (q (q (w 0xc2a5ddc0c9019a 0x183a5dec26b05aa 0x18425dfc1b9037a 0x4925e0c0cb019e) (w 0x18525e1c1b9037a 0x88c2ed4bc584de 0x2f260138a4a978f 0x269247dc08711f5)) (q (w 0x2e0c2a74bcb8b4e 0x17b406c83fa9707 0x11925e6c41f0bca 0xa4c18f4bcf86e6) (w 0xa3418d4bd183ae 0x2a925eac2f317a7 0xbcc18d4aa583a2 0x2f66302889a97af))) (q (q (w 0x218e0e1848d10c5 0x41a5edc0c712ad 0xd625eec0c5086a 0x265c4e24bdf808a) (w 0x6ca4cbc2d112ae 0x1bdc23b4be1825e 0x275c5a189de97c7 0x277e3358be093af)) (q (w 0x14225a1c2270419 0x5b444a4be58e22 0x16cc2f848959396 0x14cc113820897cf) (w 0x13442e04be98a7a 0x14cc113853c97d7 0x2fbe0c1898097db 0x11fc24481590281)))) (q (q (q (w 0x204c1ba876297e3 0x20725f9c1c30382 0x16cc5fac7c902da 0x26341544bf78b6e) (w 0x13145af84be97f3 0x2fee2d78be896bf 0x4a40ab820f04a9 0x17c2590cb210286)) (q (w 0x169c2f84bfd8b4a 0x4ec099898097ff 0x300e20b89969803 0x14aa602c1c50eb5) (w 0x58c0f34c0783ea 0x2d120f3c1af048a 0x1c4c2824c0989e2 0x16842cf848b0a7e))) (q (q (w 0x302e32983268e27 0x14aa606c4f117cd 0x19ac0d74c0f930a 0x304e2788bfe9823) (w 0x2a3a60ac1f5047d 0x74c5a94a8f8386 0x18343138030982f 0x189e2748b5e8063)) (q (w 0x6d22e9c5d31679 0x2c0c15e4b3d97f2 0x5940b589809607 0x2fe60978b9682d7) (w 0x19ac30f81af0552 0x306e27685f09833 0xaa260ec1391035 0x239260fc1eb059a)))))) (q (q (q (q (q (w 0x13242e04c2185b2 0xb401789809847 0xbe2d38ae0805b 0x14ca612c4690a51) (w 0x30a62b18c278aa6 0xe9a60ecc1d0f65 0x30c3d04c2b812a 0x3143d04c2d8f9e)) (q (w 0x30c604a8a2a985f 0x1952619c5630a65 0x30d616589b7936e 0x100c557c5ab155d) (w 0x16dc1604c37898e 0x30ee1c088d29873 0xafc15c85b10419 0x30fe2ae85d8987b))) (q (q (w 0x1622458c8b10a69 0xf0c3ec47338e66 0x13040d082ba9883 0x5d42da85eb0496) (w 0x311611482ba9887 0xbbc26f85a7187d 0x31261778b36988f 0x312e2f388bb02f1)) (q (w 0x3112626c4df0981 0x102c3d34c458442 0xf543b94c4f8812 0xf543bf4c518f4a) (w 0x102c3c84c53902e 0x137428c4c558f92 0x1854379846c98af 0x2ff62b68bfc98b3)))) (q (q (q (w 0x316e4bc820d0579 0x313c3cc84171031 0x31762a08832989f 0x317e3b885410ed9) (w 0x118a630c5e50771 0x154c2ec4c63884e 0x1b2e3658b9298cb 0x1c5a633c4690f69)) (q (w 0xa5418f4717989e 0x31ae27185d898d3 0x31b620183bb08c5 0x1672637c09d0765) (w 0x31c62af887590ea 0x52c10d83470e69 0x17042df8503030e 0x141239ac5f50a0a))) (q (q (w 0x31d60e18c73891a 0x269263bc2e70631 0x14624d2c4dd15d2 0x12aa574c4a109d6) (w 0x31e628d851f09d6 0x16ac2ac82eb0bb1 0x31f61af861c98f7 0x2ec263fc29518ed)) (q (w 0x13742ec4c818512 0x3642db83fa9907 0x17d42648adc990b 0x321e0b684b495bb) (w 0x14123a9c3c90ea5 0x13cc2f84c899116 0xd542f783569917 0xd5e276851c86ab))))) (q (q (q (q (w 0x210a646c28516a5 0x24be49788250bfa 0x237650188dd0fb9 0x12a2501c5a51181) (w 0x178a647c4ed09e6 0x1dda441c4691106 0x1df2648c7d30792 0x1dd2649c7750aea)) (q (w 0x1fe264ac7bd0792 0x2ec264bc77b0792 0xf243c04c99850a 0xf144114c9b8786) (w 0x1df264ecc9b0f16 0xc7a64fc7ff07aa 0x327c4044ca18502 0x250c3f54c9d993a))) (q (q (w 0x328e10782529287 0x1f9a652c35f08c1 0x31062b485751882 0x179465182b504a5) (w 0x2e4c5c4852c994f 0x129c4b14b898702 0x32ae2b6853c9953 0x73e30181cf0e9d)) (q (w 0x31923a7c29714d9 0xfec38b4c658b4a 0xb9418d4cad8806 0x22144354caf852e) (w 0x1a2634485069963 0x32ce35880410c25 0x2d72289c19d0a25 0x15a45994b5d8ae2)))) (q (q (q (w 0x2cd62d58b349667 0x2732546c4eb1519 0xa0c3d64cb58886 0x2f560878bd4996f) (w 0x327a65cc11717a1 0x158c5014c9b9936 0x327e2d78caa9407 0x29ea655c10f195d)) (q (w 0x16ac2f84a7b8ad2 0x32ee22183ae995f 0x2e12540c4351501 0x17d44e54b858aca) (w 0x2fb62b68bec9397 0x2d3a5ffc4e917fd 0x16946144cbd8b62 0x30362208c0c9853))) (q (q (w 0x27125b6c5f316d9 0x10dc61549c58bea 0x2e4e2198b929857 0x315a548c5691521) (w 0x169c4d24c5789d2 0x32fe2798488934b 0x2b9a4f6c44313d9 0x10d44524ae7886a)) (q (w 0x2d562b78b54914b 0x12525dec5f31779 0x15b45fd4495886e 0x2f662188bd897f7) (w 0x311a630c5e918c1 0x17ec63a4c478256 0x265e2fa899698eb 0x2fc258ac5b51629))))))) (q (q (q (q (q (q (w 0x18046014cc189e6 0x32a60938ca89807 0x286a658c5fb1961 0x15d41f24a1b8be6) (w 0x29f62fa8a7c87cb 0x1a72565c4371595 0x159423f469d8bf2 0x2dae3008b6a9987)) (q (w 0x1b9a562c4f11589 0x10dc47d46e7886a 0x238e2fe88e291f7 0x2872550c4371541) (w 0x17cc3974cc58c0a 0x1c4e2fa87128e5f 0x281a65dc5711975 0x16bc5f64a078882))) (q (q (w 0x32f62b18cbc97db 0x32fa582c5ab1609 0x18042474cbf8ae2 0xe9621983a4891f) (w 0x2a3a219c5fb15fd 0x15c46604a8f8c06 0x2c3e2fc8b0e95ff 0x218a61ac5f91869)) (q (w 0x17d444a48638c06 0x331e0cb84e2912b 0x14d2664c95916a5 0x100c1fd45618ac2) (w 0x33360c688e49997 0xc62667c46908ed 0x88c1074cd184f6 0x3356256848099a7)))) (q (q (q (w 0x335e417848d1085 0x127266cc5af0be1 0x5546514afd95fa 0x33761928a1899b7) (w 0x95266fc2310b39 0x33862b4859d044e 0x1302671c20304a5 0x123441f4ce589ce)) (q (w 0x13245b54ce79056 0x20345c987fe99d3 0x15044054ceb9042 0x169457b4ced900e) (w 0x2b9c47085c299df 0x33c6076811c91c3 0x33ce1ba83710239 0x254a67ac1d31919))) (q (q (w 0x2aba4a9c12b02f2 0x7644da4cf789ba 0x33e604d88f0936b 0x33ee103856f04a5) (w 0x22c267ec5b10575 0x117c28f48b1840e 0x81c2b7853699ff 0x34062b785608a6f)) (q (w 0x340e2ba843f1689 0xaea682c55d16a1 0x46c18d4d07832e 0xdae1b58ad29a13) (w 0x33ea685c4f10981 0x1fda686cb5502aa 0x343e3fc87fb0a82 0x20e2688c2010259))))) (q (q (q (q (w 0x1a52689c83d0a82 0x12342c346958ca2 0x345e22084009a2b 0x184a68cc56d0a65) (w 0x3442060c0c1017e 0x346e16082bf05da 0x34760e881d71a21 0x1ac268fc20719f9)) (q (w 0x16ac2ec4d2196de 0x348a692c55d1a47 0x34a62ae8d2789c6 0xf7c04f4d2b845a) (w 0x157a697c3d91a5b 0x14a2698c2070402 0x6746924d33930a 0x6742604d359a52))) (q (q (w 0x3442672cce50983 0x15cc12a8257027e 0x17cc39f8b6c9a6f 0x2c0658085c29a73) (w 0x2e9a69dc8710e7a 0x21c455f4d3d894e 0x12942af8a3c957f 0x46418f4d3f852a)) (q (w 0x116c2d14d418526 0x2244394d438ba6 0x2482439c2690792 0xa5451e492189e6) (w 0x179c2f28b809a8b 0x35260fa82409a8f 0x352e2d582eb0579 0x16a451485a90bb5)))) (q (q (q (w 0xce41de88e49453 0x11341a7818b02a2 0x13c186830f1532 0x18ac34d86e3009a) (w 0x13630286471096 0xc62027c2850ac1 0x1384096415183b2 0x3cc02980348317)) (q (w 0x5f428d85dd034a 0x15640968b5f09c2 0x16742f68352806b 0x14e26e85130a22) (w 0x167419cc51506a5 0x14c2ec85e90bca 0xd3e061879880a7 0xc62315c107114a))) (q (q (w 0x16ac15d405380a6 0x14a439081ae9a9b 0x14c2ac812c8e43 0x14e18c81d302a2) (w 0x14a0a8c66b1151 0x122c5ad405389da 0x354617c812c9a9f 0x35560298d5385ea)) (q (w 0xaac0b680c30f3d 0x190c6abc8d70552 0x154c2ce4d598c56 0x7d45c44d5b8ac6) (w 0x1fc43f68469012a 0x1f0c3f587ad0fee 0x15a41dd83f70fe6 0x35142d185ed0ace)))))) (q (q (q (q (q (w 0x17442ea85cd0b3a 0x315c17384ed0a32 0x129c6ad81d900a6 0xd3a5c4c9671aaa) (w 0x174467f4d4581a2 0x168a67fc59d0b42 0x146428e85d108be 0x31a45c48cff0bd6)) (q (w 0x14c6aa81d9094e 0xa54147818a80a7 0x26cc11f418b80a6 0x7d42348139190e) (w 0x2e26275847e9367 0x2b2267fc2e71a99 0x53c24f83450726 0x12e42968529065e))) (q (q (w 0x26cc0d7847708f6 0x1be4475846902da 0x19dc4c2867b0e0a 0x19de09c81f5047e) (w 0x2b2614782950259 0xb9c6914d5580a6 0x165427685189abb 0x74c0298d231abf)) (q (w 0x35860c58d5505f2 0x358e04a80850ef9 0x74c0298d5f0bb1 0x357e0c58d5505f2) (w 0x3ce079817d0349 0x35963d4816d0f6d 0x16a418e80f30845 0x28dc6b08d5f0b4e)))) (q (q (q (w 0x62c6aa82f903a6 0x179c2ca851881e7 0xbe407985dd0bbe 0x14c0c58d5503a6) (w 0x177c116855c81e7 0x295a0c5c5a501e6 0x259c4d98c87126a 0xf5450e49b388d2)) (q (w 0x26cc3f84a578bfa 0x2e243f987c30fee 0x295c3f74d5584b6 0x1fe46aa82830ef6) (w 0x102c3f64a5792ce 0x295c6aac7950fde 0xde01b80fc9abf 0x357c01b822b0259))) (q (q (w 0xc5c0ee851308ca 0x21f201bc4c702b6 0x1fbc1ea80fd8bfa 0x206a115c9670ef6) (w 0x1f2440e88211366 0x3554087822a9367 0x131c2f28a570ff2 0x305447f8b4a8457)) (q (w 0x3143c84a5781a2 0x1ddc04387c49abf 0x1dd404387ae9ac3 0xdc41154d639ac6) (w 0xdc28e831d06be 0x17a4079818b09c2 0x16ac2d385e70bca 0x146201bc5a50b52))))) (q (q (q (q (w 0x179c188818b8b9a 0x6c444e88a48457 0xf542fe84489acf 0x246648c81b09ad3) (w 0x28cc6b5c27b0259 0xdc2e5851903a6 0x30526b6c5e70456 0x1e243ba87830272)) (q (w 0x19fc4658d690eee 0x1fe42fe86551136 0x35a612d844512ce 0x4e40d786791829) (w 0x1f2440e881b02da 0x1f0a33cc8210f66 0x1fb43fb87eb0dd6 0x1eb43bd8795075e))) (q (q (w 0x17942f484590842 0x100c2d285a90b56 0x4b41468d690cf2 0x74c1af8d6d08fe) (w 0x28cc28c8517036e 0x8ac01b84030b96 0x179c2f280f304b6 0xde2d285a70b56)) (q (w 0x8ae4d987490cf1 0xdc2f3818b0631 0x178c2c084768317 0x160633288eb0dee) (w 0x11a409c822b035e 0x20843d989671036 0x1f2440e816d1046 0x15f423b422b88fe)))) (q (q (q (w 0x186437b8529182a 0x6bc3318665130a 0x5b40fa84690272 0x1f1c3d88817101e) (w 0xc6a33cc811102a 0x5b43e1474985ea 0x4e42c081af1367 0x1fc43fb84690ff2)) (q (w 0x4e452b45818fe6 0xfc3aa876d0ece 0x4e44a54a339ace 0x1d6c3e58085007e) (w 0x5b45194a578eee 0x145a519c11914ae 0x28cc18d85cd06e2 0x6dc2c081dd0bce))) (q (q (w 0x16ac2d280370316 0x1eb43f980f30b4e 0x2e241158679086a 0x16ac2f385e501e6) (w 0x6dc2d285a70b52 0xdc41ac422b8316 0x1a3447588a90076 0x1fcc0b680d1055e)) (q (w 0x6dc2d385e70bd2 0x27ec0f487c30316 0xdc0c581d90bca 0xfc3b445818b56) (w 0x160233cc16d0b9b 0x16062f385e508fe 0xb0c17d834f0559 0x2d740f489fa869f))))))))) (q (q (q (q (q (q (q (q (w 0x1e6449e80c3055e 0xd3c18d81150c56 0x198c33488d7120e 0x1d8c0b6803f1152) (w 0x17942c088110f8e 0xdc2d385a90b56 0x62c0ee81d9036e 0x160601f8d66869f)) (q (w 0x8ae115834f0fdd 0x20b21a7cc110ca9 0x195249ec7bd0272 0x205c2fe803f02a2) (w 0x259c40887c70ec6 0xfc4544151888a 0x2e2601f88a49467 0x359e44d8c11920e))) (q (q (w 0x1d626b4c44512ce 0x4bc0f481f504a6 0x5b406881af055e 0x235c3358d690ed2) (w 0x7740db8a530caa 0x35a62fe844512ce 0x1db46b6c16d0b01 0x35b43b74d6f9066)) (q (w 0x35bc6b488351ae3 0x5443e181dd036e 0x62c0db81dd0456 0x16ac2d485a5006e) (w 0xde07985e50b4e 0xee20a8c37506ad 0x17d42f1418b887e 0x35a604a82428457)))) (q (q (q (w 0x2fba53cc56f14f1 0x35be0d981af004a 0x31326b9c0c31695 0x9ec0274c4d82ea) (w 0x35d60e1830c809f 0x9126bbc07f0771 0xa141294d7983e6 0x2e862528ba09af7)) (q (w 0x20326bec4430ffd 0x1043084d7f8882 0x360e3678cea9b03 0x36160e0803f10bd) (w 0x1cb2603c381180d 0x8640fe854d0ce6 0x2c8e29f8b228ce7 0x1f8a6c3c5c30896))) (q (q (w 0x209a6c4c9c3108e 0x6cc45487b70272 0x36362648c869b17 0x16402b815d03c1) (w 0x5761328aa680af 0xb6c20685f911c1 0x23860e8831c83c3 0x2e1a553c56b1241)) (q (w 0x67402c4b8789e2 0x4bc66a41a38346 0x364601f81069b1f 0x29cc2b04d9381a2) (w 0x2216442858694e7 0x2a8a6cac40f0d5d 0xd846664aa385aa 0x2c5a6cbc5090a0a))))) (q (q (q (q (w 0x103c3584b1786c2 0x104c6ca4d998826 0x366e101812c9b2b 0x2bf2378c6f108d9) (w 0x2409e4afd82a6 0x2f126cec1af0362 0xc3444b82c7058a 0x19646ce4bc58386)) (q (w 0xe644354d9f8c1e 0xf2c32c8a1d1b3a 0x1954358860f0cd6 0xc340b68bc5058e) (w 0x196644b826f04d6 0x12d26d0cd1104a5 0x10242264da38e0a 0xf2c1e88ad29b4b))) (q (q (w 0x1cf42bf8a1c9b4f 0x15fe438897b10e2 0x28f24bdc0cd0c0d 0xf7c2cf4a3d8942) (w 0x135e32784d69b53 0x1e5a6d5c07f12a1 0x368c1154dad8186 0x2e7432a4daf8992)) (q (w 0x36c62188ac0973b 0x4b2580c9051601 0x8c41804db385ee 0x36de1798db29b6b) (w 0x36e615688d90215 0x36962fa836d1b49 0x1ffc1b684170c39 0x181a6ddc5f512ce)))) (q (q (q (w 0xccc3534dbd8122 0x7c1ce805f000e 0x112c22685c30696 0x3a40738107020a) (w 0x18f448388cb0e7a 0x105c155868f0d0e 0x17dc21882d10186 0x3442048b08803f)) (q (w 0x348202fc5f70862 0x6c05b434b86c2 0x2eba00dc229045e 0xe4c2a840b78816) (w 0x73e1b681ce845f 0x176a1cec36d0a0d 0x29b2218c5a50aa6 0x169c2894551851a))) (q (q (w 0x18f623285db0bbe 0x2c92536c5fb1a29 0x127a592c6550d46 0x127e23b847b065e) (w 0x54211dc23b0211 0x4c411f4d2183ba 0x3fc122426784ce 0x3244bd4dbf836a)) (q (w 0x3706264850492f7 0x4c46e1c97b0c1d 0x307c6df82cf026e 0x19fc3358a630552) (w 0x36f26e2c6550c3e 0x10f44644dbd8116 0x371e147831a9193 0x5b44db4dc9825a)))))) (q (q (q (q (q (w 0x14a4117852c936f 0x1a94396846b045f 0x3602235c60f0c2a 0x5940d74d818086) (w 0x141419a849c9b97 0x12760c3818d0a0e 0x373626e84e90a35 0x4925e7c11b179d)) (q (w 0x26dc4014dcf9b02 0x374e2cb84629ba3 0x2c026eac5a907ed 0x36545e14b018812) (w 0x3444798b009baf 0x13060c884c09bb3 0x1fc3308be104ad 0x2f8618688c50d36))) (q (q (w 0x2c926edc16d0551 0x2c9630289239246 0x16237fcd950dfd 0x11a46d740338066) (w 0x377601f876080b3 0x377e43a822718e1 0x216c6f0cac70555 0xc3434d884b0d0e)) (q (w 0x8a42ec4de381a2 0x80c57b4de5845a 0x379e57c830e95ef 0x2aea6f4c4690a59) (w 0x9bc26c4deb958e 0xc3c639836109b3 0x1c4445582c7058a 0x181443887470d36)))) (q (q (q (w 0x37be2018a1c9bdb 0x37c62b7820319dd 0x9bc4ddc9bb09b5 0x1d1c18782c7058a) (w 0x19626f9c8710d36 0x1966455836106ce 0x19626fac34509b5 0x1814438869b0e62)) (q (w 0x1c0c25c46598386 0x94a6fbc46914a6 0x33626fcc2230452 0x70c5874cd98ade) (w 0x195e2d286569bf7 0x95a6fecd811785 0x4246ffc12f00fe 0x26341564e01836a))) (q (q (w 0x6a4c6c16d1152 0x283c6c9401b8252 0xc2701c5f70812 0x20c1a88021031e) (w 0x3a415685c50102 0x18fc30f8905148a 0xb4437686e5111e 0x12844fd40218186)) (q (w 0x1e9a018c569050a 0x30aa074c7a30a82 0x102440b418f87d2 0x110440b43519086) (w 0x1b8c22584091c0b 0x210c3de84951096 0x12542048a0e9c0f 0x9840e381249c13))))) (q (q (q (q (w 0x382e185830d04ba 0xb5430a81cb0099 0x36646ca8e0b05b2 0x212c371869b089a) (w 0x212c24a4e0d892a 0x7044ce4e0f8d36 0x267470487da933b 0xfc46e87ad1c1e)) (q (w 0xfc5584e098882 0x1efc558c1c104ca 0x382646e8e090fd2 0x2374704803f1c0d) (w 0x9741308c209c13 0x383442f88c506c6 0x210c0e0803f012a 0xf041de89030fce))) (q (q (w 0x23741cf8e090786 0x30861c0852a90bf 0x492706c4410f61 0x1a641308e0f9782) (w 0x58c09781ac9c23 0x2f403f82bf04ae 0xc3408381090586 0x17a4351866b111e)) (q (w 0x70432a81ad8bda 0x1b7c3ed4e13807e 0x1fa270ace130882 0x385646e8e151c26) (w 0x346a70bc4090fd9 0x77e2f481df0322 0x385470cc3c30ff1 0x16ec2254e1b90be)))) (q (q (q (w 0x1b8c70ec5890616 0x191442588610d36 0x1a6c3988e1c9c3f 0x387633e88ed1196) (w 0x2e54477854b03fd 0xaf400182c30cde 0x8c00481e900da 0x1a646b48241017a)) (q (w 0x387c70e8095092a 0x17a414e875904ca 0xf0c3ae877111ba 0x110436f876283ff) (w 0x1dc43b783c311df 0x7fc3b74b959c36 0x1d1a42fc85f03ff 0x232c2c4844b0b76))) (q (q (w 0xc3c34f86a110c2 0x16ee12d88dd0382 0x20f41af81df0a39 0x228c22780bd0916) (w 0x218446581070b16 0x1a6c34f86a11096 0x16ec0e0803f061e 0x47c12d88dd0786)) (q (w 0x346c0ca80fa8b77 0x386e2dd87f88d3f 0x1a7e17685e90d3d 0x217c1438e1b0fad) (w 0xc2a42fc75f172a 0x1a6c34c844b01ca 0x19f447689071196 0xb040c98302972b))))))) (q (q (q (q (q (q (w 0x20f2181c5e9057a 0x122c28081b70a3a 0x218434d858b061e 0x290c322884b06be) (w 0x1a4428d4501820a 0x1b943dc890506ea 0x2ecc22581b70386 0xf0c3c7841705b6)) (q (w 0x183431c80d68d23 0x10403686df1487 0x9040848105026e 0x387c70e8a651ad2) (w 0xf0c3488265012a 0x386e22088188d23 0x99404a8501018a 0xf0c34887bf0f4e))) (q (q (w 0x21e47024501853a 0x42444e81b48d23 0x4bc03f8163113b 0x17a412982550582) (w 0x110438b4e1d8bda 0x10c05f89809c3f 0x1fc08481050082 0x1fda05fc5ed04aa)) (q (w 0x24145b680bf040e 0x9ac37686e5111e 0x299422581bd0372 0x1e5420b82db1766) (w 0x2a1205fc3c311ba 0xafa372c5ed0bd2 0x38860d08bb3832e 0x4343fc80bf0ff5)))) (q (q (q (w 0x387e70f844a817f 0x387a711c9790605 0x1fe41e188dd10f6 0x1c9a42fc85f021a) (w 0x1fba70fc52b035a 0x17b4491485f90be 0x389622087629247 0x113c70684950092)) (q (w 0x38a66ca81249c4f 0x38ae0c487ad04ba 0xf042cf853f0b82 0x248c2048e270776) (w 0x1b8c39e830d0296 0x38b62f688710d36 0x190c48285ed1b0d 0x38a26c3c84b0dc6))) (q (q (w 0x2dd4714c5c10312 0x104c22783a90656 0x38a2717c095081e 0xeec1e0859f0a7e) (w 0x361c3d6825d1c5e 0x1a6c371830d0296 0x1914425890511ee 0x15e42f68e2d0c86)) (q (w 0x1cfe39f89229c53 0x8c00583851485 0x125434c8c2b0752 0x248e36387ad012a) (w 0x1a6c3718e270619 0x1b429549239246 0x1aac31c80d7070a 0x1eb424a86990046))))) (q (q (q (q (w 0x52c71540d78e3e 0x1a6c39e830d0b82 0xf042cf853f01ae 0x103c20489230776) (w 0x38a42f6873f0826 0xe164838bd881af 0x1b452140d781ae 0x35a412080230012)) (q (w 0x1eb404a84950d32 0x212c476873f0812 0x1b606b830b0d36 0x1b206bc03f1c49) (w 0x17a414e82bd0586 0x129c28e463981c2 0x389e0e088c49247 0x2aec4a881a91b7d))) (q (q (w 0x195433f866b012a 0x38414e806c9c53 0xec1aa406d821a 0x2374036885e9c57) (w 0x38b604a895080db 0x10c7074e2f81ae 0x2544707c26101ae 0x7a404a8a671576)) (q (w 0x237442f810d0c72 0x1eb403682d505b2 0x17b42f4853c80db 0xef41b186b08c73) (w 0x38ce2268e318782 0x112c22783691b31 0x38de29e87f69c6b 0x1ac422683490b7d)))) (q (q (q (w 0x38e61e083bd1b32 0x25471dc0bd1575 0x72e0e5830e9c7b 0x38f43d64e3f84c2) (w 0x382a036c8dd00da 0x38fc35886af1546 0x1a6c1e083bd06c6 0x102443886df0c3a)) (q (w 0x25450286989c17 0x1ec402486ee9c7b 0x25418781070eb2 0x195455d869b111e) (w 0x38fe06c80bd10e2 0x1eb434d80950c41 0x4b2310c2c30616 0x188415f80fb032a))) (q (q (w 0x36c207dc5e903d2 0x3ec15e81958586 0xa6405885e91c7e 0x2374036825b0522) (w 0xb72036c10d10be 0x194c19440b18d2a 0xb761b6883c81f7 0x389a310c03f12a1)) (q (w 0x1a561618653807e 0x2aea036c06d0ff5 0x1b8c1f7844b0742 0x1024321884b124a) (w 0x38fe05e8d909c4f 0x38fc05e8e270fd9 0x43406c88dd0ebe 0x56434f8d109c4f)))))) (q (q (q (q (q (w 0x167405780b304ae 0x34c42f6828b0b3e 0x2bc4858bb08167 0x95412982e905da) (w 0x17a471380b3057a 0x1b42f6885f0516 0x110406e406d8ff6 0x2b9a176c06d0167)) (q (w 0x212c36981050742 0x1ec45328a2d0d36 0x192c34c469f8f1e 0x38e234fc69f0da7) (w 0x24146c382d90c2a 0xeec2cf853f0c86 0x17b442586e30896 0x1a7c130825d145b))) (q (q (w 0x1a7e38b88dd0d32 0x38b416c82d51b9d 0x2996096873f028a 0x2544130825d1b9d) (w 0x814532817f14ce 0x2d3a532c09503d2 0x29925a7c5ed0bd2 0x2d3c18187990196)) (q (w 0x2d3e12e860e94cb 0x29946e7c2db0e7d 0x1a7e34f871711ba 0x170c71c82611545) (w 0x19fc465873d0482 0x14ac39387250e3e 0x7a45b483028e3f 0xeec2cf853f0e3e)))) (q (q (q (w 0x1e8c3cc83810d96 0x2546e785ed0bd2 0x110446e87170d3e 0x1eb442f806d05da) (w 0xafc0b18e288d3f 0x1a6c185830f0586 0x17a404a824111da 0xa4418187ad03d2)) (q (w 0x217c46e869f04b6 0x2ba2176c2ed00da 0x125234fc1a10332 0xbb43fd4725941e) (w 0x167c3918b8a85db 0xfbc1dd86d70e4f 0x1c9a469c38111a6 0xe0436f874d0776))) (q (q (w 0x1e640f482070f46 0x17a416182db057a 0x1c9e39f828b0bda 0x34c42cf4a658882) (w 0x2da62f6828b15d3 0x95411880af0b3d 0x17b42f48303057a 0x1c5c5324e278516)) (q (w 0x299605988dd0882 0x37fe4a88dff0369 0x234a532ca650ff5 0x386c469c5ed018a) (w 0xbb270dc1e90f4e 0x1f5c42f806d14ca 0xe9c591852a80db 0x1d3412d86cf0e46))))) (q (q (q (q (w 0xbb62f68a671136 0x2aea036c06d0fdd 0x217e2208095128e 0x41a532c0950f59) (w 0x27f405e8699141a 0xc640af812d0322 0x14fc11385c30586 0x241c1dd8b2f0b3e)) (q (w 0x21c444d8a1d0e7a 0x2c8e2f682970bd2 0x38a64178b811079 0x206471cc0c50da5) (w 0x1c5c59187a70f7e 0x2c8e08b810f0882 0x17b441789290901 0x1864122812f0272))) (q (q (w 0x7a440c88790c8a 0x1efc22080950f4e 0x43c59185f70c02 0x35c1e187249253) (w 0x38642254725902e 0x1d5a591c84b0dc6 0x390643c8495007e 0x1c5c49787251646)) (q (w 0x112c4378bdc9647 0x240c3c78a0d0f62 0x24bc1cf8b231c87 0x45c0878b238e2e) (w 0xf0c3b749299252 0x24a622089289c8b 0x1cea723c0d712a1 0x17a414b8d870586)))) (q (q (q (w 0x38bc3258e409c93 0x1ec47248bdc9c97 0x392c3c787bf141a 0x2872724c4410e2e) (w 0x43c7244e4b8776 0x2102724c929022e 0x3141f783810a7a 0x17a42f687171032)) (q (w 0x190c49284410f4e 0x1efc3b8803f092a 0x45c0878e490bee 0x14f441f4e499252) (w 0x210c3d28ae70702 0x2494371844b0786 0x1c9472086431096 0x17a41cf87171c86))) (q (q (w 0x3936220892f0bda 0x45c08789291c92 0x248e0ec89229253 0x392667a84a71a21) (w 0x234c41c4e4f965e 0x234c3b64e518f42 0x393c7284e538eae 0xa0c2258da50776)) (q (w 0x81c0f485f70bda 0x39566988a909c9f 0x395e5a9819113f9 0x95c2ce81591a22) (w 0x38fc72a80af0abe 0x394c72786ed111e 0x7a410382010fda 0xa0c08b810f0bd2)))))))) (q (q (q (q (q (q (q (w 0x4b271fc5f70bda 0x37415e8e4f85c2 0x244c0578b2f02b2 0x43c2f4825504a6) (w 0x14aa729c5ed0506 0x20f43918e4916b6 0x234c1f786010dae 0x1e9c40c8381018a)) (q (w 0x7a41038e3f1082 0xa0c08787171ca6 0x395a5adc5ed1252 0x11045ad4e3f8bd2) (w 0xf45354b5b80da 0x223c0838105000e 0x3141c08ae70db6 0x1e9441f88170d62))) (q (q (w 0xd8c1b483c3077a 0x81c43d844d0896 0x29ae0628c3a807b 0x1d5c3b1876d0786) (w 0xe045734c3b8ede 0x1c5c01e8c3a9cab 0xf62208207125e 0x1e9c38b8a6b1031)) (q (w 0x210c1e184411082 0xf64978207007a 0x1e9440b80c51575 0xfc61d4a6b8786) (w 0x1bb444781090dca 0x95403f8a6b0896 0xf449787170bda 0x28460628a1094d7)))) (q (q (q (w 0x43c5ad844114d5 0x1b44948283022e 0x29ae1b6861c80db 0x112c1b683c31075) (w 0x1b43f74b5b889a 0x395e3258bdc80db 0x396601f8e2d0f59 0x299c4a882d51c1d)) (q (w 0x7a40bf873f1576 0x10c5e04e0f8eb2 0x494516869901ae 0x51471682d905aa) (w 0x383c102812d0e7e 0x1c7a516c759012a 0x1b2c1c083bb15ca 0x28b43b68e250bda))) (q (q (w 0x100c3ac809503d2 0x39643b8471f9cb2 0x1b446e87d70e3e 0x28b60d484948e3f) (w 0x1a9a372c71f0dc9 0x1b2c3ed4ae586c6 0x1f9c3f283c30882 0x381c5518e329c1f)) (q (w 0x212c13282610dc6 0xfc32984951862 0x1b420180951c1e 0x240c7044e0791ba) (w 0xe7c3728e071c13 0x19d2372c71f03d2 0x210c04a83c304ca 0x381233ac7e90f7e))))) (q (q (q (q (w 0x19d2702c44b0786 0x23740f4871f0dca 0x1c7c0ff806d0806 0x19d6220842483ff) (w 0x1b40ff86e5821a 0x3d407682bc83ff 0x7fc33a871f8bd2 0x146c4e141ff80da)) (q (w 0xd7c0db812d032e 0x232c34d844d061e 0x254120867d11da 0x3b415f87ad03d2) (w 0x17a408f87d701ea 0x96c03688dd0806 0x1b940ff82990522 0xfd421240f580da))) (q (q (w 0xa4407a871f0606 0x391207ac1ff00da 0x19f4465844b007e 0xc0e04a8c310482) (w 0x4341818e090eb1 0x1b446e8403073e 0x7fc07a81e904b6 0x388a07ac06d0cea)) (q (w 0x17a438f842507ea 0x1b40ff80f50607 0x7fe725859e81eb 0x237420185ed0516) (w 0x1b9603680f51a62 0x23ba476c3c31c29 0x386408680f51c2a 0x1dc4476884291df)))) (q (q (q (w 0x23b608680f511de 0x16ec2258c5f1119 0x237420187f90786 0xa1c12d806d021a) (w 0x3d4372820711da 0x16ee03684290fae 0xfd471380bf0fad 0x1c7c1818425023e)) (q (w 0x2fe07a806d0b76 0x1b405f810f0ce9 0x17d440f406d8fde 0x3d61f0859e817f) (w 0x2afa181c3e10b41 0x76c28e44258812 0x290a0edc375094e 0x1041d3806f80de))) (q (q (w 0x1b1c50981090086 0x21c37686e3111e 0x19d60e187468b77 0x10c410646e59026) (w 0x223617880ed166a 0x125432388eb0361 0x1d8c06b81c111db 0x30843b648ef8f62)) (q (w 0x294c01f8a43930a 0x22ec29f855312a2 0xe041764abf8bd2 0x24443ac876d05db) (w 0x2afc09682991cb2 0xa442cf4abf83d2 0x372148c5ed0ab2 0x17bc0368441111a)))))) (q (q (q (q (q (w 0xa445328abe9c0f 0xafc0b188ef157f 0xeec2f482f1021a 0xa64488820c91df) (w 0x28642954e098522 0x10c4c287a31c1f 0x254452980c5019e 0x108c2ee4e159576)) (q (w 0xafc09681971c47 0x1f5a712c4410bd2 0x2236220888d11de 0x4b41778e071c49) (w 0x1b4148888d1c12 0x1b72446c3bb0bde 0x30ac22588ef8722 0x23dc371836906c6))) (q (q (w 0x86c322884b009a 0x70432984951862 0x1ec43b180d7012a 0xbc455f82be9c13) (w 0x309c1064abf8bd2 0x12a2712c5ed0bd2 0x16745f8817909ba 0x4a40958c7b0ab2)) (q (w 0x382455f80b51c4a 0x384178810d057e 0x11042f785ed0bd2 0x10c205ac1e90b72) (w 0x108c59a4abf8846 0x31ee2208abf041a 0x1b92704c0c10d61 0xbac372c12d03b6)))) (q (q (q (w 0x17bc63d82c305de 0x31ec0364e258882 0x17a46134c7b8bde 0x70c41c4e278bda) (w 0x1e8c04a82ec9c5b 0x389c50e840b0cbe 0x2d408f8e2518f6 0x381c0f485ef00da)) (q (w 0x100c21840b5911a 0x1b8c5c9844b0fca 0x1254322884b11ee 0xbc4086875d007e) (w 0x102c50742ed812a 0xbb43c9865f90f2 0x2d4176c7ab0fb6 0x17bc0368441111a))) (q (q (w 0x1141aa40b58fde 0x65c0bc84dd06f2 0x43438f82bb0bba 0x2ea43cc5e905e2) (w 0xfba05dc0190532 0x1cea446c6d90742 0x5e263dc4410bd2 0x4b450585d113d2)) (q (w 0x31ec17780b30582 0xa442f785ed0bd2 0x23e45c945d18776 0x11042f786e491f3) (w 0x2e4c716830c8dcb 0x191442588f70d36 0x1e82505c0950d32 0x70c3dc4e078cea))))) (q (q (q (q (w 0x102c06288cd1416 0x4b40ed8a031c0e 0xbbc16185ef0dca 0x1fbc22082ed05d6) (w 0x21e408f85d118f6 0x2d62f7806d016a 0x131c27085051025 0x204a176c5e90bba)) (q (w 0x77c1af836d0a36 0x100c07685cf089a 0xbc42f7812705da 0x268c40941df8ec6) (w 0x1c740ef8d11094e 0x35c0e081ad0dda 0x167c22087db0ec6 0x77e5d8848b0bda))) (q (q (w 0x3ac0d284c71911 0x3ae17885e9057e 0x6bc10d81490161 0x1d1c351866b112e) (w 0xa7407581630caa 0x3ae0bf80e10b72 0x20e401f83811c3d 0x7946c480eb0ed6)) (q (w 0x167c29f820703d2 0x6965d8848b0bda 0x100c0228c7d06a9 0xbc42f484e10bba) (w 0x1746445850885db 0x6943ae87e306da 0x2ec424582ed1b12 0x86c6cb41a583be)))) (q (q (q (w 0x1d1c3518711112e 0x1dac3ae865510e2 0x95c03f8951007e 0x51425381591b12) (w 0x4342f681a51a22 0x5161458bb10916 0x1b961dd83c1077a 0x21e63ee8e130ec9)) (q (w 0x4342f7806d0dca 0x512372c0b50516 0x220420283a9064a 0x21f450e86cf00fe) (w 0x129c0ac889b04ae 0x77c0d28d111682 0x4342f6828b1762 0x34440aa8356828b))) (q (q (w 0x17742ed84e10b26 0x228c201835f1026 0x6b4376844b089e 0x1f6c3b180d70382) (w 0x290a0d2c4410bd2 0x77e43e8a5306da 0x3ae2f680eb1a9e 0x6b4466c03f0ed5)) (q (w 0xfc0d940eb81d6 0x19ac075875d1347 0xbb40f28d890caa 0x19ac4d1876a81d7) (w 0x77e6c4865503be 0x14740f2c35f10f9 0x5542ce853f03be 0x6940758d1102b2))))))) (q (q (q (q (q (q (w 0x5140578257025e 0xbc42f6828b0bde 0x21e410381e9021a 0x1b4372810d0516) (w 0x242a075c0b50bde 0x2cd42ee8bb1032e 0x94c38f82bb015e 0x17a417880eb04aa)) (q (w 0x17b414585ef00da 0x17a462640eb816a 0x138428d41458bde 0x1fb20d2c37503aa) (w 0xe845ab41df8882 0x14241a484471c2a 0x7a40e181ad0a0a 0x1b6432a83c1040e))) (q (q (w 0xbb643887111136 0x1e4c3f2840b11a5 0x1e842058e508dcb 0x167c29f81e905da) (w 0xeec5d8848b0bda 0x17bc37281a5040e 0x30ba0d2c20703d2 0x7a43728abb05da)) (q (w 0x17b42cf853f040e 0x1fc1dd8bb10916 0x69468881db0176 0xeec03e85ef03be) (w 0xd0c525407d8516 0x14ac4c28a528177 0x1f440688210702 0x17b41dd859f0a7e)))) (q (q (q (w 0x81c0f4828b0882 0xbb606e82be834b 0x1104372cd551439 0x1b40d287ef10f3) (w 0x2d4075811f0bde 0x2c0c0ba812c834b 0x2ec40ac80dd0582 0x95412980af0522)) (q (w 0x2d414580eb034a 0x1b422085ed0bd2 0x18143eb40b58bde 0x2d605a80eb8fde) (w 0x1faa0d2c1391201 0x36f448748d38886 0x2f741c783410082 0xccc44783ef07e2))) (q (q (w 0x187432a8a1d124a 0x3142058abb14a6 0xd040218cb29203 0xfc45ee8387071e) (w 0x2494199888f07de 0x294c30e8655143a 0x18ca485c0c50816 0x234a04cc0990c16)) (q (w 0x4343cc40b5816a 0x30c412080d7172a 0x1f6c1e18265012a 0x1dba319c8170f62) (w 0x254413289a3807e 0x24cc3d6809514ce 0xda407d4a0b83d2 0x4dc09c837b06c6))))) (q (q (q (q (w 0x9141d383a9089e 0x212c30c88f70dc6 0xfc04a84950c8a 0x1f9c3ae87ab0786) (w 0x4340f489331416 0x2d449981e90c66 0x9943d240fb8882 0x25455d8a67018a)) (q (w 0x1e3a521c1e91417 0x290c4818a4b949a 0x197a521c9330886 0x1e4c3d58b578786) (w 0x24cc5218c2f8fce 0x24cc220863301f6 0x256a07dc1e9016a 0x1a8c0d6863384b6))) (q (q (w 0x35c521c6550382 0x137441a4c4d8ec6 0xfc5214c7b9076 0x1da263ec76f1487) (w 0x1db2644c76b09ba 0xfc02180411c1e 0x353e5e08bc29967 0x25440d681070126)) (q (w 0x96c13583351966 0x176c29f88770b0a 0x21843918403080e 0x1d3450e887d111e) (w 0x31f41e185e90caa 0x14aa0d6c2f1189a 0x28743918403135a 0x1f941e183810e9a)))) (q (q (q (w 0x6b42f487db0fce 0x20fa0d6c10d05e2 0x1e7a4d6c7a51216 0x21e2626c8331216) (w 0x77c10389ad0786 0x7a407d8207035a 0x2d449985ef00da 0xf0c5b540fb8882)) (q (w 0x1dbc0e78c7a835b 0x2dac41c41cf898e 0xdb43dc48798eda 0xf0c0ae887d0eb2) (w 0x6b43f141cf839e 0x73c0d6c7e70eba 0x5e425784dd1b12 0x177415d84c7032e))) (q (q (w 0x17a4086871f05e2 0x5740d48950839f 0x223c516830e8ebb 0x2ddc2c54a2d8d46) (w 0x4e44078a2d0e6e 0x9945ca8d69025e 0x1ec43ed87990786 0x2dde2f785ed102e)) (q (w 0x6f40dc82190161 0x57443b8db11416 0xf0c32f82650b72 0x1fe4505c3c31496) (w 0x2ddc6178a4b853a 0x2d44998441039e 0x73e07d85ef00da 0x2e56143827d0259)))))) (q (q (q (q (q (w 0x30be2f482ef1a0d 0x1b3c12d88a11725 0xf0c43c889b10ee 0x6b426385ed18fa) (w 0x5e426e8d890a7a 0x177429f8197098e 0x1c7c17885db0576 0x6b62f685e9021a)) (q (w 0x287444d888d1575 0x17b45ca82548e3f 0x22362058a1090f3 0x2aec36783e9074d) (w 0x284644d83e9943a 0x22343ca4b958786 0xf0c617887900fe 0x14fc201873298fb))) (q (q (w 0x32ce2f48d230bba 0x1fc12a825b032a 0x31f41e185ed172a 0x30bc65941958ff2) (w 0x95443c825b05de 0x1e4c1e1888d00fe 0x77c0d681950fce 0x24cc2f680fb039e)) (q (w 0x2d62f7806d016a 0x1d940868e390f35 0x1ecc48680951b0a 0x2f0a07dc7dd1266) (w 0x96c187830b05a6 0x2345ee82551b02 0x2aec34d890700fe 0x6562f688711136)))) (q (q (q (w 0x2b9205ac0b50fdd 0x113406783cb07a2 0x212c46581070896 0x1a6c35080910116) (w 0x6b601f899d1b0a 0xafa05ac0b511a5 0xbbc0cb8a2907ea 0x17a44b041cf8bd2)) (q (w 0x17a41778bb28f27 0x58c48c844c8fcf 0x17a42ee82bf0806 0x107c06c83fe90f3) (w 0x1a443d2499d8bd2 0x26bc50e46918f7a 0x2d1a4d7c5e910ee 0x2d9c3584a298916))) (q (q (w 0x81c3f38d2495cb 0x1f9e2f482bd025a 0xf0c4d74b4785de 0x2d1a5cac83b16cf) (w 0x10244094b47824e 0x10243b14bb3907a 0x17a47104c7d8ee2 0x1e8416d883c9967)) (q (w 0x1e8406288129a0f 0x256c11d81b29b13 0x704351866b111e 0x6b613281ac8477) (w 0x2c26cbc2db0afd 0x6c4137826b0306 0x1a8c335895b061a 0x204c48588389c0f))))) (q (q (q (q (w 0x10443584e0f8f42 0x277c12b4415882a 0x384e09781b493bf 0x2062703c1c11c0d) (w 0x194a6cbc7991b2e 0x206470ac2cb012a 0x387e3e387b10ec6 0x12846c2825b0b41)) (q (w 0x1ea43e5875b012a 0x38543e44e218bda 0x385641287b30eca 0x1f52712c0d10e3d) (w 0x382e3d4875b1c16 0xfc716c23b0ca9 0x389463e84090f7e 0x237470f8e151c16))) (q (q (w 0x2e4a705c441016a 0x19141dd87d111ee 0x25424a8e211852 0x1ec270ac7a90f9e) (w 0x2aea70fc4411c5e 0x2543ad8e2181a2 0x3852717ca0d007e 0x97409c804d06da)) (q (w 0x12540e08d851296 0x38563d4875b012a 0x38bc70a864b1149 0x382c3f787eb1c3e) (w 0x268270ac0b50fd6 0x35b42c0881d02c6 0x180c3b2881f0382 0x385446f88db0c0a)))) (q (q (q (w 0x1fac2f785e91c16 0x1e4246dc441016a 0x1ea43e388df9202 0x389439f88189343) (w 0x1eca705c9a11282 0x237438b8e0b10be 0x30a43e8485f8fd6 0x23763e387911216)) (q (w 0x254705c0c31575 0x1e3a70ac7b10f32 0x3894068840b0da6 0x110430288dd1c2a) (w 0x20840f488c08da7 0x190c46b89b10556 0x251c3e48b790592 0x1b4c3d9879b101a))) (q (q (w 0x1fac2f685e910be 0x2d446d810d0882 0x217e1328d848da7 0x1ea43e98ab10eb5) (w 0x205c42f876291b7 0x217c1c28b7890bf 0x23924d8c441012a 0x9bc203840506d2)) (q (w 0x112c54c82c5058e 0x1a6c371830d12b6 0x240c0e08d931096 0x26c43d887590f7a) (w 0x20324d8c4411266 0x110446d89b101f6 0x2d43f586d31266 0x1f4c5ab879081f7)))))))))) (q (q (q (q (q (w 0x2542208b771c42 0x26c63258b7891b7 0x24cc46d87c9101a 0x102c38f48db8882) (w 0x1ec470ac0d11563 0x236c3d987a90f1e 0x43422089330fd6 0x1f5c05a86d301f6)) (q (w 0x1b4e55086b081f7 0x254432a807f13bd 0x1f0a499c5ed11b7 0x31438f49df816a) (w 0x1a02719c7911c3f 0x6cc16982d70292 0x19a4350830d061e 0x1da464484be9c73))) (q (q (w 0x3892644c5ef0bd2 0xfc06b8e4598fa 0x391672287629ca3 0x394472281c11265) (w 0x14aa72cc4410516 0x4bc391834f053e 0x15641c08ca30e9a 0x176c3b68e5b8a7e)) (q (w 0x17a46f182c30862 0xbfc0964e5d8bda 0x167c14884a7006a 0xa2c2f785e90b42) (w 0x7a453140358bda 0x69c01a80af04aa 0x100c72e81b71386 0xfc06b80d11c4a)))) (q (q (q (w 0x24ca72ec28b0bda 0x5b46444e5f8516 0x190c0f488d7055e 0x2bc06888a504aa) (w 0x211c0e080350ec6 0x397472f81b71386 0x1fac2f6811f1cb2 0x277c07d828b016a)) (q (w 0x228452240358882 0x211e6c381e9023f 0x38943cc8819003e 0x25062f687171282) (w 0x212c3438de11489 0xb242f6830d0d36 0x7a454549c38186 0x28e40ed89fb1913))) (q (q (w 0x6dc0e18bf31026 0x270c22085ef0bda 0x11043cc82c90186 0x176c72d87a29387) (w 0x17a46f182c30862 0x5b45314de18bda 0x27ec3cf81e91bc7 0xdd40ed8dcd1472)) (q (w 0x37840db81c30f42 0x34471284030816 0x4344a089c39386 0x17bc2f68441006a) (w 0x3ec14580b50fd6 0x239201ac7ef13be 0x256c225826f080a 0x1a6c371836906c6))))) (q (w 0xf0c452884b009a 0xb1c42188190ee2 0x38d26f0c2cb058a 0x1d8c40c8bbb0786) (w 0x232c54e8107102e 0x24c34d86a11096 0x7046f088c5061a 0x350ce451ca2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(7,846849518089057878094811643976),(9,84629271881429188815798289),(13,6973684499365963677840),(14,62870636630567371377090700),(15,563003283695091741),(16,7160007540521496982210376242503696),(22,15717511525130361974661126),(23,139104731619553),(24,75264524651099022461124776),(25,62870636653085369849487502),(26,41376765180742666655209832167074676801),(27,1139548710609158337),(30,2810231492345751409153404587392014986957799511),(38,47688021975274435626455125396348346382),(39,623997346740450137962416890034),(41,1139547611097211064),(43,594274090083926924079702065292),(44,37783175123059703584374826),(46,16510541974),(47,4612122917624391098390),(54,5111756547286994776383318823518295),(55,27203893362069565578756102),(62,1551071831648839763210021683336664226114800749156649082967),(76,25993897478173524536410118),(84,5801442614438789629821725043728398),(88,37478951172067865624117276),(89,14966554779),(90,67708074011070051841679454),(91,104575662488404121520398365),(93,3911128619624664481798),(95,1080987064529297504),(96,224852074258438),(107,122605210910735),(116,9298248970029465772060),(117,15033958529),(121,139104932995265),(122,75264709168096399968370840),(125,554664543110365133473804656734),(126,544988887534731344),(129,38689205310393581171818510),(143,708176058198369892656310870045),(146,222104838832168),(154,13208413748962376736809),(162,1139539913307807917),(168,132506721845393),(174,4722911470105966075952),(181,2176950011520534855686),(185,32038674276311596202786826),(197,135254628819094),(199,103366589081324454855237659),(202,37055942504207341293102011406583308314),(209,8744693534779314937998),(210,4722830405312002261006),(214,2596448040076840404213586494677009),(229,11806492703664302792721),(231,76473561169208987493032109),(237,1121528814339694737),(239,1826906),(240,4612208486017445404701),(242,941322697374941272),(243,6288294768480509702892160167493654),(255,616568497504865517270960160860),(277,233104854622302),(279,921139219441970303187357696050),(285,130870942763140580599013390),(307,1396182408629731369),(328,9335174020214291865753),(344,12685041835),(366,9298239945236414078993),(374,9224353924940186337436),(385,75264709114053204439924888),(388,11806479192865622130736),(401,220457719136328),(412,1085498367718178993),(421,279803768429039432424491483185),(423,576512432571498534),(424,9298276025712023183453),(426,1704078),(427,132506722107568),(437,309519165997517736970058792977),(450,19261038657),(453,34457559077345613054541842),(454,6937420966373282454330931436748870),(462,111225898279994891748900881),(466,12618090910408166268998),(483,1824024375511933004),(498,1117015867790123191),(500,1062191242912175682695350378518),(502,4650209049288385189583074884517069763633700946),(522,1837521980522823709),(530,38690238436157450376405052),(536,1139547611231649980),(537,114852565094406983399596124),(565,61479310120983581885907971940762877992),(583,13577312604388663763017),(586,157236001693710),(590,7464818089662154145019176805572648),(591,891425031574052344718489354278),(600,63145348290971402350547985950191345693),(608,1126030764498362541),(619,33853944816841031007174696),(620,2515318405289453831147565816905772),(640,23021304880203291795525289668760107340004470743105),(649,130307833077937),(659,4722888963654916227154),(664,138005152481459),(667,1126034063570198711),(679,7627107077052457967525339046019156),(680,1013416031648391321),(688,76171551124786456609325234),(703,316950433453469274220672852028),(704,409860004905304081),(733,874014080813049715731963543577),(742,128652524994575),(744,4722875446808451612720),(745,134706416558269),(753,28455207006),(771,213856219643910),(772,128655813968043),(773,216055242899462),(774,218254266155014),(775,213308745809960),(776,222652312666118),(777,224851335921670),(778,224853617901608),(779,1878104952422088730),(780,3449143),(781,3481969),(782,576514084926357584),(783,3547451),(784,70375052591121),(786,3252489),(787,137455128633530),(789,10552519480648845975566),(790,3547409),(792,3252501),(793,1441253594174595089),(794,3449113),(795,3514649),(796,16309280946),(797,3416349),(798,626471412655433664724085383328),(799,3547421),(800,10589007612394074726480),(804,70375052623886),(805,19261292638),(806,216057524879400),(807,218256548134952),(808,220455571390504),(809,4722789856972772655121),(810,28992077918),(811,1139544312361238711),(812,299615645609506272418881560630),(814,162183602864200),(815,316941969976580766939499388957),(816,3383599),(819,20335034462),(821,3547439),(822,3186995),(825,36272091640008663909163026),(826,576522881019158588),(827,297140370178357800864439533623),(828,1053921481601671183),(831,3547447),(832,36269877760486248263516184),(835,3383611),(836,7464553207369674258485549325746224),(840,86447346691909328860807255),(842,6973445772295922696209),(844,157236001693722),(846,4612208486566060326968),(847,1121528813870096557),(848,343045836447692430560644862160550777856059),(849,3547457),(850,3187043),(851,3099395317538511470598),(852,3187015),(853,218258695880776),(854,3285329),(855,222656742391880),(856,224306009833544),(857,3318099),(863,3318109),(864,3187027),(865,414381198463688726),(867,3383639),(869,2596433184796368979650289248952342),(870,2941271),(871,3514711),(873,86441406214258966426402826),(874,135255031472278),(876,3514715),(878,37480131907821365445066780),(879,68725987041368),(880,576509136654090295),(882,67707889381467288272355416),(883,4243161012903637884942),(884,316946806048821131826755403793),(885,2332704912893443004169322554957849),(887,68725987041360),(888,222109000056931),(890,2941243),(891,3449191),(892,3481959),(895,1625868191467806792),(897,3416427),(898,3481963),(901,33853944816845430664527933),(903,74962293218733705947119784),(905,5050929123097377566679299564994608),(906,309521583996834513706558095408),(907,1135030266030686301),(908,11585118278274758623261),(911,38689205319407381858934810),(912,35063091961341453757923366),(913,3449203),(914,337597164637875319302208465541172900323383),(915,1526532447028414373518732992664796015960924283195466899521),(919,309521584107542002496432750657),(921,316949224343182218854402818104),(922,63145794036037720617211347521329856569),(924,36573880323514957748928556),(925,9224353924940186402972),(927,5050872151257025565752878634115132),(928,21542994014),(931,576512433712496688),(932,1139516820946329760),(933,4722929496601989464156),(934,28186771550),(935,1121520015226929305),(936,623980117333645621125818089628),(937,316949224343168704206558650393),(942,38690090763108074094125078),(969,8634080632579617603756),(989,135797337145398),(1011,5132063715387909427436043535450266),(1058,1008885488952279089),(1059,186346393814499681735223906121525880934510074089857053),(1060,166029477363729),(1061,3383583),(1062,2629919),(1063,1121520015226888345),(1064,2941231),(1065,9150621011627119288416),(1066,9150621011629736509529),(1067,8486340029205837258813),(1068,9150666047626010296409),(1069,157236270161942),(1070,86447346669393527331102742),(1071,5030577367088794986936141630332950),(1072,3449209),(1073,4464621029226359300152),(1074,1008908577555570715),(1075,3088671),(1076,1585337444088873040),(1077,13872496542763753201752),(1078,1035947773545725979),(1079,2892063),(1080,27717009502),(1081,38690090808156164995727385),(1082,75264709168105197135134887),(1083,4722911482202540408888),(1084,2821365531224541131859917317943526959668920334),(1085,23690477662),(1086,576514084926324816),(1087,2892091),(1088,8855473062466563088465),(1089,38689869460746878073749542),(1090,4722911482203211546680),(1091,1117027963626176743),(1092,3023135),(1093,24764219486),(1094,38689205319406831901319190),(1095,3547423),(1096,1360143716006101034),(1097,1126003273485344795),(1098,37783101309046964621803534),(1099,1441222257086570552),(1100,8855419025868775497821),(1101,28723642462),(1102,423361457267326990),(1103,8855139778499468304443),(1104,1107986675685277719),(1105,12987016787982040104977),(1106,157236270161934),(1107,8855198355534348337206),(1108,1360145915297792014),(1109,1020099166546597750554042572848),(1110,34456378341592113233592338),(1111,11437526296992653131814),(1112,623997346814250652544062136503),(1113,14020088512500382261301),(1114,1657391190910009385),(1115,166582320054286),(1116,102266998014131),(1117,1139548161054187691),(1118,725165861937872960),(1119,1139543212648366288),(1120,9335178538109584171186),(1121,1139548160853393643),(1123,106115288629401),(1124,132506252411040),(1125,3514721),(1126,131951059927055),(1127,1085473625417785504),(1128,10589007612394208985168),(1129,1826902),(1130,86322065391674),(1131,3416379),(1132,2580767),(1133,74355727132347926221029390),(1134,5132066189756756797060181438218298),(1135,460560847443929816516941791287),(1136,869298093786661009),(1137,36574286156395327020269648),(1138,3099395317540793450536),(1139,9335178522163108225184),(1140,133605562712279),(1141,3481903),(1142,391843407372566542),(1143,37480131907820815689252892),(1144,968375087236792470),(1145,1414228693312036890),(1146,1292563883072208918),(1147,3449175),(1148,10588949062300115591190),(1149,396364600662237198),(1150,3088727),(1151,2547999),(1152,4722803383716654014493),(1153,9150593984536427307062),(1154,3416445),(1155,3514655),(1156,9187586568370538348697),(1157,4722884450159415746589),(1158,9150593972441799458873),(1159,213310893555784),(1160,1139547611231617208),(1161,9224241334399545000109),(1162,9187573042176412975271),(1163,9335178507319298637978),(1164,194067023872014),(1165,194067023839246),(1166,18136064257745605194104854),(1167,1139545961628680411),(1168,137455464145121),(1169,9187564047073396924585),(1170,3416411),(1171,2842967),(1172,2810217881051074586471355560354883032390025303),(1173,1139547611231748312),(1174,9187528005075795230806),(1175,138555109933185),(1176,136355549806721),(1177,67404403669563808466468878),(1178,1117015865105063990),(1179,1085473625686253728),(1180,1139543209829310624),(1181,9187586561774139924664),(1182,1117019163639873575),(1183,1753183),(1184,188591534372200410626895347302241276373309615944245307),(1185,122058072834134),(1186,8634085096041432768608),(1187,1008926173768187931),(1188,1117019166458519654),(1189,423364755802210318),(1190,74962293218737005958398120),(1191,1035930179346415643),(1192,70375052591118),(1193,9224425985283003441333),(1194,1414189110893436954),(1195,11585118287070851473434),(1196,1116994424628682904),(1197,1441222253865271313),(1198,135804183306390),(1199,3039547),(1200,9224425982534224330924),(1201,76171219038350535755694252),(1202,1035947773277192231),(1203,1835103),(1204,1126033513680527582),(1205,1670866251771428886),(1206,1126003273486385203),(1207,1126003273485410347),(1208,9298010295746184970396),(1209,15200693644016407478328),(1210,130856783036497),(1211,76171440412790219152425132),(1212,1126002723596443802),(1213,213858971246598),(1214,170976877002766),(1215,869295895300432032),(1216,1918659564040838266886),(1217,3947837442596651810822),(1218,3416435),(1219,1360145915297710094),(1220,233649442471974),(1221,9335169529810549293227),(1222,3947873480190300733454),(1223,5111763965556690314089785361506460),(1224,76171218835662161023672476),(1225,1116994970223206443),(1226,16577683610),(1227,37783101309053561691414554),(1228,114852675792886373586575389),(1229,14020592919508079771708),(1230,1139533315969605789),(1231,13023977843318680387640),(1232,539798078894355354860043092026),(1233,136349106503695),(1234,1139543212648267957),(1235,136352327213111),(1236,123154966773775),(1237,9335178522162772746419),(1238,614091405253595979141926862939),(1239,5132001807805630330220587975901240),(1240,4722789871268236058679),(1241,12483125291),(1242,1085473625686335657),(1243,4722848419710847377458),(1244,1085498367650955373),(1245,37480832969660159670714408),(1246,132506252443864),(1247,130857387212905),(1248,9335178535359059861691),(1249,12706380462082140840050034533819779186009196671808367766282299),(1250,14020088508102268911676),(1251,1107986675685048371),(1252,133605562736794),(1253,13577366650333239574576),(1254,15503966350),(1255,15503966416),(1256,9150670558927857172688),(1257,2029367054480517152790),(1258,864793390217691179),(1259,76171514222288910711308504),(1260,113643749955257344492765209),(1261,8634112159971199967296),(1262,1121531561641844793),(1263,67708074011055757653164090),(1264,911162558709718156508953706535),(1265,38689795678261535391957006),(1266,132507124900062),(1267,16175079646),(1268,130857723322555),(1269,1108011964452716694),(1270,16040788183),(1271,106115020226720),(1272,869296994879168672),(1273,17833685210871661313736710),(1274,136355885326525),(1275,995415377369866427),(1276,74960522106096258303393944),(1277,9076834013346746745000),(1278,9224241334398806737050),(1279,8818412964777196601498),(1280,106115221528736),(1281,139104933011634),(1282,1292563883072307222),(1283,15772377296),(1284,1139544861244612796),(1285,2821381857965210675314253440440768042105315386),(1286,100065222246415),(1287,10589007612394208985176),(1288,38689205319406831901794326),(1289,157236001456153),(1290,1126035163081826487),(1291,16308986039),(1292,27506272503542194532073478),(1293,4612231017210527285304),(1294,576514084926357592),(1295,4722789871818260496410),(1296,563003285842837578),(1297,1292566082363932698),(1298,3210003717241516040217),(1299,9187586557925647900822),(1300,1085498363892015185),(1301,3468240117676453838862),(1302,130870942731615383274840103),(1303,13873054995715153789016),(1304,13873055053439984148568),(1305,1360145915297792017),(1306,13356005721448725102666),(1307,1974497),(1308,9187564043226112983216),(1309,869298094524833945),(1310,1121530463808970936),(1311,9298244511517399384272),(1312,1126034609567867050),(1313,67404514350028250723917841),(1314,1288081174434127894),(1315,1094505566234435767),(1316,12765709902292852490266),(1317,344406965185120310626987136792271860195393),(1318,4722803383716654284829),(1319,869295894494970001),(1320,15436488871),(1321,27918336094),(1322,4722929486155689426973),(1323,569508638730345775145205293104),(1324,869297544769020057),(1325,1139516820946133145),(1326,15200693646216236204092),(1327,75264709168105747360973009),(1328,21140340830),(1329,4722789853673566847002),(1330,12214525975),(1331,4722789852024635015190),(1332,38690090763120168722120729),(1333,4722875442960161013777),(1334,13872496542763753201720),(1335,135254830145625),(1336,194070110748686),(1337,5111786265102341345664596455121074),(1338,224855966539786),(1339,13208413754460270772294),(1340,8965986915168185295014),(1341,1126036812349235381),(1342,37783212016548400826384464),(1343,1414180314733232170),(1344,1558296054712582203),(1345,13873000952519625441368),(1346,1135044561695850739),(1347,8302039255196167012536),(1348,1396163716999209010),(1349,4722789854223926706202),(1350,1121528814205984976),(1351,1441214007528054809),(1352,1121530462130938039),(1353,133605361377434),(1354,15503909072),(1355,15503909014),(1356,1585320401054597185),(1357,16779018459),(1358,1288082825849298958),(1359,15973753040),(1360,1842129483595890698),(1361,1842040971433844776),(1362,869289846577012881),(1363,137455262818529),(1364,1126035163149393971),(1365,264944558653512676857186967592),(1366,1288079527045734425),(1367,1139540462862344379),(1368,38689205319406831834210330),(1369,38690238422652149052342320),(1370,9076626847213796335785),(1371,1126021967399051291),(1372,1085491220154384544),(1373,70375052623894),(1374,1950129011758170168),(1375,76473745663671872041484444),(1376,576512433712496696),(1377,940873120095320660024565923891),(1378,138554573152475),(1379,1107986675684237335),(1380,136902151184556),(1381,544983389170769934),(1382,1126032413497737399),(1383,130856783577103),(1384,15772401806),(1385,37783101318056363772248104),(1386,8855306451275012636816),(1387,106115221422141),(1388,1085473625619144864),(1389,8892380097153099825312),(1390,4612194984016132948048),(1391,137455464177886),(1392,137455464177889),(1393,3763460089243790032902),(1394,708130115438110274008339685390),(1395,1558314196654506013),(1396,623997044508873633816582217907),(1397,1126003273485410331),(1398,3039579),(1399,869298094457725081),(1400,114852675792886373922201692),(1401,1085473625686147217),(1402,9076798002144061350041),(1403,9335178536460114911413),(1404,14905514182850183069740),(1405,1630361895557636173),(1406,36271648864101102483046444),(1407,15503909046),(1408,69291080491829600932283033521557823548),(1409,9335178529859287007386),(1410,1139516821147566234),(1411,9224462010781151871130),(1412,38689205319407381120237590),(1413,1396214294534086678),(1414,1855553419583356976),(1415,563001634830377008),(1416,576512435188604942),(1417,15704924331),(1418,1135039063466533051),(1419,111225898334040836526579789),(1420,1108007568621101079),(1421,1085473625417711761),(1422,1121502422705299632),(1423,1139532766281162906),(1424,9076888081831243997334),(1425,343045836467987241931809563357713860902999),(1426,7707932217880748909695823960875068),(1427,1126035162545316062),(1428,1126036811812757726),(1429,1126035162948002014),(1430,1121502421899804825),(1431,9187586561773535764633),(1432,11806492736650255753272),(1433,1139547610493149365),(1434,1139547609687875765),(1435,75566792796825545340256426),(1436,1121529912375042229),(1437,9224214310602556022938),(1438,2213875028713770631182),(1439,9335178530961013186717),(1440,1121523315305275561),(1441,134706416238771),(1442,1108016365989249211),(1443,626472621507308656729961898138),(1444,9335178535360200933549),(1445,1288081174165667865),(1446,9187586568370605449369),(1447,14314966166514163875880),(1448,9335178535360469106861),(1449,869297544769175725),(1450,8966153550553824026792),(1451,316949223642192431604954488861),(1452,131957033582769),(1453,7140022271285145518107249622048785),(1454,15571149015),(1455,137454927306938),(1456,136905372803239),(1457,9335178535360066453677),(1458,15973728271),(1459,5132001807805630330220587975893048),(1460,623997043660323406425875701913),(1461,34156139337734042256015377),(1462,14020088512500852293692),(1463,1842034374364004401),(1464,869298094524833937),(1465,1121502422705299616),(1466,36272091640008665385730100),(1467,337597164637994177868655295770891179999319),(1468,1288079527045980215),(1469,103916332564659),(1470,130857655820397),(1471,14757656497436332810258),(1472,1121531563320656103),(1473,62476312257366017395436919340032163912),(1474,16712081639),(1475,129207314808974),(1476,157236270161937),(1477,1666466560019677234),(1478,1121523315305160857),(1479,12215263399),(1480,316949224232501754411876884536),(1481,12618090910408166268950),(1482,344406966260189540375153694916695183515704),(1483,1107986675685179443),(1484,207996898847108949220239237138),(1485,3468240117676453863438),(1486,4722789854223926640666),(1487,1950089428668301334),(1488,9187586561223779950761),(1489,9335178535356912246957),(1490,106115490054193),(1491,76171514222288910174060724),(1492,135256239595742),(1493,1126033513479200990),(1494,133606435250398),(1495,104575551798932480008347677),(1496,1121523865061097655),(1497,9298239996914467348573),(1498,114852675792881974466011165),(1499,37783396483989687744757812),(1500,34456378341592113233592347),(1501,224854087524358),(1502,1441220608355999797),(1503,213309618290737),(1504,222657211752454),(1505,222105711312945),(1506,123624471548330287567478843),(1507,9335178535359059763379),(1508,3911052058430999224326),(1509,1139544862318485724),(1510,1139546510109139101),(1511,1013431976714576017),(1512,869287647553724561),(1513,869298094323531929),(1514,106115020071065),(1515,869295895300276381),(1516,28723388481),(1517,11585118287072999202845),(1518,157236269916174),(1519,130856783577232),(1520,4989928379745846981458444209750030),(1521,1896072624640639014),(1522,15200693639618360901680),(1523,1108016365989249243),(1524,1126035163081818294),(1525,114852675792886373519163437),(1526,133605361377461),(1527,18438037404183536125165574),(1528,135255904018614),(1529,981899623772201009),(1530,1053965470590042155),(1531,1130526666469933099),(1532,1107986675684237351),(1533,1094495120404201654),(1534,1139544312361238743),(1535,1139545961830113502),(1536,3800263490556664102922),(1537,37783101309056310470483994),(1538,837748703111888945),(1539,111829918476942290041921591),(1540,135255702618299),(1541,3173218324833016274950),(1542,16510705883),(1543,1878064824006098994),(1544,235851351547921),(1545,139104731619550),(1546,11437499272096421175334),(1547,1085473625619234989),(1548,1072130429748271628603118452778),(1549,137455464227038),(1550,1035951071812124711),(1551,11585118260682304167978),(1552,13651113095329869389874),(1553,114852675792886373922201660),(1554,13651113095330943262770),(1555,1139548161390330099),(1556,16980582643),(1557,1540279456911474743),(1558,1080966175620202523),(1559,9335119977016817238189),(1560,3468379729814993911822),(1561,137455665578227),(1562,4612109392530448465962),(1563,1139516821147066461),(1564,986391134678106266),(1565,41210976752245486312890191810476564496),(1566,6936818044912748806298),(1567,76473782579687914410049716),(1568,9113556364152797864000),(1569,9113750021141704401069),(1570,1126002723596443818),(1571,9335169527061300076717),(1572,626473226671194738295756398762),(1573,1139544862184259755),(1574,599233706930532178888206565467),(1575,1135026963334570077),(1576,9150287705671201398812),(1577,9150566928848098377817),(1578,8264979100320718872634),(1579,1139543212648366256),(1580,4206317070397085155368),(1581,75566792796825545541599386),(1582,8929278042715825545322),(1583,9298248963432396005392),(1584,16846086294),(1585,76170628670473785845219484),(1586,1139547611231781052),(1587,8486321992267675230262),(1588,1121502421899878560),(1589,76473782561672416254722220),(1590,1013431972687224921),(1591,9076798002144061341848),(1592,5111783788617652277633343510970535),(1593,111225898316026438285582384),(1594,13577348635934797389889),(1595,1139516821147680944),(1596,9150670557826466054312),(1597,9335169524304802873450),(1598,9298140877039728304144),(1599,9335174003719671251113),(1600,1121523865061089449),(1601,9335178535360469491900),(1602,999920078253678749),(1603,1630362445917470779),(1604,6604510890821396422682),(1605,137455464145118),(1606,9187347846252058771629),(1607,16040927400),(1608,9150422813659485626426),(1609,1112472676616028184),(1610,9150404799260976144438),(1611,136349643120727),(1612,1121523865061171383),(1613,1008923974476701785),(1614,1117015867252736089),(1615,133605361377458),(1616,869295345208991904),(1617,74357866968202067710476454),(1618,1013431976714764369),(1619,75869024256231153060970662),(1620,76171514199768713148104873),(1621,1121502422637977753),(1622,76171551016686865574215773),(1623,1139545961628680379),(1624,4464634545523806421080),(1625,1067475719784079514),(1626,15503909006),(1627,106115288473654),(1628,106114214731921),(1629,15503917271),(1630,136905506644149),(1631,15503909030),(1632,16510673078),(1633,136905171468519),(1634,436900847076180033),(1635,131957302050987),(1636,74960522101592658407694488),(1637,1126021967331410013),(1638,32946327979816186408239144),(1639,13208386729564038815782),(1640,869298094457921712),(1641,133053592060083),(1642,74962477695186041887326374),(1643,9298276032309361516649),(1644,1094505566234697911),(1645,609139646203511338684223201449),(1646,255043154365291878823684554758),(1647,9187586561771723751605),(1648,9187523484988258820246),(1649,9076892560141902586022),(1650,76171551088753261006954666),(1651,9150675058121249792105),(1652,309519165923789314619617968145),(1653,846824135148410040490903928854),(1654,9298249001915302977622),(1655,1139545961963888818),(1656,8265136729060617158800),(1657,1085482419967197336),(1658,9187564022332975931565),(1659,9335137998014611202235),(1660,968375087236792473),(1661,1094477526137757862),(1662,1094478076094857386),(1663,1139516821147631786),(1664,76171551124784803315351730),(1665,8781708645409131815095),(1666,626473226892803397595906343085),(1667,9298239962829606625341),(1668,1013416031648415889),(1669,137454793089194),(1670,8966153550553824026801),(1671,138555110080629),(1672,842273747646120104),(1673,9298249016208954138736),(1674,113643749955257346237980728),(1675,16779010202),(1676,137455330025687),(1677,75564763632450092364177562),(1678,7121285486199533084817),(1679,1094478076094898346),(1680,132506721984657),(1681,1139544861982556347),(1682,76473708765686720051503284),(1683,76473561182725831608721580),(1684,5132063721132225743661129644015788),(1685,42041866010943438212262158025358778540),(1686,1121520016837755031),(1687,136904298930327),(1688,1135041808822624435),(1689,1878064824006230066),(1690,5132063721132225743661129644015793),(1691,8523238036351483216022),(1692,4612231017210527318076),(1693,5071211540861057172090504243544124),(1694,623997044508990757093707776169),(1695,76171514204268461733347497),(1696,1013416030842986649),(1697,616567288136508743590943850657),(1698,119857236893723),(1699,138005421367527),(1700,11437499272096421175318),(1701,1139513522210095258),(1702,1139514072368562346),(1703,3357600183981508354054),(1704,1139516821281865896),(1705,139101174472872),(1706,123159933321309),(1707,15385638485552504725554),(1708,579421830598534488294473220110),(1709,1139547611231748280),(1710,1139544861982597307),(1711,837755298705260571),(1712,963872585039691799),(1713,117659959230487),(1714,1053944579600334891),(1715,576512435457318929),(1716,1396163716999208998),(1717,869296445190406312),(1718,481935191867523089),(1719,747734221765796387574675292166),(1720,74958714018891022446583856),(1721,10551960980966120595481),(1722,1441222257086570556),(1723,135254830145559),(1724,11437247068317056942099),(1725,9187586540330844307622),(1726,123160268374102),(1727,123160268374106),(1728,27179237391),(1729,1062225701984066208323351543830),(1730,4722789856972504219665),(1731,47691105220952039038271002855862927420),(1732,1080983767806246939),(1733,91282533493058972573630478),(1734,13356005721448725102651),(1735,74962477695186041887326247),(1736,157236471218193),(1737,1288081176581857297),(1738,1824026575072108616),(1739,41875103818794428408437623486516248641),(1740,1837537373954220104),(1741,1094475326778867880),(1742,91284746525816695933976616),(1743,747746613329252432615513079848),(1744,74355837817346209910948006),(1745,1914089222441812010),(1746,106390084321065885277839377),(1747,309521583996843517607345029160),(1748,9187586568371209437337),(1749,83021718601742),(1750,963856087936098331),(1751,4612194984015730294826),(1752,576514082979938360),(1753,869298644012302493),(1754,9298262498974652268700),(1755,106115557032093),(1756,28411970635968100255842318),(1757,67707741667894863071518737),(1758,213858702778378),(1759,93702893101279751723859995),(1760,111225898334040836727963696),(1761,2176950012070290743302),(1762,38690238337057365235744810),(1763,1121502422705283232),(1764,9187347846801076322464),(1765,1360119526280503334),(1766,1139543212648169648),(1767,5050872151257025565752878634115101),(1768,579420620639697219831281967154),(1769,75264672189038760520261792),(1770,139103120883931),(1771,37782510950181813489139761),(1772,567643165294171455864132803780246422126651),(1773,1414189110893436978),(1774,117657408552975),(1775,5111783788617652277633343510962343),(1777,4722848419710780194842),(1778,1139548160517415093),(1779,1000352270531067886614643867692),(1780,13651108587333000773682),(1781,74355727132347926221053978),(1782,20605488386034727095312216881514373168),(1783,995365892903387224),(1784,139104529866933),(1785,21270163250964850225418306785584308272),(1786,13429788193594314154028),(1787,38689869460746878073782314),(1788,1107989424464371878),(1789,563012082137047099),(1790,292762566369886223),(1791,747790139455502033965292011534),(1792,747802231001098979233220608014),(1793,37782510954695860020535313),(1794,7140022266147210784745075629572183),(1795,8782600308512395163804739605504014),(1796,3099395317539249807366),(1797,576512433309589526),(1798,122607761047606),(1799,599235522606783978857153962078),(1800,5800994478028062590542131119882246),(1801,166037463318542),(1802,38689205319406831834456093),(1803,119855156830301),(1804,136345952133207),(1805,23021427534301385192606914822720922370141961551959),(1806,552177781592572662242721120270),(1807,38689205319407381858934813),(1808,576512435457318934),(1809,76473782525634822068994204),(1810,38689205319407381858934843),(1811,139104933011679),(1812,76171514222286703902457958),(1813,1703951),(1814,4722789856972437069838),(1815,460568706052192733553731756047),(1816,15052980062244955627537),(1817,3772914462260673056907339124891706),(1818,1010265462251925877840748937233),(1819,137455463710834),(1820,8681188259283144907189025312538638),(1821,85220741857302),(1822,391843957598208026),(1823,8228117154419229171866),(1824,10552240250874678140983),(1825,2765597333844362201865158963638320709845614646),(1826,5111707005503401682144930017271824),(1827,8227896445595854520342),(1828,75264524651099022729601203),(1829,977351494393905244),(1830,343045836467987231051329612873461612134487),(1831,869298644482097320),(1832,41875205384351847499709772858560831503),(1833,5050872178460365669648960066953369),(1834,12765709912188457246749),(1835,576512435457073166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577346,get4 s2577346 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577346 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x313c7128d97102d 0x12fa462c6a1021a 0x328a6cbc5ef0bd2 0xd7c54c4de1827e) (w 0x21dc12d89329cb3 0x287420185db0a7e 0x205c1e185e90586 0x13272dc0d70e8e)) (q (w 0x1dbc01f8d9306da 0xd9c13788e49cbb 0x39741e180fd10ee 0xb1416385db0a7e) (w 0x101c20185e90586 0x31ea72ece25080a 0x35ba63dc76f1ada 0x2343358257025e))) (q (q (w 0x96c137807f0126 0xf0c43b8abb0caa 0x176c2ee853f18f6 0x1d1c16182c51cba) (w 0x396c0688e250806 0x2f0a63dc5ed0bd2 0x69c6c08b9d058a 0x226c0468907153a)) (q (w 0x7043b180d11576 0xcac1c64c7b98f6 0x1e641648746871b 0x2be66c08af89cb7) (w 0xb141638a9d061e 0x1d1c04689070d46 0x397655d889b0caa 0x344712840b0f4a)))) (q (q (q (w 0x5b45ce4e5b9cb6 0x146c26e88111cbf 0x2fcc40982c90186 0x6dc22085ef0f32) (w 0xc1c5ce4bf38386 0x1cc40b6858b1cc3 0x544438879f0916 0x1e841e183751b9a)) (q (w 0x344712840b0f4a 0x396c0db81c317e6 0x277c4628c7b021a 0x110401a80fb0fd6) (w 0x241c0d388a4806b 0xb2c44d8b0f173a 0x32240ca48c581a2 0x1d94086879b0592))) (q (q (w 0x34444d89071b26 0x110401a87c9101a 0xd607d80b50fd6 0x21c4499869b0c65) (w 0xd430287ee816b 0x1d7a01ac4430fae 0x2543f540fb807e 0x17b42f48a14821b)) (q (w 0x1ff404a87b0832b 0xe1453281088c67 0x1d9a4efc7eb007e 0x91409781390912) (w 0x2f433f82bd03d2 0x17b42f48abb0caa 0x1d6404a86050bde 0x1cfa6e6c9df0ec2))))) (q (q (q (q (w 0xb0c178877118fa 0x277e4ef8dcd0c0a 0x70430285ed17c1 0x18145214be1807e) (w 0xef406586a69487 0x288438f83330682 0x176c0f48b8a9443 0x1c7c03f840304aa)) (q (w 0xe042f685e9020a 0x1954447874d0e46 0x277c521875e9717 0x18cc42f49df8882) (w 0x240a42fc6050f62 0x181436f86550476 0x18147164a43807e 0x381c32a4dcd807e))) (q (q (w 0xa743028dcd0f7a 0x290e521803f01c2 0x1b7c3b882f1135d 0x1d643b783c304ca) (w 0x181442f8a430ec2 0x2d630280b49487 0x1d7c01f81c11486 0x2f724efc44113be)) (q (w 0x25434d878f1096 0xfc3028d8512b6 0x1abc1de844a92b7 0x4941b18369082a) (w 0xb5c130804d0c2a 0x194c6c286ed05a6 0x1ec431984950476 0xfc0e086050f32)))) (q (q (q (w 0x6c40b182ec8477 0x17a424a864711d6 0x2f72169c03f0382 0x1e3c20ace39120e) (w 0x1a541694a438c0a 0xfc11d8a43012a 0x277c30280a30382 0x1d5a11dc4410af2)) (q (w 0xb4e3b187591202 0x11044ef86050476 0x102c721423b91a6 0x185471846958f1e) (w 0x1e9416b804d0cbe 0x994130825d0ca6 0x18144ad80951c82 0x6b2026c03f0382))) (q (q (w 0x13440487970816 0x2d5c3ab404d8c0a 0x1a5402687610ede 0x1814220823b10be) (w 0x70405a404d93be 0x31455840b5807e 0x2d43b087630eae 0x277c02686050882)) (q (w 0x170c1a4870a809b 0x30bc09641ad8b7e 0x17bc2f68e288477 0xd3c161889285af) (w 0x18142f487471576 0x19fc1838d688b7f 0x181432a873f0b7e 0x1be0378c2a8ca7)))))) (q (q (q (q (q (w 0x111c2d0848b0a11 0x1ba32fc5ed0776 0x1be3a68abb11ee 0x21f2385c6050e3d) (w 0x101435883c106ce 0x3fc309870b080e 0x24c04686050082 0xaf4174812c8e17)) (q (w 0xce0ea803290bf 0x353a0eac4dd13d1 0x19fc1228d690426 0x181432a8abb0b7e) (w 0x1eb402181391127 0x234e532860512a2 0x97437d849d1c21 0x32c51681310c0e))) (q (q (w 0x16fc3a3888f0c36 0x181432a85e31576 0x15e40e180410086 0x52413b449d91a6) (w 0x2f0444b86850436 0x2aec2df87470d46 0x16fe0e186050caa 0x10c2bc80a3093a)) (q (w 0x194c7088a2c893b 0x102439f82d505b2 0x194e3028655111e 0x28741dd82910419) (w 0x100c59a820c8523 0xaf416b8e270522 0x224c0d487470586 0x17a455d80bd0ca6)))) (q (q (q (w 0xa4602188d30c0a 0xa443dc8b810f69 0x234c2f785ed093a 0xa46302895103be) (w 0x17b43858b810f71 0x234c04a87b50bde 0x5240c1868085af 0xc3c0d981b10436)) (q (w 0x19543a386a30cd6 0x1ee41ba8a38893b 0xb5c24e81b70386 0x234c14880950f6a) (w 0x77c2bc86050146 0x1ba148c04d0fd6 0xa7430288170786 0x1be04a80e10882))) (q (q (w 0x2aec50e88f7031d 0x1bc70c80950e9a 0x254430280430082 0xe9a037c605012a) (w 0x1ac450c8613011a 0x176c29f8585066a 0x23dc2018407080a 0x1d3450e887d10c2)) (q (w 0x41c067818f8bd2 0x19544a8888f0126 0xa4403787ac85af 0x19543ae8b9e80df) (w 0xd041f8449d8c0a 0x101c529861d124a 0x1be03787ea87e3 0x18142208a4b16ed))))) (q (q (q (q (w 0x140448087a48ca7 0x11045bb85ef0ca6 0x282c28046538c0a 0x17bc5bb86530f7a) (w 0x1406220829d0c0a 0x1ff43d789010f2d 0xa4403785010ca7 0x1be02686050882)) (q (w 0x287446a84090ff5 0x1fc12a8b690776 0xa2c14e86051576 0x1c7a148c0bd0bda) (w 0xb6432845018812 0x1a140828bc11032 0x95c13b807f0d06 0x58c1a7812f0292))) (q (q (w 0xb0c44b82bf0436 0x19543a386a3111e 0x8d430285ed0bd2 0xe0451042778386) (w 0x20e420486ef0dbe 0x181413b8813107a 0xcc688885e8d03 0xa44340837503b6)) (q (w 0x15e405185ef0bd2 0xec0ca80410086 0xa463f584410516 0xe1605e8385020d) (w 0xa468d81db0d01 0x95c09781b502c6 0x223c03f8093020e 0x17a432a89510cd6)))) (q (q (q (w 0x17b42bc86050bde 0x28c2208e1d040e 0xeec5b446818516 0x1ff41458e1d0dbe) (w 0xe14340880b0882 0x2e2c3fb42918522 0x2f4178829d11aa 0x1a0614587eb070b)) (q (w 0x1fd42df80ff1715 0x8d430287f70fda 0x16fe17884410086 0xdd40ed80330259) (w 0x15e401d85bf0bde 0xbc42f482bd0402 0x28c32a866b1bfe 0x17a415f81630c0a))) (q (q (w 0x1fac2f6828b05e2 0x18141488e270d02 0x9dc02189328067 0x1e8a13bc1c30c0a) (w 0x20f2148c8151c3e 0x24142f68d07164a 0x386a2dfc60514a6 0x128425389fb0e4e)) (q (w 0x9dc1dd85a10b7e 0x2cc0ca8291143a 0xa2c2bc86050146 0x1bc0198c4f0bda) (w 0x9de2208035009a 0x9dc3cb8dcf1015 0xcc2208605189e 0x9de01a804d00de))))))) (q (q (q (q (q (q (w 0x287455d807d1141 0x15a148c28b0bda 0x177454c835f0346 0x186c37182c30cbe) (w 0x17a42f188710e8e 0x100c0e184f50c0a 0xb0c03e82bc80af 0x18142f48747143a)) (q (w 0x15c65980388b7f 0x24cc161803b0bba 0x70c30285e90e8e 0xa2c0e185bf0806) (w 0x28e403e89fa8073 0x6dc50e837503b6 0x17b414885bf1b12 0xa2c22086050bde))) (q (q (w 0x110401a80391aaa 0xcc13b87eb0166 0xce037804d006a 0x2cea01ccd1113f5) (w 0x14043fd404d8bd2 0x1fac30280bd11aa 0x1d0444b4057853a 0x8ec6888d05172a)) (q (w 0x96c143827d1a4a 0xbc430285e9070a 0x15e0ca80570fd6 0x17b42f482070ac1) (w 0xf0c36f407d809a 0x1fe43fd87ed0167 0x2f0c6f3423b8882 0xf441e583490d5e)))) (q (q (q (w 0x1d2c35182d505b2 0x19542128a1d0c3a 0x20244058ced0812 0x181403e823b0ffa) (w 0x2e4a03ec0570882 0xf0c5c582d701fe 0x23dc3fc87ed0fee 0xa1c10387eb0e9a)) (q (w 0x1f417887e7057a 0x18142f48057009a 0x242c403404d8882 0x1fda02bc7fd0f2e) (w 0x6543ca87ed1216 0x1104026860500fb 0x3662019c06f0066 0x17a4460404d9546))) (q (q (w 0x89c096406f8bda 0x9de21483fe8477 0x1fb43e188c50ff5 0x3443d442878c0a) (w 0x1fb471287c28523 0xcc220828685e3 0xe1627185dc850f 0x17a41788b5f0806)) (q (w 0x26c43e142f18bde 0x1fac22087ad0fda 0x1682214c0330c0a 0x7046b64501894e) (w 0x1d7c3e187ed0fe6 0x16fe2f785e916be 0x244432fc1591945 0x16fa340c5ed1762))))) (q (q (q (q (w 0x3445c545bf8882 0x389c3fb87c30fda 0xbfe220828b05fe 0xbc43fa82c30ce9) (w 0x17bc220860503b6 0x1dc17e80f885e3 0x389420182f1025a 0xbfc06f87c30fda)) (q (w 0xa1c30284410b7e 0x10a401987eb006a 0x181471987c6850f 0x11043028941189e) (w 0xfc20a42f18516 0x1d6c3e387910382 0x2d43ab42fd8c0a 0x38543ab40b58592))) (q (q (w 0xbf405a8be10ec6 0x8d42bc86050146 0x387a05ac4410516 0x18143e3879118aa) (w 0x17b422080b51386 0xbc414586050bde 0xcc3f582870852 0xa1e1e18a1c816b)) (q (w 0x1f543e387d30812 0x23143d842f18c0a 0x210a17ec6050f7e 0x36fa17fcb0f02ba) (w 0x1040d481a713e6 0x2aec335867f0086 0x254302865512a2 0xbfc20ac1bd0372)))) (q (q (q (w 0x181422082f105fa 0x99424e42f18fd6 0xbf63d487d3012a 0x2aec0ae80d1102d) (w 0xbfe04a84150c0a 0xb0c3a381a71739 0x24c0838041031e 0x3445ec8abb120e)) (q (w 0xbfc48187bd0f62 0x1fac302844105fa 0xc1c4d742f185e2 0x2cc3e942fd8586) (w 0x3892059c7d50f8e 0xbfe40b88430812 0x2c3c40c80d11cb9 0xe346ca44158c0a))) (q (q (w 0x183c09285410d82 0x9ac36787310b0a 0x21c443e848b081e 0x5442bf8db117b2) (w 0x181440c88130596 0x69c73044298786 0x1cc42458a9d0b16 0x2f644388151120e)) (q (w 0x10a436f80d1107a 0x6dc0e181b9037a 0x1a8417f83c3082a 0x105622086050166) (w 0xfa630283e917b1 0x3a214c9931069 0x2f1436e86b70722 0xd1c36786a306ce)))))) (q (q (q (q (q (w 0x2f6432a887d1bda 0x19641e18605143a 0x12da24ec5b9046a 0x10435c816d067a) (w 0x1374499864f1022 0x37cc2ee825b04de 0xb0c16382c5061e 0x100c3518705068e)) (q (w 0x19542f1887d0e8e 0x16e430285e9143a 0x396c070849d1026 0x127622083c30c0a) (w 0xe645e186bf0831 0xd1c2c2858b043a 0x2874438887d0e62 0x204c07081510916))) (q (q (w 0x12740db81c317e6 0x18142208c7b0b72 0x55402d44198786 0x68c113812d0032) (w 0x176c2ee825504ae 0x1d1c18782c304b6 0x17a432a86a30bda 0x69c17e8b9c8033)) (q (w 0xd7c54e803b0032 0x21f4201807f120e 0x34471283e917b2 0x31ec3fc83c30832) (w 0xd422084150f86 0x2d417887eb0c0a 0x2dd200cc4430066 0x70c0ae4033866a)))) (q (q (q (w 0x23455d40358bfe 0x16e0218d811782 0x91205acbb70a11 0x17e446241a392fa) (w 0xbf6301867485e3 0x17b45458ac70215 0x6d2085c89b120e 0xfa62f682a917f2)) (q (w 0x1fba20ac1f51515 0x17a459b40198032 0x17b42f485328833 0x17b414c8500893b) (w 0x140620f85dc8533 0x16fe41b84091021 0x34e06980d50c21 0x38aa06aca4905bd))) (q (q (w 0x7a4122464f86be 0x10242a746598576 0xca4195832f0892 0x3604305872b0d6a) (w 0xe0c1bd80430082 0x1b3c4658731074e 0x25444d88710dc2 0x643eb437b8786)) (q (w 0xe9c66e83a88033 0x1ac4249854e8707 0x16c30984050e56 0xe0c04686df143a) (w 0x1cc41e180430082 0x16e3a688f710e2 0xf0c02d84071439 0x14b44af82ae80b7))))) (q (q (q (q (w 0x153e0b68a7e8707 0x1462309c4c914f9 0xcec1f946758342 0x64409640cf819e) (w 0x1ade09c8cce8d43 0x4b220cc1910831 0xb9c69486bf83b2 0x1b7617c8d048d83)) (q (w 0x41a370c2e30259 0x3cc41a46fb8186 0x21da385c8371062 0x364c3b447278786) (w 0x345441a473f8f9a 0x1f4a3a0c8271062 0x1d763e587cf1a2a 0x2f7242fc53f0e4d))) (q (q (w 0x1fe2449c40b11a2 0x74c09648a181e6 0x349a462c1d91183 0x154c6328abf039e) (w 0x88c1188534839f 0x205a468c5ed0bd2 0x20d442187a517b6 0x30c4ab48d38fa6)) (q (w 0x1f4c42187a51283 0x2346468830092b7 0x257e30085f71079 0x25f63e7816d1061) (w 0x2f4a4c9c8a50fa9 0x231c52c49b185c2 0x42446c82a89387 0x4a409581e293bf)))) (q (q (q (w 0x286608b8b1a9417 0x190c46b816d07d1 0x2cf21f4c64711d6 0x30143e74a2182da) (w 0xb0c5d288a8945b 0x28e632383e911d6 0x17a420a8d3b1041 0x187c6ec4a438bda)) (q (w 0x17b42f4865514a6 0x100c34488989493 0x212c30d86e3089a 0x4b2344c5e90c8e) (w 0x2f44525c9b115b2 0x43c18e4a65822e 0xf743f54a7f85ca 0x131c4f142998532))) (q (q (w 0x3624582887902c6 0x1a263448107017a 0x7143ad80c30ead 0x8ec2ec4879985a) (w 0x1f124f1c5e909ba 0x30c5ce4a999b5a 0x5b43ca85fd153b 0x1fbc3e187f30ff2)) (q (w 0x2ac616182fb01e6 0x146c592c1a10259 0x17bc08b837513de 0xe0423483829677) (w 0x21040b680c303ea 0x20dc3d38819105e 0x28742fb87d50f7e 0x234451e859f0776)))))))) (q (q (q (q (q (q (q (w 0x393418082310bda 0x110c3f583010446 0x110400c810f0e2e 0x30c01f8db88707) (w 0x1e9c468c16d012a 0x1f543df88370ee2 0x1cfe39f8810967b 0xd7c59e85f70c39)) (q (w 0x1c5c1c181a10a36 0x642f7831f021e 0xb0c22084430fd6 0x36cc45c8e4c8707) (w 0x1fac1c18297051a 0x642218ab11676 0xfc0688db88707 0x1d94406809502da))) (q (q (w 0x2d5e40e87b30f92 0xb0c3f58b3b0706 0xe0e00c84430882 0x393259dcbd50259) (w 0x17dc118822303fe 0x2cec38b8b3d0602 0x2ac416187eb0bda 0x66418884430882)) (q (w 0x2d5c00c838303ba 0x1fac00c838303ba 0x7fe16184410886 0x30c3fa86011575) (w 0x1eb43e18795012a 0x36ca1c1c2fb0fde 0x24044094ab197aa 0x1d6a59ec7b90f42)))) (q (q (q (w 0x45c30e836d1c8a 0x187c14388d296af 0x2cf45ab8b2d0caa 0xe0c4af8ab10e2e) (w 0x1cf44e248d38fd6 0x389443888111032 0x2cec38b8b3d1342 0xb0c4af88d30332)) (q (w 0x110422187eb0706 0x3442fa8b9c91a7 0x207c406882502da 0xe0c469881d0f92) (w 0x1fac00c82c303fe 0x2d9a0ffc4410886 0xc6412d87f90bfa 0xdec40a48d381e6))) (q (q (w 0x7d409c88a9093a 0x299c1a7866b0a7e 0x2540b6865510ee 0x1fcc12d85fd0786) (w 0x296c3fc87ad0f86 0x321a24ec1b701e6 0xf0c3724b6988d2 0x1fac44d89070d22)) (q (w 0x205a5bac4410886 0x17f43e988351ae2 0x77424e8b7516ef 0x11043f588d3036e) (w 0x110c00c80f303fe 0x230418e449d8fde 0xbfa469cbd5021e 0x24bc0598a1d0786))))) (q (q (q (q (w 0x1fac2208319052e 0x18cc4a842ff8886 0x110c4d08e511c4a 0x35b43b849a18882) (w 0x17dc38587d51032 0x6dc0ee89a10bfa 0x234c38b84f505fe 0x1fbc22084430fd6)) (q (w 0x12760ff8019093a 0x17a4635885f0ff1 0x1f4c712881690bf 0x1764201853f0e4e) (w 0x24c442f819d11ce 0x296c18e825b052e 0x234e3f585e9021e 0x226c4838b670d21))) (q (q (w 0x2d9e18c825b052e 0xb4e30e836d05a5 0x6742ee8b758806 0x17a418d811703c6) (w 0x645b38441167a 0x7445ba88e69703 0x96c14b831710be 0x17a459e8b671702)) (q (w 0x1daa42fc0190882 0xc6408b81b70b02 0x25f440982970636 0x217c30089310f9e) (w 0x110c3f5801911a6 0x1fbc24e81ff0882 0x22a4639837a8b03 0x1d8c3b784c90866)))) (q (q (q (w 0x31f43b4875b0eb2 0x195433587710ed6 0x21c439e85e30c36 0x22a42df437b92be) (w 0xdec5ad803f0166 0x232c335812d03a2 0xa5c0db889b0caa 0x2f540878a3b063a)) (q (w 0x744096437b92be 0xc6c4d0828d11a7 0x1c5c59e8b5705fe 0x110c3f5895f06f6) (w 0x17d455d437b8882 0x2034412809501a2 0xdec3d987c9103e 0x11040ff849d0b02))) (q (q (w 0x7fe22187eb0032 0x290a1bdc5e90c4d 0xdec0ff449d9912 0x1fac1c180188b03) (w 0x20a21c1c5810886 0x14fc66a853b19ce 0x7a409781390b16 0x35a41e187271a92)) (q (w 0x1f0c3fc809514ce 0x17bc2f685e90f5a 0x21c439886550cfe 0x110439287b09487) (w 0x1fac52187ee8e4b 0x96c14b89310886 0x45c26081e29487 0x17bc2f4831b0632)))))) (q (q (q (q (q (w 0x16041c18a4316eb 0x4b21c1c01903fe 0x290e2f785e90982 0x2f540878db3063a) (w 0x1ea25c0c1ff0032 0x291246fce2511be 0x2e2e3e387990c66 0x257c44d890711be)) (q (w 0x1c5c2c084430fd6 0x237e22083831702 0x20944a385f50939 0x237c3d987c9103e) (w 0xe0c5c087170b02 0x290a46fc2c30882 0x2cf45ab831b051a 0x110c3f5895f05fe))) (q (q (w 0x1272146c4410e2e 0x251c3cd85f505a2 0x1ecc3e4881f104a 0x237c2208717051a) (w 0x7fc2c083831702 0x2b6446341ff8032 0x37ba146c10f14b2 0x89c34885db0786)) (q (w 0x241c0e988c50f26 0xb9c2f4889b16ce 0x1c7a17fc28d01e6 0x100c15e8725017a) (w 0x299467b814513c6 0x3cc17385e905fe 0x228217fc01903fe 0xbfe00c82ff0bfa)))) (q (q (q (w 0x1ff440485fd1201 0x110417f87970f5e 0x7fc146844301e6 0x1c9217fc7ef0032) (w 0x29ac3b043838e3e 0x2f42218383100a 0x7444738b050806 0x29fc49888c70322)) (q (w 0x17a40878cab14b2 0x78c50584188707 0x73c18d8319022e 0x1ff20e7c2e7052e) (w 0x217c32944199202 0x24c422182e70882 0x640ff8383039e 0x231c5ba41cf85fe))) (q (q (w 0x1fba0a2c2e7028a 0x6417f8145039e 0xb84370414583fe 0x7fc1468018839f) (w 0x1ff42fb8900851b 0x1b43cb880b0f5e 0x17bc14b831b05ff 0x11040ff8145039e)) (q (w 0xe0e14680190886 0x96c24ec0951615 0x2b6418d87ad0f26 0x5140e785ef1252) (w 0x1864329801903fe 0x110c14684410e9a 0xa360a28383125e 0x1efc48186df0f61))))) (q (q (q (q (w 0x36943b043839512 0xe0c40587fd100a 0x6440e882bb03d2 0x226c4e186191196) (w 0x296453f825b0e9a 0x7fc0e785e91956 0x257c00c84430882 0x194a1c1c28d028a)) (q (w 0x257c2f7831b00da 0x1e4c24e8cb68b03 0x744169449d84b6 0x24a459e831d093a) (w 0x1d3430c87170bde 0x7fc0e783830b02 0x514220895f0886 0xe0c329828d0032))) (q (q (w 0x1104221828d12be 0x2aa4687428d828a 0x17a43938a670a7e 0x2c8a169c7f90bda) (w 0x1e5a1c1c1450882 0x240c1c184198832 0x11040a28717143a 0x1b43f543838886)) (q (w 0x110c0a285ef1496 0xb4a24ec01903fe 0x290c14642d3812a 0x640ff8a7f17aa) (w 0x16060cc812c851b 0xa5c4d88b2d0636 0xdb401f88928e3f 0x1e5c3fe88050e4b)))) (q (q (q (w 0x17bc08b806d0ec2 0x96c169479392be 0xe0c469831f0f5a 0x1e4c38f89b112be) (w 0x7fc1468145093a 0x194c22180190882 0x257c2208443051a 0x5163f78145093a)) (q (w 0x241c5c58e2f1149 0x110422188dd1136 0x7fe65c829314b6 0x2afc03782c311e5) (w 0x249405b83811072 0x1e845bc864311ae 0x1f3c3dc88131b12 0x110407981ff0c02))) (q (q (w 0x640a2829314b6 0x1a52037c4430fd6 0x226c4838b8b1c82 0x2de22187eb0882) (w 0x1e9441a88d10edd 0x2dc2fe89350fa6 0x76418c82c306f6 0x5141498a5b1972)) (q (w 0x1bc22187eb0032 0x7fc49880b683ff 0x32e41498a5b00de 0x1d8a037c019028a) (w 0xdb448387591c82 0x2de220887d1136 0x1d8c06b836d0d11 0x110405b8e0e83ff))))))) (q (q (q (q (q (q (w 0x25447c8e40851b 0x18043dc88131072 0x242a146c441051a 0x1ff440288070c02) (w 0x2cbc1dd828d0f2e 0x110422185ed157e 0x1a42146c2e714b6 0x226c05b89070786)) (q (w 0x24c405bc441167a 0xb9c0ff881285a7 0x2014392876083ff 0x24c40ff82d30f2e) (w 0x6dc0ec815f051a 0x1104221806f18ee 0x51465c829314b6 0x31dc1bd406f8032))) (q (q (w 0x31da0ffc29303b2 0xb0c4aa428d83b2 0x31dc18c881d0f92 0x190c46b81d903fe) (w 0x1ecc22089470d32 0x110c3ff829314b6 0xeec7138cea83ff 0xb4e2208443171a)) (q (w 0x206c16989311575 0x23dc04a894b0272 0x110c3ff86990c8a 0xfc0ff881f108a) (w 0x1bc3d98765128e 0x32e4149844114b6 0xc02037c019028a 0xc7c18c810f05fe)))) (q (q (q (w 0x49c09485ef03b2 0x109440941ff8526 0x1dc2169c95f107a 0xdb443e42ff884a) (w 0xe0c17f87628707 0x2cbc29f83bb05a6 0x31a4161815f0b3a 0x11042f6810f1476)) (q (w 0xb4e4af8cb90526 0x31a40af8e4b165d 0x17bc2f689a100da 0x7fc169871712be) (w 0x127665c84430882 0x202c4028dbb0ec1 0xb4c24e86538f2e 0x110c22081ff1972))) (q (q (w 0x1ee45bc881285a7 0xbfc5248c5e893b 0xbfe6c987710ede 0x205c3b183c30705) (w 0x241c059849d05fe 0x28ec3f582c31136 0x2da059c95f14b2 0x1c5c721841912be)) (q (w 0x7fc4af82d30166 0x32e414984410886 0x2ce0378019028a 0xc64087806d0601) (w 0x254205bc5ef063e 0x2dc0ec881f0bea 0x20943b28095007e 0x1bc05987b30ffe))))) (q (q (q (q (w 0x4a409382931972 0x1be2218019028a 0x1d6a059c2f50259 0x35c01f87571c2a) (w 0xc6450c81b71266 0x1bc1418a5b1aa6 0x110452d807d0032 0x51600c806f0506)) (q (w 0xe040978ce3107d 0x249447583ef0366 0xfc08386430c8e 0x205c3b780c50816) (w 0x17b40a285fd0f4a 0x4b450c80f3036e 0x296c6a9831903a6 0x1bc22080190506))) (q (q (w 0x17b42f48af6828b 0x20242fe805683ff 0x4b40ff80f3028a 0x296c6a9831903a6) (w 0x1bc00c82830882 0x389471941458886 0x17a46a98e2283ff 0x78c0ce828314b6)) (q (w 0xc6c08b81450632 0x1bc14184411aa6 0x180439241458032 0x1e5c3fe88050ec2) (w 0x102c6c987568527 0x226c0ff890718aa 0x35c061810a85a7 0x296c16987c70f32)))) (q (q (q (w 0xc641618c770882 0x5645cb42ff8506 0x20d446b8c570556 0xfc6c983e90c86) (w 0x205c3b787d3018a 0xfa62f685fd0f4a 0x1f1454c803f0215 0xb0c1f482ff0ec2)) (q (w 0x7640798c770632 0xa0c52d84410886 0x640a28cb900de 0xbfe437862a8217) (w 0x1d8c06b83e99146 0xeec16987c71026 0x95a20cc1290d02 0x57c0aa8c99015e))) (q (q (w 0x10641738c770636 0x32e41418a5b0bda 0x35c1e183e88833 0x1f1c40988170ec6) (w 0x106403e844105a6 0xa0c52d8cb90882 0x42c00c806f028a 0xe04713883880fb)) (q (w 0x2f74321892507de 0x1dac3d08d89007e 0x180449888991026 0x51465c844100fa) (w 0x64037828314b6 0x32e408582930216 0x296c2208443028a 0x1fbc00c806f0506)))))) (q (q (q (q (q (w 0x17bc0368a4a80fb 0x42e6d98a3a80db 0xa4e141814597aa 0x1f146c982d11b0d) (w 0x7fc3cb880b0ec2 0xfa61418a190886 0x35c1688d870c55 0xfa43e387991032)) (q (w 0xfa61418a190882 0x292c67a8d111ca5 0xfa6220829307d2 0x364c0f48b010c85) (w 0x1f1402b801f05a2 0x7fc3cb880b0ec2 0x18e220cc5ed0bd2 0xbfc702449d83d2))) (q (q (w 0x10643e387fd01ae 0x6560ca805685ff 0x28641f482ff00da 0x1bc14987170506) (w 0x110403e80190886 0x7c168884680db 0x1f1c3cc881907d3 0xfa43e244198bda)) (q (w 0x10640ff87971016 0xa4c38b82830bda 0x1f400c844300de 0x1e4c38f43e98882) (w 0x1bc03e829307d2 0x1b400c84430882 0x18e614981fe87d3 0xa1e31c8287102d)))) (q (q (q (w 0x1f1400f849d00ad 0x1c5c14387971016 0x64221806f0526 0xa1e1f4844100fa) (w 0xc7c4d888d315a9 0xa4c03682870f26 0x1bc14184410886 0x1d6a036c07d0032)) (q (w 0x391c31087711492 0x55412b8ca300fe 0x296451d831f0586 0x4a414185ed021e) (w 0x33ec3a842879972 0x167412b855f015e 0x17b40af81551932 0xa4e09381290506))) (q (q (w 0x2dc18082990f25 0xa0c1498b1d063e 0xbfa149c1270252 0x2dc0aa8253007a) (w 0x49c09482830bda 0x11041498cb90e2e 0x65417f403d8886 0xa1c38b8293007a)) (q (w 0x1104221806d1972 0x6603e801900de 0x1fea01ec1d30631 0x1f400c806d8bee) (w 0x18c1ca86728033 0x1c6457384b10b86 0x235c492890501ce 0xfc5ee86430c76))))) (q (q (q (q (w 0x643f7406385a2 0x1be2ac80f48033 0x1f63bf8e210eed 0x2de1e280871421) (w 0x204c084886f1145 0xf1405b80d70ec6 0xa1e3108760832b 0x6562218441032a)) (q (w 0x1d84149c03f1265 0x110c0ca80870533 0xa4c3aa4195836e 0xc6c0db8113032a) (w 0x641428053163a 0x35aa029c2fb088a 0xc7418d81d103ae 0xa4e05b87ec832b))) (q (q (w 0xc6c0db81130531 0x20244d7825b0632 0x6464e82fb0526 0x10c0c74299888a) (w 0x1dfc3c582d70082 0x14c64e82990efa 0x110c22084450032 0x1bc096405385f6)) (q (w 0xc6c08e81d703a2 0x22343d2406f963a 0x382c3e3418f902e 0x1f603e80b70f32) (w 0x1dcc3bf840b03fd 0x1ff214cc07d010e 0xa6416bc797149a 0x1cea17fc445193a)))) (q (q (q (w 0xc6418d811d1a3a 0x38ec3f343e98bd2 0x12c64d7878a893b 0x12c404389af1011) (w 0x96c13d8281093a 0x327417f82e707d2 0x6403e42ff888a 0x1dfa03ec441088a)) (q (w 0x358404387731c2a 0x1104222801900fa 0x1a041dd82d70886 0xa1417382f51aa6) (w 0x1104221805305fe 0xa1403784450032 0x110c00c85ed05fe 0x14e222844100a6))) (q (q (w 0x472037c2810259 0x1f618d831903ba 0x2382029c0530fad 0x3443e942d78226) (w 0xf543e942ff902e 0x223c31680a8893b 0x12c66c987608153 0x110c405462d8886)) (q (w 0x212c371844b0812 0x110c3e2462d8c5a 0xb5c316c62d0c73 0x284c3bd42d7825a) (w 0xfc3ad463b81a2 0x18ec3e146738212 0x111400c82d70c96 0x1e341ea884285af))))))))) (q (q (q (q (q (q (q (q (w 0x1a062218c9c8c77 0x9ec222801905ae 0x364c01042d7850a 0x18e43be880b0f2e) (w 0x111438b80190886 0x112c376888f07ce 0x1a261f384450e2e 0x1a0224ec49d0eed)) (q (w 0x1a22348c4450032 0x1c5c348868983fe 0xa1422283e705ae 0x105c3d242d783be) (w 0x364c50987548d23 0xfc084469581a2 0x1a546b086728e33 0x18b43258673873e))) (q (q (w 0x6434084450032 0x12c431c462d888a 0x223c22184b18ce6 0x1a0622280190dda) (w 0x32640e9823b0061 0xeec402823b9522 0x202c3b08e031b4a 0x29ec09646398c72)) (q (w 0x1b9c41e884103a6 0x31f43c6803f1146 0x1a561f3844b0812 0x1e1c3c68da50ea9) (w 0x1a541dd83c50476 0x18b434084430c72 0x18e622280190bd2 0x1dfc3fe80d71621)))) (q (q (q (w 0x18e422084430d03 0xc6c22280190226 0x1e8231cc2d70632 0x106234ac83d082e) (w 0x1541aa44198e2e 0x18e408e871f80a2 0x6416b831b0632 0x228c5d942d7888a)) (q (w 0x18e6225844118fa 0x95c392c443013d 0xb5c140831902aa 0xb5e22280190bda) (w 0x112c1dd823b1939 0xc6422287fb0812 0x1e341e2880a8477 0x81c2af8a908e77))) (q (q (w 0x18e448983bb193a 0x17a411d8a0b03c6 0x110422187ed0632 0x8ee222801905ae) (w 0x110411d811307d1 0xb5c22280190636 0xfa60ee87f48477 0x202a348c6911085)) (q (w 0x1fb4204878d016e 0x11042218c9d0896 0x111400c823b050a 0x1d4604f82548477) (w 0x1d523c9c0870e31 0x41c3d7ca13007e 0x211e6c887608fcf 0x21be05e885f8fce))))) (q (q (q (q (w 0x8ea449c2851161 0x21ec31c423b90f6 0x33ec5d38443193a 0x75c0ec815502be) (w 0x8ec09482810632 0xb5c22280190bda 0x9de06d82768477 0xb5e22084450831)) (q (w 0x642f682230ea1 0x1066221823b088a 0x2a6442d80a501cd 0x7fc3be87c50f2e) (w 0x1d1431f84450032 0x2a446c3853f0b86 0x6422583bb0e76 0x29611d82c3088a))) (q (q (w 0x1e5a073ccf30a35 0x1df440587c50042 0x294222801903fe 0xb5c18f811d008e) (w 0x4b417b81990e2e 0x110c11d84450032 0x1a22010c4190882 0x32743f68db70e2e)) (q (w 0x11042218021014b 0x73c11d84450032 0x110c05240218476 0x1b8422280190882) (w 0x8ec010827b050a 0x18e41af89228043 0xc7a052c5ef089e 0x10660eb82d78226)))) (q (q (q (w 0x29439d84091b0d 0x77c258884b0dc6 0x29622184450032 0x18b422280190d01) (w 0x10642208443014a 0xa0411d82c305ca 0x33ec5d340218042 0xa04094815502be)) (q (w 0x77e6ef8256814b 0x1dfc3fe83c51439 0x106622287170032 0x1cec548853f0849) (w 0x1c5c20c8a1d0776 0xb0c00c84410886 0x8ee11d84450042 0x10660ac809f04ad))) (q (q (w 0x2872212c2070ea1 0x11042218717193a 0x111400c80210476 0x8ee14088ce8043) (w 0x170a258cdf91945 0x18b6405880919da 0x8602980210fad 0x216a029c07b01ed)) (q (w 0xc8203dc409141e 0x336207bc11303a2 0x2adc55d463989e6 0x2542340c0870c7f) (w 0x44c58d4689959e 0x1d1627683528e77 0x1ce428b82cf1335 0x1a02467c5850916)))))) (q (q (q (q (q (w 0xd7c04386890bce 0x16bc1fb48d18806 0x2346468887c91bb 0x287246fc2850ff1) (w 0x13e42c248d191a2 0x13e63a688610e96 0x1a2643e835f0d11 0x23ce4098e250f9d)) (q (w 0x113c19a86ff0935 0x18d437185850026 0x424322884b10c2 0x234470b4013807e) (w 0x204c0e28ce88937 0x16e42048c7d0b7e 0x1bfe17d8b708b7f 0x195a47ccc8f1ab5))) (q (q (w 0x235c2a7490189e6 0x109614284249207 0x2dc50e849b1031 0xf14182802111a2) (w 0x287420186808937 0x234647783a68d03 0x472340c3c50d01 0xc640e8819d0a02)) (q (w 0xe645c148ef8636 0xd9c1a388611247 0x28743a6848d1962 0x19cc3b1492981fa) (w 0xec01f835b06ea 0x19ce376888f0212 0x1b72499c03f0dcd 0x13a446146dd8256)))) (q (q (q (w 0xc14010868092ab 0x169c4aa46818b52 0x26861af83529337 0x13b433989af889e) (w 0xf1405183050042 0x2342339c681010e 0x38447b834706ce 0x28743a6887d1026)) (q (w 0x1a0433980b70532 0xf14051849b0b72 0x16c45424299810e 0x15864a985608ce7) (w 0x4b406c827b00f9 0x3cc36e8d11057a 0x2d12340c2e70b56 0x2e1a468c57309de))) (q (q (w 0xc6c0f1805100aa 0x311c096827b19a2 0x26c61738c0d0ad2 0x78a4f1c5731915) (w 0x2c7447789fb1a3a 0x283e17385ab050a 0xb9c2d588ef0071 0x290e20183f69423)) (q (w 0x284c42586e30896 0x34a466389ff017a 0x283c508827b1a4a 0x26c417383c50be2) (w 0x278c22280a30d02 0x254c6944a0f8b56 0x3532508c2e70b56 0x23bc692824b198e))))) (q (q (q (q (w 0x283c2b48a110256 0x28c22286811362 0x126c50b82e70b56 0x92e18280210532) (w 0x269418d80ed00f9 0xaf4096827b12a6 0x16ac07986dd1a22 0x92c149468185ce)) (q (w 0xa4e2b7853c8497 0x75c08e841f0709 0x2696093831b0632 0x228a507c41f1909) (w 0x283c3b188130b76 0x76408e80e1016e 0xb9c63b831b03ae 0xa0414c829d0936))) (q (q (w 0x8422283c50496 0x1e5a125c0a3060a 0x74c00f831905ee 0xa66096880b0f8a) (w 0xfc1b681c51129 0xfdc07682768937 0x4b450085af1526 0x15bc542828517da)) (q (w 0x4722ddc4450b5e 0xc0418d831903ae 0x2dca44ac1270252 0x2a4c1fb80ed01e2) (w 0x16bc54288950b5e 0x1fac2dd82810ade 0x28c1828021088a 0x16b459540f18496)))) (q (q (q (w 0xa14254859c8b77 0x264e4c988189423 0xc6207bc2f701ed 0x29262f381d30cea) (w 0xb5e0eb82d71129 0x1c41e683d30715 0x1b8c2a783ef0896 0x212c1a088d7124a)) (q (w 0x216c361805f0c86 0xb721c5c0d10812 0x113c2258c7d0b7e 0x1d6c2a7876885bb) (w 0x187c084803f0ec6 0xb7616e86ed111e 0x16fe3ea80d11031 0x216441a849b0edd))) (q (q (w 0x1b0e24e863b07aa 0x2a5242ccb650211 0xbcc096489586ea 0x292e07b81130636) (w 0x1fb2526c1131549 0x1fcc3e187fb0716 0x1d8c068875a8717 0x296e0848105007e)) (q (w 0x1484125807f0715 0xc140108ba901e2 0xc1401089430ade 0x4a468040f18496) (w 0x13e2b7804e8717 0x952532c56f1751 0x81c2d8856f1126 0x3c650b80f09127))))))) (q (q (q (q (q (q (w 0x1f143fe89a100bd 0xbcc6684a7b9016 0x4ac56a81e3023a 0x17c1af8a9494ff) (w 0x17e3e187fb0fda 0x2ca427785b314f6 0x27ec12583050042 0x844f14a7b850a)) (q (w 0xa144fd8aa5860a 0xde61bc83529553 0x2ade20b80c3132d 0x1fec3fa87f30f2a) (w 0xde45258abf8f86 0x29ec55485e71a8e 0xc14010844513f6 0xa1a53dc28500fe))) (q (q (w 0x1f1400f87970226 0x14341a94aa99016 0x2aa465f8a110a2a 0x89c58e8b730b3a) (w 0x7a4127820f0446 0xc14010828514f6 0x143603f80f10496 0x3274606807b0ff9)) (q (w 0x1ee222880b0f8a 0x13bc2f885b300bd 0x1ec182802113f6 0x28c125807f0a1a) (w 0x1ee3258a5a80bf 0x293453dc7171439 0x314a554c445025a 0x1ec554849d1c42)))) (q (q (q (w 0x17c13d8adf0b66 0x1fc05183050042 0x256c41a405f8a1a 0x33b40098a1c92b7) (w 0x202c4048c9d0ec2 0x39a009c0a3088a 0x143c18c831f1b6e 0x4c5ae83530a2a)) (q (w 0x92c05183050042 0x13d423880f100fe 0x6842724aa989d6 0xdd40ee851b0632) (w 0x2b7e28684eb1552 0x2b7c573c4f3110d 0x2b7e02f850d13f6 0x4a387c1d30e1d))) (q (q (w 0x1c3a009c471197e 0x212c371844f06be 0x1dbc50d87708e1f 0x2bde084803f0eda) (w 0x1dba387c12d0e1e 0x1c3c580c3d50c42 0x1fc12584ed0026 0x9ec12d80f10a1a)) (q (w 0x1c3e27a8adf049a 0x34843f58cbf0955 0x934286824b0e1e 0x1114361470f95be) (w 0x192c57b46c38146 0x2afa361c07f0d86 0x1c3c361812d149a 0x17c56f825b04f6))))) (q (q (q (q (w 0x1ea02fc50d01e2 0x1fc59581dd0b66 0x14427883588d87 0x11143618a7f00aa) (w 0x334405183050042 0x83c1278df90636 0x1b0e02f824901e2 0x21ec58084ed135d)) (q (w 0x1fc182802103ba 0x83c1278df919a2 0x44c55f470f81e2 0xc6c361870f14fe) (w 0x924127820f1bf2 0x28c222850d00be 0x33845d3405f81e2 0xee43f5450d850a))) (q (q (w 0x17c12583050042 0x327450d880680bf 0x1e92361c80b1012 0x1c3e3e98843003e) (w 0xfc3e788a51025 0x112c2278c7d06da 0x1ff2325c64b10f6 0x11144058c9d0dbe)) (q (w 0x20046768cb090f7 0x202464e89af900a 0x20f450d883894ff 0x20d424d883a95bf) (w 0x2bde3e988430ede 0x162c074841719ad 0x2c063a6886110ee 0x2c2e074886b0f39)))) (q (q (q (w 0x2c6e3ea816d106d 0x2b7a591c14304ad 0x2c0622586911602 0x1cf4136840f119d) (w 0x28741af83470e62 0x150443e887110ee 0x202464e880114fe 0x15cc3dd880b0f8a)) (q (w 0x17c2f585750ad2 0x92c0518445046a 0x223c42c405f81e2 0x16441d48cf8dda) (w 0x20fc41688350852 0xeec1db40599086 0x4a42b98de0967b 0x5640f2835696af))) (q (q (w 0x76407881291946 0x211a0f2c05f0502 0x20c4838e351776 0xfc4a8889b0dc6) (w 0x202c3e2876110e2 0x111416b81e50aea 0x17c140824b0146 0x1d6c2648b6883cb)) (q (w 0x1da43b5876d0ee2 0x228c4be81b496bb 0x19ac3818b5d007e 0x195452988811196) (w 0x303402c80fd1136 0x111416b8c710c96 0x4bc5ab81e50146 0xa0407881291946)))))) (q (q (q (q (q (w 0x15a453f4b6780be 0x11140f28b670aea 0xa045ab824b0146 0x2c820f2c0f100be) (w 0xfc4a88a7f80fe 0x328c0ac8c990ede 0xeec1408b570252 0x15d42b4880896cf)) (q (w 0xa0416b8b6696d3 0x17c0f283d516d2 0x3c412580a3088a 0x111439d8a7a80bf) (w 0x93455441e58b6e 0x351c27a824b0026 0xc140108acd01e2 0x96c361401380fe))) (q (q (w 0x796222889503ca 0x80415a803d0259 0x1b0a15acacd04aa 0x4c15a825b0772) (w 0x3c46a3824b03ca 0x17c1828021159a 0xe20f2c4450146 0x344215ac28519ea)) (q (w 0xd5a361c9fb182e 0x9ec09684ab03a6 0xad443e86c306be 0x32320f2c05f03ca) (w 0x2e9a554cd111a3a 0xa142f8895308fa 0x1ba44024b6791a2 0x2d9c63081b70ec2)))) (q (q (q (w 0x95c2458aa9191a 0xa1428682551a6e 0x2dc622283789553 0x292c38b88cf0895) (w 0x13cc4f185b716e2 0x11141428aa900fe 0x2d4a467c3050042 0x4b2554cd111a3a)) (q (w 0x2dd65548b719226 0x2b9a56fcadf1075 0x17c078824b119e 0x77c4fd48cf83ca) (w 0x12a45d341df850a 0x2de614289fb0402 0x22043b58c5f10d5 0x2aa44fd4b818ede))) (q (q (w 0x4b45268b009707 0x232c5c1825b04f6 0x1fd2580cb791136 0x1cc45808b811146) (w 0x21f444d88711196 0x3c40f288cf16f2 0x329c56641e580be 0x76418c8129027e)) (q (w 0x4a469e48cf8502 0x5646534b018502 0x47460d81511707 0x76418c831f05ca) (w 0x4a41828021088a 0x16dc43d4b8b8502 0x4fc69f89e3197e 0x21ee09483050042))))) (q (q (q (q (w 0xacc5c6ccad1439 0x2c746bd82e5194e 0x8422280a518e2 0x21ec1408129060a) (w 0x16dc1fb4b959716 0x75c18c82e50e2e 0x1fc4a8803f1702 0x100c43e8281088a)) (q (w 0x844388731143a 0x2e544a18b97860a 0x92c182802110f6 0x3c402f81e51716) (w 0x76468841e58146 0xb9406c8319057a 0x105c3fe8c170f2e 0x287436f825b100a))) (q (q (w 0x200467688771962 0x15d42b98b691016 0x3c412581e50bca 0x4c1db41e580be) (w 0x2b346a38c9d112a 0x2da41dd80a3088a 0x8412581e507aa 0x34845ef4013860a)) (q (w 0x314c37784ab06be 0x18ec2768c1b0b6e 0xc140108013056a 0xf545b4805f0146) (w 0x29f2009c24b03ca 0x201426484091342 0x32ec40588030ffa 0x278c245853f0b6e)))) (q (q (q (w 0xa1464c859f11a2 0x2b9c27983050042 0xf545b483bb00be 0x21ee009824b03ca) (w 0x4c43d8b790ff1 0xf545b4805f01e2 0x167a009c24b03ca 0xa0409483bb0abe)) (q (w 0xf545b480130ff2 0x4e12580f103ca 0xab201ec2f90079 0x1f4c21487a50186) (w 0x3c66e887c480bf 0x840f2c4ed0cad 0x28bc2ef487b860a 0x2184371844b0806))) (q (q (w 0x144452d86451096 0x111403e83190dfe 0x2cc01b848b0b52 0x233c079803d0ff2) (w 0x1f61828021159a 0x1222059c87112e5 0x13ac03f807d049a 0xc14010894310f6)) (q (w 0x176c2d48a5a80fb 0xbd4668822703ba 0xd5a4b9c07f041e 0x27ec12981d902b2) (w 0x5c0918074945f 0xdbc35e86250c62 0xcdc1cd80e300c2 0x28bc12d80ad0156)))))))) (q (q (q (q (q (w 0x254401f804312e6 0x100c27a807f1576 0x226c4838637068e 0x144401b406186be) (w 0x334411385db0bbe 0x38e12a820f05ea 0x48e07986dd0259 0xdc450848b0165)) (q (w 0x96c13d82810246 0x21f4201806101c6 0x4c43d807d143a 0xa3201bc0a30496) (w 0xdc030c6810502 0x4c051844510f6 0x12d426389d0806f 0x5b4234870306be))) (q (q (w 0x1f144018a5310fa 0x1eec400806112aa 0x17ac2ba856f0ae6 0x111411a80370bca) (w 0x4c079824b0146 0x11145378c9c806f 0x3cc182802116d2 0x92c051803707aa)) (q (w 0x15bc61340378026 0x23bc096407d8b4a 0x8448040e39aa6 0xbec6aa4123860a) (w 0xcde0918012851b 0x7a44d282c301e1 0x37c42d280e30526 0x3c617c88ee81c7)))) (q (q (q (w 0x4b44d289f507ed 0x169468c855301e2 0x2e8c63540f19752 0xe6e2d28c268527) (w 0x18963ce888d101d 0xd9c658848d1245 0x21f444c873106c2 0x63c3128a1d10e2)) (q (w 0x3c41cd807b0dfe 0x16e42228df10fd6 0xc14010856f0a42 0x92429e463180fe) (w 0xdc12580a30c62 0xcdc00985a50ade 0x1a0617c8b628c63 0x38e2b783b901c5))) (q (q (w 0x1ff40b680d114c5 0x15bc5d487c51006 0x1eee2a988748d7b 0x2ea407183b90d79) (w 0x28c222825503d2 0x842b780370496 0x38e3188013060a 0x202435ec48d0165)) (q (w 0xee4450c801100a 0x38c12d828511df 0xdc12583370c62 0x38e18280210ade) (w 0x94c4fd81550631 0x153c15681e90586 0x34442d864311ae 0x10a441a80f118a6))))) (q (q (q (q (w 0x11144888c9d093a 0x2ea46f8807f0776 0xc1401088df0ade 0x24441db8c9c81e3) (w 0xc1401083bb088a 0x48c07888df0ade 0x4c05180e307aa 0x169c59440e3806e)) (q (w 0x35b437f876081e3 0x2c7444681b70f2e 0x1f144018d530ffa 0x2c74146844a866f) (w 0x252c42581b70dc6 0x4bc65a803b0212 0x1fc2228337197e 0x169c2b984f3123e))) (q (q (w 0x2d5c182802113c6 0xa362798573110e 0xa14140824d19a9 0x4c12584f3051a) (w 0x9362b980e3006e 0x2c9a146c5730771 0x6dc4c443378b4e 0x153c58e816d0d1a)) (q (w 0x1f146a988030ffa 0x2d5c48f8337051a 0x95c097825503d2 0x13cc2b988870ae6) (w 0x18c61428886851b 0x92c12684f3051a 0x84009857301c6 0x1d82126c037060a)))) (q (q (q (w 0x2c740db81d11ada 0x1f1440187fd025a 0x167c2ac8cbb0b92 0x13cc48f89e3066e) (w 0x15cc4438b570ae6 0x13cc31884f30776 0xc140108573049a 0x38c01b80130496)) (q (w 0x83c17a89aa849b 0x169c2ae8680851b 0x328c0ac81428c63 0x1a0664c859f0ab2) (w 0x27ec5088559041d 0xfdc372488d8ad2 0x2c7417d85c90ba6 0x4a4651887502aa))) (w 0x842b48445111a 0x5c9860a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(7,846849518089057878094811643976),(9,76169447903163196956721177),(12,123160268841054),(13,6973684499365963677840),(14,62870636630567371377090700),(15,563003283695091741),(16,8228072085981523329088),(22,15717511525130361974661126),(23,139104731619553),(24,75264524651099022461124776),(25,297140974715045566830726447156),(26,544997683627565111),(27,72844901899222966726279193),(28,74357424250847898308542632),(30,1139543209829400749),(38,37782510950181813489213480),(39,76171551102239317522047154),(41,56826155070416369027842188),(43,599228873367202145806010007638),(44,5111781311528574073260272069312606),(45,2596448045215107201488736408494095),(46,16510541974),(47,94909827478753528008081468),(48,626470808782828660123984388248),(49,174245343485076545577999447655686326140945),(54,16912490593),(55,869296445190471852),(61,8043618164841483321366),(62,139104933011639),(76,25993897478173524536410118),(82,623997044508770051025085538473),(84,1072084487061781021328693927950),(88,37478951172067865624117276),(89,4722911475605470642232),(90,61147084264056981564232900480975929392),(91,4722803383716654276633),(93,3911128619624664481798),(95,1080987064529297504),(96,224852074258438),(103,12765628835850292445195),(105,1824007880823758854),(106,471003302292031396619141248257605373231130),(107,122605210910735),(113,601697196626504243985670455321),(115,72846562344906773411102872),(116,9298248970029465772060),(117,15033958529),(120,1139547610694869214),(121,139104932995265),(122,75264709168096399968370840),(123,869295894763380881),(125,1179663),(126,544988887534731344),(129,38689205310393581171818510),(133,7121271973750645170329),(134,14361747479),(143,708176058198369892656310870045),(145,626471110645209065217120280670),(146,222104838832168),(154,13208413748962376736809),(162,869295894427836569),(168,132506721845393),(174,4722911470105966075952),(181,2176950011520534855686),(185,32038674276311596202786826),(197,135254628819094),(199,5030577370715572562877469703208982),(202,869298094457749649),(209,2029367051181713702926),(210,4722830405312002261006),(214,63140926257732844179407098236942032968),(229,11806492703664302792721),(231,106115557187752),(234,1139543212849717435),(237,1121528814339694737),(239,41875732796355807458372354989874282646),(240,4612208486017445404701),(242,1139544312562565303),(243,6288294768480509702892160167493654),(255,460560847443929816517009170519),(277,233104854622302),(279,921139219441970303187357696050),(285,1085473625350676640),(293,58337422881250920301781017),(294,571986635683655117388091473945),(307,1396182408629731369),(315,9298285036216457314460),(323,7895855052269082558486),(326,76473782552654219132223667),(328,837769592356388891),(329,76473782561672416254722225),(332,343044673190592548020214283629416292204594),(344,12685041835),(346,616568497394392254151730323624),(361,4543720312066008540204297853034583),(363,623989486767011060931932389521),(366,2810220604971443519318031355036577690433241110),(374,9224353924940186337436),(376,563001636575256635),(382,62128715735100),(383,1117012566838542363),(385,75264709114053204439924888),(388,11806479192865622130736),(401,220457719136328),(411,1139545961427427550),(412,1085498367718178993),(421,279803768429039432424491483185),(423,576512432571498534),(424,9298276025712023183453),(426,1704078),(427,132506722107568),(437,309519165997517736970058792977),(444,1080994767486828688),(445,132506923557050),(449,4722875442960160981009),(450,76473782543654718270832812),(453,76171551124784803315335337),(454,56831352556529929865878990329846833225),(461,139104933036275),(462,111225898279994891748900881),(466,12618090910408166268998),(483,1824024375511933004),(498,1117015867790123191),(500,106114751537264),(502,4650209049288385189583074884517069763633700946),(504,4722803383716654194714),(522,38689869402176441069002778),(524,74357535052909530504831128),(530,616568497468107172852530602136),(532,1117021362931564587),(536,1139547611231649980),(537,114852565094406983399596124),(565,61479310120983581885907971940762877992),(583,13577312604388663763017),(586,157236001693710),(589,4612194984015662899217),(590,9150422813660022513722),(591,891425031574052344718489354278),(600,74357866981713966171349158),(608,1126030764498362541),(619,33853944816841031007174696),(620,2515318405289453831147565816905772),(636,2596457950851521356260047210610769),(640,9335178530960946200733),(646,623997044508990752146509455510),(649,130307833077937),(659,4722888963654916227154),(664,138005152481459),(667,1126034063570198711),(679,1414189112973811762),(680,1013416031648391321),(688,41875753083718380303702393506932121778),(703,316950433453469274220672852028),(704,103915929870504),(733,1108019115171078366),(735,1135026965348057115),(740,23112771412505332141450977639873096597544626798680),(742,128652524994575),(744,4722875446808451612720),(745,134706416558269),(753,28455207006),(771,213856219643910),(772,128655813968043),(773,216055242899462),(774,218254266155014),(775,213308745809960),(776,222652312666118),(777,37783212016547851070570576),(778,224853617901608),(779,1878104952422088730),(780,3449143),(781,3481969),(782,576514084926357584),(783,3547451),(784,70375052591121),(786,4665493997849842414181625887391766),(787,137455128633530),(789,10552519480648845975566),(790,7707939646129764596837884078243900),(792,76473708765686170631176365),(793,981902378725490711),(794,3449113),(795,3514649),(796,1094501717944000695),(797,9298275989428407902297),(798,626471412655433664724085383328),(799,75566055071195373595508758),(800,10589007612394074726480),(804,70375052623886),(805,5111761497232397935748090474250328),(806,216057524879400),(807,663567),(808,220455571390504),(809,76171182081800993336590422),(810,28992077918),(811,1139544312361238711),(812,767598389157479723068165505046),(814,162183602864200),(815,609139647937514289362132959401),(816,3383599),(819,20335034462),(821,3547439),(822,3186995),(825,1135043462049980603),(826,8892402627795351896237),(827,297140370178357800864439533623),(828,1053921481601671183),(831,3547447),(832,42041886295828921573487399003636564151),(835,3383611),(836,71939277197953247862259734),(840,9298275991627162722397),(842,9298239962829606887517),(844,157236001693722),(846,4612208486566060326968),(847,1121528813870096557),(848,98967926169768),(849,3547457),(850,3187043),(851,3099395317538511470598),(852,3187015),(853,218258695880776),(854,3285329),(855,222656742391880),(856,224306009833544),(857,3318099),(859,13208386729564038815799),(862,38690090848697360352739384),(863,1085473625149415596),(864,5132063721132004198084110181605548),(865,609139345595410448109308141736),(867,3383639),(869,2596433184796368979650289248952342),(870,2941271),(871,3514711),(873,86441406214258966426402826),(874,135255031472278),(876,3514715),(878,76473782579687914745634989),(879,68725987041368),(880,869298644482162856),(883,4243161012903637884942),(884,316946806048821131826755403793),(885,2332704912893443004169322554957849),(887,68725987041360),(888,222109000056931),(890,2941243),(891,3449191),(892,3481959),(893,1288081174434127886),(895,1139516820946133137),(897,3416427),(898,3481963),(901,8633945489401927565418),(903,76171477058537498595827762),(905,5050929123097377566679299564994608),(906,309521583996834513706558095408),(907,1135030266030686301),(908,157236471185425),(911,11879587985),(912,35063091961341453757923366),(913,3449203),(914,14966522007),(915,38690090862204860699959352),(919,309521584107542002496432750657),(921,316949224343182218854402818104),(922,63145794036037720617211347521329856569),(924,36573880323514957748928556),(925,1085473625417687185),(927,86446830160559465074344030),(928,7626800101776696917023053826572344),(930,16175055056),(931,576512433712496688),(932,1139516820946329760),(933,4722929496601989464156),(934,28186771550),(935,1121520015226929305),(936,9076761955752708817048),(937,316949224343168704206558650393),(942,7626800101776549144912080545464376),(969,1288081176313143313),(983,10552222236475899723791),(989,626472924587566020696464621735),(1011,10552222236476369985562),(1058,1008885488952279089),(1059,10552501459653266948122),(1060,166029477363729),(1061,3383583),(1062,2629919),(1063,1121520015226888345),(1064,2941231),(1065,9150621011627119288416),(1066,9150621011629736509529),(1067,8486340029205837258813),(1068,1288160350210605078),(1069,157236270161942),(1070,86447346669393527331102742),(1071,10552501464054668967962),(1072,3449209),(1073,4464621029226359300152),(1074,1008908577555570715),(1075,3088671),(1076,1585337444088873040),(1077,13872496542763753201752),(1078,1035947773545725979),(1079,10552501465704473690206),(1080,27717009502),(1081,38690090808156164995727385),(1082,75264709168105197135134887),(1083,4722911482202540408888),(1084,8855274910682846732315),(1085,626471111014143946691311312990),(1086,576514084926324816),(1087,2892091),(1088,8855473062466563088465),(1089,38689869460746878073749542),(1090,4722911482203211546680),(1091,1117027963626176743),(1092,3023135),(1093,24764219486),(1095,3547423),(1096,1360143716006101034),(1097,9298253493974487982230),(1098,132506655056017),(1099,1441222257086570552),(1100,8855419025868775497821),(1101,28723642462),(1102,423361457267326990),(1103,8855139778499468304443),(1104,5030631862445601658488030388469816),(1105,12987016787982040104977),(1106,157236270161934),(1107,8855198355534348337206),(1108,1360145915297792014),(1109,1020099166546597750554042572848),(1110,34456378341592113233592338),(1111,11437526296992653131814),(1112,623997346814250652544062136503),(1113,14020088512500382261301),(1114,1657391190910009385),(1115,166582320054286),(1116,102266998014131),(1117,1139548161054187691),(1118,725165861937872960),(1119,1139543212648366288),(1120,1085473625149415592),(1121,1139548160853393643),(1122,132504104632497),(1123,106115288629401),(1124,132506252411040),(1125,3514721),(1126,131951059927055),(1127,73148904457782165740380329),(1128,1058472920924774583),(1129,869293696008650897),(1130,86322065391674),(1131,3416379),(1132,2580767),(1133,74355727132347926221029390),(1134,133605562745051),(1136,869298093786661009),(1137,36574286156395327020269648),(1138,3099395317540793450536),(1139,9335178522163108225184),(1140,133605562712279),(1141,3481903),(1142,391843407372566542),(1143,337600986614789166314149167659678910038072),(1144,968375087236792470),(1145,4868318102953302810566813484286039),(1146,1292563883072208918),(1147,3449175),(1148,9335174031210951671976),(1149,396364600662237198),(1150,3088727),(1151,2547999),(1153,1878059874592972850),(1154,3416445),(1155,3514655),(1156,9187586568370538348697),(1157,4722884450159415746589),(1158,9150593972441799458873),(1159,213310893555784),(1161,9224241334399545000109),(1162,9187573042176412975271),(1163,9335178507319298637978),(1164,194067023872014),(1165,194067023839246),(1166,18136064257745605194104854),(1167,1139545961628680411),(1168,137455464145121),(1170,3416411),(1171,2842967),(1172,2596455474971368998528150712074328),(1173,1139547611231748312),(1174,9187528005075795230806),(1175,138555109933185),(1176,136355549806721),(1177,4243161012903637884945),(1178,1117015865105063990),(1179,1085473625686253728),(1180,1139543209829310624),(1181,9187586561774139924664),(1182,1117019163639873575),(1183,1753183),(1184,1414199009652203549),(1185,122058072834134),(1186,8634085096041432768608),(1187,1008926173768187931),(1188,1117019166458519654),(1189,423364755802210318),(1190,74962293218737005958398120),(1191,1035930179346415643),(1192,70375052591118),(1193,9224425985283003441333),(1195,11585118287070851473434),(1196,1116994424628682904),(1197,94909975115782902760308856),(1198,135804183306390),(1199,138554572284001),(1200,9224425982534224330924),(1201,76171219038350535755694252),(1202,1035947773277192231),(1203,1835103),(1204,1126033513680527582),(1205,1670866251771428886),(1206,1126003273486385203),(1207,1126003273485410347),(1208,9298010295746184970396),(1210,130856783036497),(1211,76171440412790219152425132),(1212,1126002723596443802),(1213,213858971246598),(1214,1080992565912535083),(1215,869295895300432032),(1216,1918659564040838266886),(1217,3947837442596651810822),(1218,3416435),(1219,1360145915297710094),(1221,9335169529810549293227),(1222,3947873480190300733454),(1223,5111763965556690314089785361506460),(1224,76171218835662161023672476),(1225,10552672637127211581454),(1226,16577683610),(1227,37783101309053561691414554),(1228,114852675792886373586575389),(1229,16980517099),(1230,1139533315969605789),(1231,13023977843318680387640),(1232,15973728337),(1233,136349106503695),(1235,136352327213111),(1236,123154966773775),(1238,614091405253595979141926862939),(1239,5111766455643270713876262396035158),(1240,5132048865247106874298533540192424),(1241,12483125291),(1242,1085473625686335657),(1243,4722848419710847377458),(1244,1085498367650955373),(1245,37480832969660159670714408),(1246,132506252443864),(1247,130857387212905),(1248,9335178535359059861691),(1249,869297543963713689),(1250,14020088508102268911676),(1251,1107986675685048371),(1252,133605562736794),(1253,13577366650333239574576),(1254,15503966350),(1255,15503966416),(1257,2029367054480517152790),(1258,864793390217691179),(1259,76171514222288910711308504),(1260,113643749955257344492765209),(1261,8634112159971199967296),(1262,1121531561641844793),(1263,28411970635972499376095246),(1264,911162558709718156508953706535),(1265,137454457438391),(1266,132507124900062),(1267,16175079646),(1268,130857723322555),(1269,1108011964452716694),(1270,16040788183),(1271,106115020226720),(1272,869296994879168672),(1273,17833685210871661313736710),(1274,136355885326525),(1275,995415377369866427),(1276,74960522106096258303393944),(1277,9076834013346746745000),(1278,9224241334398806737050),(1279,8818412964777196601498),(1280,106115221528736),(1281,139104933011634),(1282,1292563883072307222),(1283,15772377296),(1284,1139544861244612796),(1285,131953543487632),(1286,100065222246415),(1287,1139532766213791901),(1289,157236001456153),(1290,1126035163081826487),(1291,16308986039),(1292,1085473625417654417),(1293,4612231017210527285304),(1294,576514084926357592),(1295,4722789871818260496410),(1296,3947873480190435049486),(1297,1292566082363932698),(1298,3210003717241516040217),(1299,9187586557925647900822),(1300,1085498363892015185),(1301,3468240117676453838862),(1302,1080966174814453809),(1304,13873055053439984148568),(1305,1360145915297792017),(1306,13356005721448725102666),(1307,1974497),(1308,710644987285523768764405342222),(1309,869298094524833945),(1310,1121530463808970936),(1311,9298244511517399384272),(1312,1126034609567867050),(1313,137453853433949),(1314,1288081174434127894),(1315,1094505566234435767),(1316,9261351020068693541037),(1317,869295894427836561),(1318,106114483200145),(1319,869295894494970001),(1320,15436488871),(1321,27918336094),(1322,4722929486155689426973),(1323,569508638730345775145205293104),(1324,869297544769020057),(1325,10552519497144876122134),(1326,15200693646216236204092),(1327,75264709168105747360973009),(1328,21140340830),(1329,4722789853673566847002),(1330,133606435176631),(1331,4722789852024635015190),(1332,38690090763120168722120729),(1333,4722875442960161013777),(1334,13872496542763753201720),(1335,135254830145625),(1336,194070110748686),(1337,5111786265102341345664596455121074),(1338,224855966539786),(1339,13208413754460270772294),(1340,8965986915168185295014),(1341,623989487689213125837430964312),(1343,9076888081831243997207),(1344,1558296054712582203),(1345,13873000952519625441368),(1346,1135044561695850739),(1347,8302039255196167012536),(1348,1396163716999209010),(1349,4722789854223926706202),(1350,1121528814205984976),(1351,1441214007528054809),(1352,1121530462130938039),(1353,133605361377434),(1354,15503909072),(1355,15503909014),(1356,963872585308356635),(1357,16779018459),(1358,4722789854223926640669),(1359,15973753040),(1360,1842129483595890698),(1361,1842040971433844776),(1362,75566386990971719219159134),(1363,137455262818529),(1364,58337570707452373815853201),(1365,264944558653512676857186967592),(1366,1288079527045734425),(1367,1139540462862344379),(1368,869298643206906009),(1369,38690238422652149052342320),(1370,9076626847213796335785),(1371,4612194984015662899229),(1372,1085491220154384544),(1373,70375052623894),(1374,1950129011758170168),(1375,9298240005715526910049),(1376,576512433712496696),(1377,940873120095320660024565923891),(1378,138554573152475),(1379,1107986675684237335),(1380,136902151184556),(1381,544983389170769934),(1382,1126032413497737399),(1383,130856783577103),(1384,15772401806),(1385,37783101318056363772248104),(1386,8855306451275012636816),(1387,106115221422141),(1388,1085473625619144864),(1389,8892380097153099825312),(1390,4612194984016132948048),(1391,623996742129952822722942402616),(1392,137455464177889),(1393,3763460089243790032902),(1394,708130115438110274008339685390),(1396,623997044508873633816582217907),(1397,1126003273485410331),(1398,3039579),(1399,869298094457725081),(1400,114852675792886373922201692),(1401,1085473625686147217),(1402,9076798002144061350041),(1403,623996742056138865515625906273),(1404,36572404376805883791949839),(1405,1630361895557636173),(1406,36271648864101102483046444),(1407,15503909046),(1408,623997044508990757094311780521),(1409,9335178529859287007386),(1410,1139516821147566234),(1411,9224462010781151871130),(1412,38689205319407381120237590),(1413,7626810005901326202649757012918300),(1414,1855553419583356976),(1415,563001634830377008),(1416,576512435188604942),(1417,15704924331),(1418,1135039063466533051),(1419,111225898334040836526579789),(1420,1108007568621101079),(1421,1135035761441079339),(1422,1121502422705299632),(1423,1139532766281162906),(1424,9076888081831243997334),(1425,9076834013346746663062),(1426,130304812941480),(1429,1126035162948002014),(1430,1121502421899804825),(1431,9187586561773535764633),(1432,11806492736650255753272),(1433,1139547610493149365),(1434,1139547609687875765),(1435,75566792796825545340256426),(1436,1121529912375042229),(1437,869289297358069913),(1438,1108007568553459801),(1439,9335178530961013186717),(1440,1121523315305275561),(1441,134706416238771),(1442,1108016365989249211),(1443,626472621507308656729961898138),(1444,9335178535360200933549),(1445,1288081174165667865),(1446,9187586568370605449369),(1447,14314966166514163875880),(1448,9335178535360469106861),(1449,869297544769175725),(1450,8966153550553824026792),(1451,8929264565456276480169),(1452,131957033582769),(1453,7140022271285145518107249622048785),(1454,7342856271450572102912476829245456),(1455,137454927306938),(1456,136905372803239),(1458,15973728271),(1459,343046169282103380749239673272323639009447),(1460,135801967935574),(1461,34156139337734042256015377),(1462,14020088512500852293692),(1463,1842034374364004401),(1464,75564985011401072775151784),(1465,1121502422705299616),(1466,619028357213397589823445074065),(1467,614088989689614236998236381232),(1468,41875732796355807458372354990142841000),(1469,103916332564659),(1470,130857655820397),(1471,14757656497436332810258),(1472,511826555561595491127575596415083153596432),(1473,621519048330381602910006313129),(1474,16712081639),(1475,129207314808974),(1476,157236270161937),(1478,41875753024290001652992660000905871448),(1479,12215263399),(1480,316949224232501754411876884536),(1481,12618090910408166268950),(1483,188591443229077925427213736936764956363955679475253336),(1484,207996898847108949220239237138),(1485,3468240117676453863438),(1486,4722789854223926640666),(1487,1950089428668301334),(1488,9187586561223779950761),(1491,76171514222288910174060724),(1492,135256239595742),(1493,1126033513479200990),(1494,133606435250398),(1495,104575551798932480008347677),(1496,1121523865061097655),(1498,114852675792881974466011165),(1500,34456378341592113233592347),(1501,224854087524358),(1502,1441220608355999797),(1503,213309618290737),(1505,222105711312945),(1507,9335178535359059763379),(1508,3911052058430999224326),(1509,1139544862318485724),(1510,1139546510109139101),(1511,1013431976714576017),(1514,106115020071065),(1515,869295895300276381),(1517,11585118287072999202845),(1518,157236269916174),(1519,130856783577232),(1521,1896072624640639014),(1522,15200693639618360901680),(1523,1108016365989249243),(1524,1126035163081818294),(1525,114852675792886373519163437),(1527,18438037404183536125165574),(1528,135255904018614),(1530,1053965470590042155),(1531,1130526666469933099),(1533,1094495120404201654),(1534,1139544312361238743),(1535,1139545961830113502),(1536,3800263490556664102922),(1537,37783101309056310470483994),(1539,111829918476942290041921591),(1540,135255702618299),(1541,3173218324833016274950),(1542,16510705883),(1543,1878064824006098994),(1544,235851351547921),(1545,139104731619550),(1546,11437499272096421175334),(1547,1085473625619234989),(1548,1072130429748271628603118452778),(1549,137455464227038),(1550,1035951071812124711),(1551,11585118260682304167978),(1552,13651113095329869389874),(1553,114852675792886373922201660),(1554,13651113095330943262770),(1555,1139548161390330099),(1556,16980582643),(1558,1080966175620202523),(1560,3468379729814993911822),(1561,137455665578227),(1562,4612109392530448465962),(1563,1139516821147066461),(1564,986391134678106266),(1565,41210976752245486312890191810476564496),(1566,6936818044912748806298),(1567,76473782579687914410049716),(1568,9113556364152797864000),(1569,9113750021141704401069),(1570,1126002723596443818),(1571,9335169527061300076717),(1572,626473226671194738295756398762),(1573,1139544862184259755),(1574,599233706930532178888206565467),(1576,9150287705671201398812),(1580,4206317070397085155368),(1581,75566792796825545541599386),(1582,8929278042715825545322),(1583,9298248963432396005392),(1584,16846086294),(1585,76170628670473785845219484),(1586,1139547611231781052),(1587,8486321992267675230262),(1588,1121502421899878560),(1589,76473782561672416254722220),(1590,1013431972687224921),(1591,9076798002144061341848),(1592,5111783788617652277633343510970535),(1593,111225898316026438285582384),(1594,13577348635934797389889),(1595,1139516821147680944),(1596,9150670557826466054312),(1599,9335174003719671251113),(1600,1121523865061089449),(1601,9335178535360469491900),(1603,1630362445917470779),(1606,9187347846252058771629),(1607,16040927400),(1608,9150422813659485626426),(1609,1112472676616028184),(1610,9150404799260976144438),(1611,136349643120727),(1612,1121523865061171383),(1613,1008923974476701785),(1614,1117015867252736089),(1615,133605361377458),(1616,869295345208991904),(1617,74357866968202067710476454),(1618,1013431976714764369),(1619,75869024256231153060970662),(1620,76171514199768713148104873),(1621,1121502422637977753),(1623,1139545961628680379),(1624,4464634545523806421080),(1625,1067475719784079514),(1626,15503909006),(1628,106114214731921),(1629,15503917271),(1630,136905506644149),(1631,15503909030),(1632,16510673078),(1633,136905171468519),(1634,436900847076180033),(1636,74960522101592658407694488),(1637,1126021967331410013),(1638,32946327979816186408239144),(1639,13208386729564038815782),(1640,869298094457921712),(1641,133053592060083),(1642,74962477695186041887326374),(1643,9298276032309361516649),(1644,1094505566234697911),(1645,609139646203511338684223201449),(1647,9187586561771723751605),(1650,76171551088753261006954666),(1651,9150675058121249792105),(1654,9298249001915302977622),(1655,1139545961963888818),(1656,8265136729060617158800),(1657,1085482419967197336),(1658,9187564022332975931565),(1660,968375087236792473),(1661,1094477526137757862),(1662,1094478076094857386),(1663,1139516821147631786),(1665,8781708645409131815095),(1666,626473226892803397595906343085),(1668,1013416031648415889),(1669,137454793089194),(1670,8966153550553824026801),(1671,138555110080629),(1672,842273747646120104),(1673,9298249016208954138736),(1674,113643749955257346237980728),(1675,16779010202),(1676,137455330025687),(1677,75564763632450092364177562),(1678,7121285486199533084817),(1679,1094478076094898346),(1680,132506721984657),(1681,1139544861982556347),(1682,76473708765686720051503284),(1683,76473561182725831608721580),(1684,5132063721132225743661129644015788),(1685,42041866010943438212262158025358778540),(1686,1121520016837755031),(1687,136904298930327),(1688,1135041808822624435),(1689,1878064824006230066),(1690,5132063721132225743661129644015793),(1691,8523238036351483216022),(1692,4612231017210527318076),(1695,76171514204268461733347497),(1696,1013416030842986649),(1697,616567288136508743590943850657),(1698,119857236893723),(1699,138005421367527),(1701,1139513522210095258),(1702,1139514072368562346),(1704,1139516821281865896),(1705,139101174472872),(1706,123159933321309),(1707,15385638485552504725554),(1708,579421830598534488294473220110),(1710,1139544861982597307),(1711,837755298705260571),(1712,963872585039691799),(1713,117659959230487),(1714,1053944579600334891),(1715,576512435457318929),(1716,1396163716999208998),(1717,869296445190406312),(1718,481935191867523089),(1719,747734221765796387574675292166),(1721,10551960980966120595481),(1722,1441222257086570556),(1723,135254830145559),(1724,11437247068317056942099),(1725,9187586540330844307622),(1726,123160268374102),(1727,123160268374106),(1728,27179237391),(1729,1062225701984066208323351543830),(1733,91282533493058972573630478),(1734,13356005721448725102651),(1735,74962477695186041887326247),(1737,1288081176581857297),(1738,1824026575072108616),(1739,15839617247),(1740,1837537373954220104),(1741,1094475326778867880),(1742,91284746525816695933976616),(1743,747746613329252432615513079848),(1744,74355837817346209910948006),(1745,1914089222441812010),(1747,309521583996843517607345029160),(1748,9187586568371209437337),(1749,83021718601742),(1751,4612194984015730294826),(1754,9298262498974652268700),(1755,106115557032093),(1756,28411970635968100255842318),(1758,213858702778378),(1759,93702893101279751723859995),(1760,111225898334040836727963696),(1761,2176950012070290743302),(1762,38690238337057365235744810),(1763,1121502422705283232),(1764,9187347846801076322464),(1765,1360119526280503334),(1769,75264672189038760520261792),(1770,139103120883931),(1771,37782510950181813489139761),(1773,1414189110893436978),(1774,117657408552975),(1775,5111783788617652277633343510962343),(1777,4722848419710780194842),(1778,1139548160517415093),(1780,13651108587333000773682),(1781,74355727132347926221053978),(1783,995365892903387224),(1786,13429788193594314154028),(1787,38689869460746878073782314),(1788,1107989424464371878),(1789,563012082137047099),(1790,292762566369886223),(1792,747802231001098979233220608014),(1793,37782510954695860020535313),(1796,3099395317539249807366),(1798,122607761047606),(1799,599235522606783978857153962078),(1801,166037463318542),(1808,576512435457318934),(1810,38689205319407381858934843),(1818,1010265462251925877840748937233),(1819,137455463710834),(1822,391843957598208026),(1823,8228117154419229171866),(1828,75264524651099022729601203),(1831,869298644482097320),(1834,12765709912188457246749),(1835,576512435457073166),(1836,1585381974309797953),(1839,4722848419710847377434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577346 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e42146c28d04a9 0xe643588bbb0182 0x226431283671962 0x254437f8043031e) (w 0x28741a3807b1576 0x37546bb86e590fa 0x843f58a1d0806 0x15d43f5488d860a)) (q (w 0x17262e4888d11bf 0x2aec4a880431775 0xd1435883b300fe 0x11a43818c870972) (w 0x2236214883514a6 0x327424e8855107e 0xf545b486811826 0x17241dd83cd07a6))) (q (q (w 0x28c1828021088a 0xbe42ae85da8b93 0x3e2480c5a9025a 0x1af431240f98226) (w 0x63e50e818f1132 0x1cc0c782fb01f1 0x2aec055807b017a 0x2874201889b0c6e)) (q (w 0x2874201890114fe 0xa14140827b04b6 0x2232039c8df0b92 0x21545b4883f1826) (w 0xf4c1ea8c9d093a 0xa1403983bb079a 0x1114071824d0b92 0x92c05183050042)))) (q (q (q (w 0x285c039c0370026 0x346c0768aae80f7 0x344408e8191033a 0x353412483b281c7) (w 0x349464e8c77032e 0x344207ccd351a52 0x31dc12a825702aa 0x27ec5ba80e2831f)) (q (w 0x2dcc58e82850b56 0x5e458240e385ce 0x138c557424d81da 0x75c08e824d0767) (w 0x278c22280e3024e 0x2dcc2d58c0912a6 0x23ba071c2e7163a 0x65c12d8d4d0492))) (q (q (w 0x34d46948d2518ee 0xb9c604895301c6 0x15a071c5ab13c6 0x1d8437f81d71362) (w 0x201463b81b70dd2 0x93413d806e849b 0x96c63b424d988e 0x9344a988a11a6a)) (q (w 0x2da44008805091a 0xb9c07185750ad2 0xc1401085ab13c6 0x2c745ac8c9881c7) (w 0xeec2d589e305ce 0x28c01b807b01c6 0xc1401080730496 0x30244a980f90026))))) (q (q (q (q (w 0x38c1dd83d516d2 0x1cc2d582e700f6 0x11141258013006e 0x4e05183050042) (w 0x49c0ec84a312c5 0x232c27c8448806f 0x2c0415a40739136 0x38e009877a80f7)) (q (w 0x1dac168803f1319 0x1f3c4188c2d0f42 0x29c445140f9907a 0x1e7c3b480c3007e) (w 0x2adc3ab424b8f9a 0x9362648b6b0eb6 0x5b401f89191145 0x92c12687d50ee2))) (q (q (w 0x2dcc0db811701f2 0x1d5a07cca3b163a 0x71443c875b1806 0x7144c6424d849a) (w 0x1e9c3b880c3007e 0x1dfa126c24d0faa 0x16bc3aa82b59c06 0x1dca1e6cacd03ba)) (q (w 0x126c55b87550226 0xc6c18c83cd0f0e 0xab21e6cbad0f0a 0x1024068844b10fe) (w 0xf4c31c877e87a7 0x1e140b683cd0586 0x2eb400987770f1a 0x29ea1e9c3050042)))) (q (q (q (w 0x278c51d84450b5e 0x29ea224c3050042 0xf4c22484451562 0xf4e18280210c72) (w 0x1d54161803f13bd 0x1e1416b816d079a 0x2eb422287770f1a 0x94c0f4825700fe)) (q (w 0xb7216bc573027e 0xc7c0ec81d70c72 0xb5c2248301021e 0x95c129807f03d2) (w 0xf4c0948127027e 0x845d685730026 0x71448d42d7860a 0x78a16ec03f1146))) (q (q (w 0x7c3d043cd833a 0x1e921e9c83d0f9e 0x112641d8835156e 0x13e60b68d8f069d) (w 0x1e322e4c3010641 0x2bc3aa8777056a 0x8c458e8b7303ba 0x28f464c8ba70a1a)) (q (w 0x211a15ac5730942 0x7c3ab46259532 0xb7431cc7710eb6 0x95c0f4812f07a6) (w 0x223c52d807f04aa 0x43c38b844b0dda 0x216216ec44515aa 0x1bb412a888f00fe)))))) (q (q (q (q (q (w 0x1c5c180844b0446 0x2dcc18f8ab10332 0x38c22282dd022e 0x17c42d98013056a) (w 0x2d5c182802109de 0x1f1a15ac57305ae 0x18ac374c791018a 0x189461d803f020e)) (q (w 0x223c52d807f0772 0x51438b844b0dda 0x1dec15a8b57088a 0x8427785f10b66) (w 0x4c16b8573060a 0x2166009877b1432 0x1dfc2a0840900e5 0x1e343c587870f12))) (q (q (w 0x95403f868880e7 0x6640a283010446 0xb7408b831b063e 0x4c03983050042) (w 0x17c42d982b510b2 0x15cc182802109de 0x2dca039c2d716ae 0x2e9c2868231015e)) (q (w 0x15cc2508a3d1932 0x4bc0b6834e856b 0x328c3e187f3036e 0xb760878bd5063e) (w 0x1d5c3cf8a330f21 0x195450e866b082e 0x30c01f864890b3 0x1f543d387710c93)))) (q (q (q (w 0x287242cc1b710b2 0x2a0c28e487f8d22 0x1cc420b835f01d2 0x3a64388a1d10fa) (w 0x1e9c446c16d1539 0x1fcc43f80e90faa 0x286442c83190586 0x13ac3bd82b505ba)) (q (w 0x1cc16b85730026 0x1dec0a28abe81d3 0x2d5c009807301d2 0x26c1dc407385ae) (w 0x100c1fb871681d3 0x2d428342d7943a 0x21fe4d987f2816b 0xc6244cc4a11931))) (q (q (w 0x364c0db86430c2e 0x185e068816d1ada 0x327430b88950ea9 0x11143bb87850efe) (w 0xf0c16988169143 0x185c3e248a3888a 0x228c40187610ffa 0x228450c814515ea)) (q (w 0x4c2dd85af006e 0x8456684eb0ae6 0x1cc1dd8899060a 0x1b8c0d6844c8c2f) (w 0x364c321884b120a 0x32ec64e48a18812 0x18a451c3bb088a 0x1dbc3d288170186))))) (q (q (q (q (w 0x2282031c8430fa6 0x202c3fe87c519da 0xf441e180e90ec2 0x1c5c03188a18796) (w 0x16cc4518a19028a 0x15cc2228235095e 0xc140108acd09ea 0x2d5c03983bb1132)) (q (w 0xfc70048a38c2e 0x1cec4a08c5091bf 0x19ac30f88df0eaa 0x5b444d8655120e) (w 0x4c3bb878d0f0a 0x1cc1dd88990ae6 0x15cc57a473b9146 0x23be530895a91bf))) (q (q (w 0x1f1432188d712ad 0x200c3cb880b1532 0x237c47783c30c4a 0x228c39d8a1905ba) (w 0xc1401088990c2e 0x185e03983bb0ae6 0x845d68b570289 0x845d6473b860a)) (q (w 0x8c458e4899860a 0x24062af88a39416 0x15cc1dd859f1132 0x36d244cc0730c2e) (w 0x45c5968b730332 0x15cc2cf88991223 0x1cc071873b0776 0x1a44535876e9133)))) (q (q (q (w 0x2bd43f549199076 0x30c6f5491b8786 0xf0c3e987a50e1e 0x1cec44c8af50fd6) (w 0x15cc182802101c6 0x1f1a39dc0730776 0x206440887630936 0x111438b81ff11e6)) (q (w 0x7fc2d78aa483ff 0xeec5d0877b028a 0x15cc39d861700e6 0x126c3e241ff8026) (w 0x200c3b088999016 0x326423881ff125a 0x4c39d877b11be 0xc1401080730776))) (q (q (w 0x2dcc0e8830083ff 0x2ce40ff8117165a 0xeec5d0877b028a 0x7fe2b9801300e6) (w 0xeec2b989010b3d 0x24440ff861700e6 0x2e842cf877b028a 0x1cc1dd85730026)) (q (w 0x1e1424d875483ff 0x237e3bb878d0f0e 0x200c3b088991009 0xf0c46f8af51133) (w 0x237e1dd857315ee 0x2f5418f81d70259 0x1f4a07bc0f7022e 0x1f12224c8430892))))))) (q (q (q (q (q (q (w 0x20143cb880b156e 0x2bd422483c31006 0x8446f80e301ee 0xeec2b98013060a) (w 0x7fc39d861700e6 0x16cc6b3877e80e7 0x122c2e841ff9656 0x7141c183bb1932)) (q (w 0x1d540ff878706da 0x4c18280210eee 0x2bc59041ff8ad2 0x74c09682271522) (w 0x27ec6698b1d16e6 0xe0e2b485bb1602 0xc1401085691751 0x15a46388ca28893))) (q (q (w 0x2b540578a908c2f 0x185c09488a303be 0x840ff83830892 0x77e2b48073060a) (w 0xc040ffc22313f5 0x75c0e88ab10707 0x1dec08b8b2d16e6 0x1cc009856903be)) (q (w 0xdb40e2850883bf 0x2a8471a4449891a 0x2cac2ba8c93193a 0x1dfc2d984490f0e) (w 0x241c08388a5019a 0x21c444d86e30e22 0x1e2c3aa8783007e 0x111411a87770f1a)))) (q (q (q (w 0x185e00983050042 0x43c18f81d90289 0x18c4508a1c828b 0x16ec2d981450e2e) (w 0x111411a84f51656 0x185c25783050042 0x2a12031c07303be 0xc7a0a2c1df0b5a)) (q (w 0x43c5ea8ad519b6 0x18c606864a8e77 0x18941e189189143 0x22841dd8af50e76) (w 0x18c0a2889b120e 0x77c30b83050042 0xfc37d406380e6 0x1f4c3b787a50df7))) (q (q (w 0x189a39dc6250786 0x5dc67248a18bca 0x28ec18f82f702ef 0x2b1432548df821e) (w 0x226c48388df0e76 0x17942f585751142 0x77c039861700c6 0xc8c26a848e80c7)) (q (w 0x152c13a86830ca2 0x1cc443580b30a92 0x21c4388848d162e 0x9d66cd89fa83bf) (w 0x1722191c48d0ba1 0x1726094812703ae 0x293c2e8c20f13f5 0x174230bc11717aa))))) (q (q (q (q (w 0x192e2e489fb12fe 0x38c08b81450c2e 0x5da0a2c06300e6 0x45c50c831f03a2) (w 0x5142f285eb0ef6 0x1d9a031c01300c6 0x1f2c41788270936 0x132463941459052)) (q (w 0x5de3b887690ed6 0x42e4fd82030215 0x126e3ad89b70ed1 0x7a444d89070e32) (w 0x55412b825300fe 0x43c51d831f0586 0x18c03980f70216 0x7c3ce40f781c6))) (q (q (w 0x226200fc7cb105e 0x35643e3410b8532 0x126c01f84ed19b2 0x840e98b1d0586) (w 0xa6622282d3060a 0x932169c4a91931 0xeec12580f90586 0x42c14c83d305a6)) (q (w 0xc14010812d01d2 0x7a410180e300c6 0x3e603980f713f6 0xc640d084ed1299) (w 0x3e4101812d03a6 0x18e2085c07313f6 0x1c4408583d30892 0x7c07c870f10e2)))) (q (q (q (w 0x1cc07b89fb03d2 0x1c4401f8176803f 0x3264387887112a2 0x94c03f80af03d2) (w 0x57c0aa814504ae 0xc6c18c81b703b2 0x3e609481270602 0x42e1dd8af50e75)) (q (w 0x1cc03180f9003d 0x9d200fc0f701c6 0x45c18d831f0332 0x3dc00f81170b92) (w 0x246a00fc0e300e6 0x344c61240f78776 0x3172126c8391062 0x150461142758992))) (q (q (w 0x20bc41588270533 0x18c16e42d39052 0x95a16ec01f01c6 0xc6c05781e316c2) (w 0x88c548859d19a2 0x27ec2e882270256 0x38c031807301f2 0x21621e9c2dd003e)) (q (w 0x17441118cd10216 0x226c48380f913f6 0x18c182802107a6 0xb7400f80e300e6) (w 0x3e408b864a81f3 0x1cc071801f05ba 0x13441be8738803f 0x14a42c28213068a)))))) (q (q (q (q (q (w 0x286c6fb8c870a4e 0x1e2c0b684690a82 0x1e0c6498c9d0f12 0x1cc43bb878d0f0a) (w 0x294c4c2870310e2 0x11244be81b081f3 0x1640a28177007e 0x21c43888db703b2)) (q (w 0x42e0db86550cd6 0xbdc0858cb90259 0x43c5ea8a3b063e 0x287413b87168217) (w 0x226c48385e50e76 0x111400980f90216 0x1cc2ba856f046a 0x516031801f0ad2))) (q (q (w 0x105c3ea8b1b1539 0x1cc450e87f51616 0x202a13bc2c310e2 0xf0c3cb862d082e) (w 0xc6c161827705bb 0x23bc0a281171432 0x21c439e80f90216 0x7c2ba856f0ad2)) (q (w 0x111411a807300c6 0xa0c3bd401f8026 0x7e009801f00c7 0x7c17d8aef0ef5) (w 0x8460940738026 0x15bc07cc01f060a 0x2aec5638a628217 0x2d7a13bc16d028b)))) (q (q (q (w 0x126e2d483d389e2 0x7f42e4cd810ce1 0x304c21481448c2f 0x1f43e987a50186) (w 0x15bc071828300e6 0x1f600f83050042 0x7a0a2c87b003d 0x100c31f41238246)) (q (w 0x15e431cc6e5143a 0x24a4616464b8786 0x45c18d4683929e 0x25f40b682c30496) (w 0x187c3418a630556 0x1fc12a81e90caa 0x1cc2dc83c30c96 0x15bc29080e30506))) (q (q (w 0x7c18280210b4a 0x42c091814500fa 0x200c54c82768c97 0x38c14180730c96) (w 0x24a2085c10b0ade 0x1f3c3e587c50786 0x7c29085b90216 0x3a4091814500fa)) (q (w 0xc14010856f01c6 0x1e94324876e80fb 0xa0c0798a190fa6 0x291442d879881d3) (w 0x48e62688108217 0x9540f48a6302da 0x18ac085807f01fe 0xa0c03989e30b52))))) (q (q (q (q (w 0xcdc44d890701c6 0xc14010801f0ae6 0x16a44f1414580fa 0x1e443e8890b0f8e) (w 0x1f41828021028a 0x4b20a2c01f00e6 0x280417a827782aa 0x205a324c31b063e)) (q (w 0x3e42b489ad0936 0x192e00f807d00e6 0x3fc03f89c7055d 0x1a0e315810b02da) (w 0x1e443e8890b0f8d 0x226c48381230d06 0x1002372c6550c3e 0x16a455d870f817a))) (q (q (w 0x92c1dd86808e33 0x6d2125c831106a 0x92c0b682af01fe 0x7a40978649022e) (w 0x1c6403f825504ae 0x1b9432a861f0cd6 0xc14010828301d2 0x1f40a280730f86)) (q (w 0x3a6325801f01c6 0xc6c01f81170edd 0x17c06182c3020e 0x3a42b487d30f4a) (w 0x226c32a89070c3e 0x38c14180730c96 0x3a601d8cb480bf 0x3e42f585a716bd)))) (q (q (q (w 0x8460d40f9803e 0x1b942d4824b860a 0x38c141807d01f2 0xa32324c01f00e6) (w 0x287431c840300fe 0x15e418280210786 0xeec6f7428d8b52 0xa343f58af51baa)) (q (w 0xc1401086e50c92 0x38c1418073003e 0x1f402f814501f2 0x51605e8b1e80fb) (w 0xa36567862b020e 0x104401f836915c9 0x100c14687910eb6 0x397a146c34706be))) (q (q (w 0x35543f987c3028a 0xa3408b831b0586 0xf0c50e887d0806 0x1f42f585750fd6) (w 0x17c07c889b120e 0x7c1828021088a 0x7e071828300e6 0x34dc3b7807f0c41)) (q (w 0x285c60b82b51432 0x13243a5405f8506 0x1e9c485881880e7 0x14fc70780731082) (w 0x48c50e83bb0b3e 0x32ac4f185b70e2e 0x23442b98283088a 0x1ce1828021003e)))))))) (q (q (q (q (q (q (q (w 0x24644e2811715ad 0x21c439e8a590d22 0x1cc421883b106a 0xa0c50b88d100be) (w 0xc14010801f01c6 0x2bc64c838a80bf 0x343412a8159063e 0x16c41038cfb16aa)) (q (w 0x38c141805f0ade 0x2bc5744073803e 0x31c418f8d7b04ae 0x1ec5bc8129014a) (w 0x1fe400f82830ad2 0x17e02f80e300e6 0x1ce103838b16a9 0x1f62b785b11161))) (q (q (w 0x158207ccb1912a1 0x23442b985b1040e 0xf0c57a80568247 0x15cc02bca1d0776) (w 0x8402f85790246 0x11142db8717060a 0x7c071828314b2 0x16c40394145954a)) (q (w 0xa0c0a2805f0af2 0x7a039c01f01c6 0xa3618280211812 0x41c01f81770ecd) (w 0x6dc0c889ff017a 0x241c0968b531552 0xa34438889b0e22 0xa0c4fd82011836)))) (q (q (q (w 0x17c0a2801f01c6 0xad618280210be2 0x26c5cb83c3050d 0x17c2bc801f00fe) (w 0x51403982b501c6 0x333c3b6438b8496 0x934224848d0ed2 0x55418c82c305a6)) (q (w 0x95412b81e9025e 0xad407182830716 0x21c439e87110496 0x1d3437b8a53130a) (w 0x17c0a28073051a 0x92c08b8a4e8497 0x92e0718283056a 0x92c2db871700ad))) (q (q (w 0x29641828021088a 0x1cc00f80e30506 0xf0c344405780be 0x111416b424b850e) (w 0x202c5be8998851b 0xa341e1879719da 0x6c2146c8710e7a 0x8414642b5916e)) (q (w 0x17c0398a59060a 0x15c2ba85eb0bca 0xb5e0718283003e 0x305c16b89530259) (w 0x179400f80e30506 0x296414642d780ae 0x2e041b686948717 0x21c43988a1d10fa))))) (q (q (q (q (w 0x10441e186528823 0xc6a208c579088a 0x254c20881170dc2 0x296418280210716) (w 0x1cc00f80e30506 0x15d42f585e500be 0xb5e0a282d700ae 0xe2e09682e10631)) (q (w 0xacc16e84451719 0x1fc4bb815904a2 0x21c4125828d0e7a 0x7c52c83050042) (w 0x179402f857900e6 0x32e409385750bd6 0x76418c82c300ae 0x1044071828305ae))) (q (q (w 0x15c2ba82d71972 0x17c00f8a5900e6 0x15e0a280e30506 0x2dc202fc56f0ce5) (w 0x16ac2b7820719de 0x2abc0768b0480e7 0x1840f183cd0322 0xc6c08e8c7700e6)) (q (w 0x16ac552406185ce 0x21f2071c01f00ae 0x11220a2cc990776 0x1e0c0a2878b1116) (w 0x7643c3836d01c6 0x11143aa806102be 0x7c02b8c770026 0x17ac0ea895280c3)))) (q (q (q (w 0x305c68889fb025a 0xdb43fa41458b56 0x2c8c03f8b090ebe 0x2c142018569017a) (w 0xf340c88aaf1a4a 0x38c0a28a0b03c6 0x15c1738c7700e6 0x302469a4073803e)) (q (w 0xc6c0c780af1932 0x57c093812905ce 0x84030815519f6 0x31dc03981d9060a) (w 0x20ea030c057003e 0x1312071c76f073a 0x6c40b1824b8b56 0x38c01f871d0cd6))) (q (q (w 0x38e63b81b70ede 0x113c01f83c30ec1 0x1c6c33588cb0362 0x2f7a128c5070e3a) (w 0x58c3fa825106be 0x34d426380e30496 0x17ac2ba85691a4a 0x5540ec8cfb00c2)) (q (w 0xc1401080730252 0x15c1738c77036e 0x45c3bd4021803e 0xb9c009831b0042) (w 0x4c0318057003e 0x2b340ec81448027 0x263a00fcc770b56 0x228c2ce4021824e)))))) (q (q (q (q (q (w 0x15046584057974e 0x74c33a831c80c3 0x1fe435e87f480c7 0xbdc49b40738fe2) (w 0x5162748b4481c7 0x346200cc42b0031 0x15a46bd424b8b5e 0xa362d8853684a3)) (q (w 0x2f3a159c44106b9 0x13b40ed42d7887a 0x33e21a80ce83b7 0x18c216ec0f30db9) (w 0x4a469f439d8256 0x112630188968823 0xc20c5c56d0315 0x17ec6394031894e))) (q (q (w 0x15860958b468a6f 0x2c0a318c0f31601 0x4ac68246398b56 0x10de21b8c308c93) (w 0x2d6a325c5630f75 0x10b4365442f885e 0x19d61428ba68ca7 0x2bd2073c4ed01cd)) (q (w 0x17cc05a46818aea 0x10b6216890a816b 0x18c2159c4f10565 0x17fc0ae46318ad2) (w 0x1a262fa8ab282bb 0x221a052c5690149 0x310c09646918ae2 0x6444ff4695828a)))) (q (q (q (w 0x2d9c6d046cb96a6 0x20a2208c5690822 0x2762126c83b049a 0x1e1c41d88051a26) (w 0x1b860cb812c8dbb 0xcda372c4690fe1 0x282c66843378ae6 0x75c650471985ea)) (q (w 0x1c7613d87488e37 0x12ac09482810cbd 0x31c3cf465f8aea 0x207239dc9b71516) (w 0x9cc1b547498992 0x1414284854b0a92 0xfb21b5c5850b16 0x12021f6c925130a))) (q (q (w 0xa0463b448189e6 0xdf40f787388f77 0x149c29484cf09a2 0x1c142a08469190e) (w 0xdf63a687230bc6 0x1d92415c0130fdd 0x1e6a42cc03f1a42 0x21c0618781117a)) (q (w 0xfc588878c90f7 0x1daa44bcc5f0a82 0x10ca3c9c7870f26 0x209c16987e701ca) (w 0x22663c98cd71616 0x1dcc450c03f1621 0x3942e048a38eae 0x1e12072c4c90866))))) (q (q (q (q (w 0x2482219c7691142 0x3943ea88190b6e 0x228c06180c50866 0x1e4c65888990fce) (w 0x1cf444788970b0a 0x226643886550e62 0x22c63b388a10f05 0x23442778be70f8d)) (q (w 0x228c06280c31162 0x223c3c98cb10fce 0x226644c8655112e 0x22de3b688a10f11) (w 0xb402548999132 0x20c040826d04e6 0xa1c50d8629014e 0x201401f81c510e2))) (q (q (w 0x202c3cb88070ec2 0x2022016c8990efa 0x12e3b7878b1142 0x16143c9848d1161) (w 0x195444b8731111e 0x26bc45b804b10e2 0xb6025802d0ae6 0x1dfc0f48c391921)) (q (w 0x14ac0b180bd0186 0xe840d887e717ba 0x2544475888f0e46 0x7142f186550e9a) (w 0x1e1c3aa8541007e 0xf243b987890f1a 0xd947048846814f 0xa1c054888f0106)))) (q (q (q (w 0xf5c01f81c50caa 0x1e5c3b08805079e 0x12c01680a70efa 0x464053ca37005b) (w 0x2a641581150236 0xa34143c9f50579 0x16bc31f87c9040e 0x2aec05e89470186)) (q (w 0x44c3b246298f36 0x21c4a88629007e 0x4c05487ff0f02 0x81c06187c8908f) (w 0x1fc4838255020e 0xfc2b789511136 0x45c45e87650f36 0x4c18288470506))) (q (q (w 0x81c14348478152 0x1d6c14685af0c7e 0x241c084803f0ec6 0xc4c12a42879136) (w 0x358410385b1057a 0x1d52146c56f00fe 0xa1a31fc76f0792 0x2f406280c3051a)) (q (w 0x226c45189070fce 0x211c08a811b0232 0x224c31242878152 0x226c4a8890700fe) (w 0x2a41438761007e 0x2a6423811b022a 0x7c140827b0d29 0x65c36087ba803f))))))) (q (q (q (q (q (q (w 0xb9c6928b050dc2 0xa3620d83f6850f 0x2f444d890710bd 0x16ac4a982870d2b) (w 0x2a441581190236 0x3584310875a850f 0x1f9c45186218186 0x1b0644d89070c4a)) (q (w 0x45408d8119050e 0x21ec08342879056 0x1eee44d890712a2 0x6dc0d885371345) (w 0x58c370828118ee 0x1e4c3f380bd160a 0x22c4483866b0e22 0x1c6444d865510e2))) (q (q (w 0x15745044847898e 0x1c644238d2490bf 0xfc72b484785ce 0x211c3cb87610ffa) (w 0x234400f871910be 0x454054828705ce 0x7e41581190236 0x228c48386210fcd)) (q (w 0x7c36042879136 0x20ac08a811b0232 0x16244338a12803f 0x96c1418c9d0f02) (w 0x2f40bc853f1226 0x81c68f82bd1896 0x1ffc41185a505ce 0x1e0404386288c43)))) (q (q (q (w 0xfc3b281170226 0xc1431087c90f76 0x1ffc054801f0cae 0x7c2b78c130026) (w 0x106c06e46218152 0x5e40cb8aaf0c53 0x81c68f8657857a 0xbc36085a505ce)) (q (w 0x188408a811b0232 0x7e054801f0ade 0x3292054c0871489 0x10645bc46218806) (w 0xa142b4807b00ae 0x20ac00f884f0236 0x213c08d8115050e 0x104203dc82b003e))) (q (q (w 0x71464687630b6e 0x278a208c285036e 0x370220cc8190b6e 0x15c3c9848b0822) (w 0x2b3202bc2850ad2 0x31420c80571a8e 0x241c45184330fce 0x23442f1889b0c36)) (q (w 0x7c427811b022a 0x454143807b1056 0x20ac00f884f0236 0x377c2db8b6680af) (w 0x95428687fd1c92 0x1fc3128bdd04ae 0xfc44d8951120e 0x15a402b87970ec2))))) (q (q (q (q (w 0x46c08a801f050a 0x1b2c0bc40579056 0x32bc0178695160a 0x20ac02b884f0236) (w 0x1b0400f8569050a 0x46c00f884f022a 0x15a421240579056 0x46c08a86c080f7)) (q (w 0x20ac427805700f6 0x7143b4401f803e 0x39a02bc16d12fa 0x222c29b407b8342) (w 0xf8c23340e78992 0x20140738802850f 0x286a208c80b1002 0x2d5c56a441998da))) (q (q (w 0xb442068d38884b 0x1f1c20687908867 0x8ac30d80b48c4b 0x1b2e1b882868d2b) (w 0x226a20cc4191a71 0x32743c080871b06 0x286c66b47bb8ffe 0x21bc02947e78166)) (q (w 0xa040f1819b005a 0x226c483831d04f6 0x7c00987bb0636 0x9ec140831d11a6) (w 0x4b2029c01f0636 0xb84016819b8e36 0x1eec02982e305ca 0xc6a423c01f0026)))) (q (q (q (w 0x1c5c69c485f8506 0x219e4118821104a 0x1e9c437c03f17b9 0x2db443dc7711032) (w 0x224e20687949117 0x226c483888b0fda 0x241c43d88710e7a 0x21bc3d1488b9136)) (q (w 0x205a3b6c76d102a 0x222c40487a51caa 0x294c492887b0eda 0xb0c172889b120e) (w 0x66c00f884710be 0x211c42f82e105c6 0xd7c05a419b803e 0xefc16684670edb))) (q (q (w 0x286c20c83bb1922 0x211e043885a877f 0x217e3c687d51032 0x1d843e28b890ff9) (w 0x1f4442388148ffb 0xdf43e748158f12 0xeec43585851062 0x34e42a0840308c6)) (q (w 0x12fc169885f06fb 0x5546518ca70bd6 0x1cc4212831f15aa 0x226c48388710e7a) (w 0x139c03788150586 0x1ff401682f305ee 0x4c3dd819b0096 0x14c44d8907003e)))))) (q (q (q (q (q (w 0x14c1b9828680a7 0x14e00987bb003e 0x20dc01f80d11319 0x2d741be87d51032) (w 0x237c02c841105a6 0xc046518ca70bd6 0x109456a8a0b02aa 0x1c0c438873d0e62)) (q (w 0x6643f781b714a6 0xa0c18d82c3063e 0x4c0cd8053003e 0x1fec4498d388337) (w 0x1fe459d82c30fda 0xc7c0cc819b0e36 0x14c00f82830636 0x36401640538fee))) (q (q (w 0xa040f1819113fa 0x16dc00f831b063a 0x118a0cdc82b00a6 0xb94016437d87c6) (w 0x652016c82b0336 0x7c016871b039e 0x1fec69c87f8805b 0x16dc0cdc3f70806)) (q (w 0x1fdc141831b0586 0xb6029801f005a 0x119c1e782cd0ed9 0xefc1dd877d0f8a) (w 0x2762166c4191436 0xb34405878d112e 0xc7412d81b70dba 0x21c439887110636)))) (q (q (q (w 0x10741fb404b8096 0x282c0aa8301194e 0x14c18f8ad50332 0x7c016882b0096) (w 0x1bc17b86c0859b 0x20ac02582cd04f6 0xb5a025c01f005a 0xb361618d390806)) (q (w 0xbcc16bca450f4d 0x1e343ea812d010e 0x241c0cc82cd1016 0x2a43d342cd9136) (w 0x2934405878d0faa 0xc7c12d806f0832 0x65416182cd13de 0xb4415889b120e))) (q (q (w 0x1fe400f804b0e36 0x1e8c20e837c8097 0x201c3e88087148a 0x4c02588210f12) (w 0x226c4838053003e 0x329c0cd404b805a 0xb0c0f18a0b02aa 0xa0c18d831f0332)) (q (w 0xbcc06d83f8832b 0x1cf45b684030b02 0x65438d87fb0586 0xc6c016887100a6) (w 0x7c0258283063e 0x35aa016c7f70ff2 0x12e18d831d03a6 0x36dc05340538476))))) (q (q (q (q (w 0xb40ee801f0476 0xb402980130fde 0xddc0534053803e 0xc7c03780e3050e) (w 0x4c3f7805313de 0x2ae2029c02d003e 0x1e8a053cd390806 0x1fec05387d1148a)) (q (w 0x2864180801b00fe 0x664727889b120e 0x4c3f7823b063e 0x14c141831b0586) (w 0xc6c6db801f005a 0xb411d80530506 0x1fba00dc7f9003e 0xb600f80130d96))) (q (q (w 0x66417080a50259 0x4a40af867480a7 0x292c18040a58ad2 0x15a44278750814f) (w 0x2b540538223050a 0x2dcc02981991056 0x7c142831f014a 0xc42ce40a78036)) (q (w 0xa142b482230462 0x19d425085d08063 0x14c05280a70062 0x15a41428b73063e) (w 0x142200dc01f0036 0x1fc41af8cb10afa 0xa1c64b80730fea 0x21c438887eb0ff2)))) (q (q (q (w 0x226c483862a8063 0x1cc06d899480e7 0x328c3e1875f007e 0xbec18f871b02aa) (w 0x6c38e831b05ce 0x6c18d8d53003e 0x344467f4073803e 0x349469a84df0dc2)) (q (w 0x123423f87ca814b 0x1f3c648858b0916 0x18f2053c7c50fa6 0x5b43f941958aba) (w 0x3354097834f0337 0x179c2f280a70062 0x21c4398855d0526 0x6dc3f7812d073a))) (q (q (w 0x294009825b0506 0x1c740398281063a 0xa046a9801b003e 0x4b2039c01b00e6) (w 0x1cc052c9390476 0x1ce00f801b0e3a 0xb9c17c82771945 0x15a41428b73063e)) (q (w 0x7c00d871d00e6 0x7c140831a8037 0x81c2d8804e80e7 0x29e27984f8809f) (w 0x12dc6ce83410cb9 0x9de264816d1396 0x126424b836511c9 0xdac344854b0a92))))))))) (q (q (q (q (q (q (q (q (w 0x32443ad87cd13b2 0x1ddc3e987d50f9e 0x21c439887110f8a 0x125c2a48276850f) (w 0x21dc66b8499091a 0x1c0c43887110166 0xb362f188eb14a6 0x119c3c6835f0d11)) (q (w 0xdae16683bb0792 0x20b426489e11b19 0x5b41a7836b1086 0x294c38188710e22) (w 0x209c1e486bc86d7 0xdae1b588350f0a 0x200440184c90a6d 0x1c441b5880b1012))) (q (q (w 0x22cc62c436b90e2 0xdf62648d8d116a 0x1c441be803f0ee1 0x294c38188710e7a) (w 0x178c47588a908e2 0x2d41b286ae873b 0x152424c8497024a 0xf244ec80b30a96)) (q (w 0x20dc40187690f0a 0x8d41b580a7106a 0x29e43887310e22 0xa1c05387931009) (w 0x2ea4053c89b120e 0x6dc6b5817f03a2 0x96c141804f0fde 0x1cc00f831d0636)))) (q (q (q (w 0x12c009801b0ade 0x3432025c01f00e6 0x26dc3f940738246 0xc4403987c2816b) (w 0x3062039c01b0096 0x1cc0cdc6550336 0x12c18881b70586 0x15bc5d4801b0ade)) (q (w 0x13c3e140738036 0x6c00f8073063e 0x326c1ce82cc850f 0x8d40538823103a) (w 0x207464d8714814f 0xdae1b5881b1046 0x152434a835f0039 0x200c3c289d90a96))) (q (q (w 0x1cf4398871106fa 0x11c4529870310e2 0x28943d3436b86d6 0xe764058b1b0f1a) (w 0x8d4053836b11dd 0x96c2b785210026 0xbdc1ce819f02fe 0x13c14382811ad6)) (q (w 0x1cc18f82830036 0x29e00f804b0586 0x29c4be8c2d0559 0xa041618d6b05ee) (w 0x13c1438a5311ae 0x12c00f8073063e 0x22cc5dc40a78036 0x13244db816d055a))))) (q (q (q (q (w 0x21c439e87f302ff 0x2ee21b5ca5311ae 0x27644db82ad0432 0x202c41b8b1b0f1a) (w 0x6fc0dd87f906d6 0x96c1618521046a 0x235c43887310506 0x7c18f804f14a6)) (q (w 0x29c3fa801b0096 0x15bc5d48073050e 0x15bc0cd404f8036 0xc7c0db82c30036) (w 0x15bc2dd804b003e 0x12e143801b009e 0x12c141802d009d 0xb0c05a87c2805b))) (q (q (w 0x1cec408404b85ce 0x7a4025404f936e 0x6c18f815514f2 0x7c01682810636) (w 0x1fbc0db80308097 0xc6c1418013063a 0x6c2d289e3003e 0x1c740258d51005a)) (q (w 0x6c532802d003e 0x7c016871d014a 0x207c030881a8037 0x1f2200fc8251042) (w 0x2dfa016c7c50786 0x1f9c67340038006 0x2a43d040318166 0xc456f404b8f0e)))) (q (q (q (w 0x2204089879c8063 0x2712039c87d14aa 0x1f3a052cadd0c42 0x206a025c8050096) (w 0x202a039c82f00e6 0x20ba053c8250786 0x1f453940b59252 0x1f62b782070b62)) (q (w 0x208c41280e71039 0x236a073c81f1036 0xfc46d419b8b9a 0x1daa143c76f0433) (w 0x8643b3436b8432 0x5de10c8176873b 0x21c43888287073a 0xefe00980e70236))) (q (q (w 0xdaa208c1b7062e 0x5da1b5c1b707d2 0x1c440db812d0e36 0xb8416182d310e2) (w 0x21c439e831b05c6 0x6c2ba84110ff2 0x17c42db8c6282ef 0x104401883bb13da)) (q (w 0x4c073801b0aea 0x5dc3fc825b036e 0xeec01887f881cf 0xb9418d825b075e) (w 0x6c2ba841101ce 0x209414c881c81cf 0x1da20bbc821103e 0x7143b88c5f1846)))))) (q (q (q (q (q (w 0xfc6d588f08533 0xa64126876b03d2 0xefc00981770236 0x2614438873d0aea) (w 0x7143b7417794a6 0x5dc411883b0236 0x15d41df83190586 0x214c44241778026)) (q (w 0x207c126c8250a82 0x39408342999042 0x209c3b3879d007e 0x396673848d0af6) (w 0x39428282750b0d 0x21c439e87310e22 0x302a072c89b120e 0xd9453b84770022))) (q (q (w 0x11a41eb83cf0a12 0x20bc3c68cd70ee2 0x1c440728841106e 0x463a686f710e2) (w 0x3963b5803f01f1 0x7143b38c5f1a29 0x1cc41dd80e50022 0x45408d88710062)) (q (w 0x4c2ba839f0532 0x1aec19e401184b6 0xd940b7813b0182 0x6cc0838bdd146a) (w 0x23ac48386890362 0x226c0e2803f0e06 0x1e943b78a530bc6 0x20d408a811b08d2)))) (q (q (q (w 0x208c421883b105a 0x6c0bb8011107e 0x1ba008c01301ce 0x27bc18e831f05c6) (w 0x208a008c0e70022 0xc6410881f049a 0x6c2ba8c090021 0x20a40e287668023)) (q (w 0x15d4339801080df 0x12343f840118036 0x3063fa8d0f0b0e 0x7a072c177063d) (w 0xf6c3fc82070026 0xa0c67c86810776 0x1742008c01b0022 0x7fa073cca302aa))) (q (q (w 0x104418d80e70252 0x1ca072c57501ca 0x39400d407390aa 0x1cc406040e58022) (w 0x39407cc25b10e2 0x189202cc01100b2 0x17042e2853f0496 0x3940898a2c81cb)) (q (w 0xc7c18c82c302fe 0x14dc45a81b70376 0xb5a072c5210992 0xc6c12b811500fe) (w 0x30640d782c3025e 0x1dc20b7c88f0cd6 0x6dc0e2831f0236 0x2c6c412816f02ef))))) (q (q (q (q (w 0x3943f9416f8faa 0x15d411a801302de 0x1cf438886550c3e 0x164008801b10e2) (w 0xdf41678c1881cb 0x14842ba81b702da 0x206c08a879c82df 0x92c4078409081a)) (q (w 0xb0c4e285c10a7e 0x1cf40b7831f0632 0x1954438861b0e0a 0x1f2c413822b0992) (w 0x4400d80e5105e 0x14fc12540e580b2 0x5fe0b68c1882df 0x2092072c0e50fe9))) (q (q (w 0xeec1af84670e92 0x123435e85370a12 0x9da0ffc8710e22 0xdf41eb83cf0242) (w 0x1f2c4138783059a 0x1cf438181ff105e 0x21c4529866b0e22 0x4411a80130caa)) (q (w 0xa0c12d80590a42 0x4860728317036e 0x1e6a0ffc0110f85 0xdb43aa424d98a2) (w 0x124452427587aa 0x9d440687650093 0x2ed412642758226 0x1d5a126c2750e2e)))) (q (q (q (w 0x45416887990092 0x132412680a50236 0x1fba024c3bb15ba 0x119c16189c5088e) (w 0x14fc1258049063a 0xeec1af85050b0e 0x186c44787310e7a 0x195443886bd15ba)) (q (w 0x6c26481ff0456 0x394141825b00b2 0x1fec3f9848d0242 0x16608a80728093) (w 0x1263fa80490fe1 0x1fe2039c473069d 0x28b410c40498092 0x1f2408d80a58eb6))) (q (q (w 0x4400d85750026 0x6640aa838281cb 0x48618d831f0962 0x4400d857501ca) (w 0xb44606886681cb 0x6c2ba80130f36 0x39a072c0e50092 0x49c18041ff9416)) (q (w 0xc6466989fb0252 0x46c126c57503fe 0x396008801b01ca 0x4400d85750241) (w 0x6c2ba8ba901ca 0x46c41240e58092 0x47a090c24d0026 0x223c090831b19a6))))))) (q (q (q (q (q (q (w 0x1f543d385750caa 0x6c2ba80e51752 0x39607c80490022 0x39208fc6fb0ee1) (w 0x12400d85751752 0x486569873481cb 0x9cc13683d7079e 0x20843c0801f0a82)) (q (w 0x123439e80130062 0x8ac02c88710c36 0x39a00fc115021e 0xc618d831f05e6) (w 0x15d400880e5003e 0x7e3fa80f90036 0x45402cc0131049 0x96c06040318062))) (q (q (w 0x7c43887310062 0x394008801b0aea 0x12400d85751752 0x13cc34840118ff2) (w 0x4600d8011003f 0x1e6c3e482d110cd 0x7c00d4031904a 0x100c46e87168093)) (q (w 0x1f2440e80c3132e 0x30c15540c18f36 0x1fb207cc2d101cb 0x1e543fb87c30866) (w 0x2094060881e849b 0x15042348d328183 0x208440e8a5303d2 0x4c1418cf91036)))) (q (q (q (w 0x15d40a28059023a 0xd5a136c0110036 0x4a40ec89b51706 0x15d46798c1b0072) (w 0x4640088c170036 0x12ac1ab403984da 0x2cf450d427399e6 0xc5c13942758aea)) (q (w 0x9b408c80390502 0x96c13a40398022 0xfc4a8807f0d86 0x26d400987651042) (w 0xe408a82e500b2 0xe6008801b0aea 0x1fc0ac88590211 0x9b612a89fb04a6))) (q (q (w 0x7a4136828104e5 0x11a448389850a52 0x207444d8a530a82 0x164009881b1042) (w 0x46c0ee8113022e 0x6c2ba81450072 0x393c18d40398022 0x8ec139cad91ad6)) (q (w 0x1ce201cc0110072 0x286c2c38781079e 0x7bc136825b0506 0x14a425c834503d2) (w 0x11a40b68c8709a2 0x206c410881d0a82 0x1cc400987c900b2 0x1c0c44d890710e2))))) (q (q (q (q (w 0x66a136ca53130a 0x26142a0852908d2 0x3e43e8419b94a6 0x6dc1ce819b0f46) (w 0x17440f482230632 0x195430f899113f6 0x9d61b883568337 0x1cc42a085870916)) (q (w 0x2504419427790e2 0xc5c13b87a30fa2 0x195430f819b04b6 0x15d4136811b022a) (w 0x1f5408f87a68337 0x9b408a811b0336 0x47e2ba889b120e 0x44c0cdcb890ec9))) (q (q (w 0x203432a8031111e 0x29fc52d426d8f92 0x2cac2d9889b120e 0x9b408d811f0aea) (w 0x4408f8b2b0b66 0xe4009801b0aea 0x9b613d8bd6823f 0x1f0c3ca89410fe5)) (q (w 0x93213bc6550c3e 0x15d413b8b2b0b66 0x93601c801b0022 0xfc32f8d210ee1) (w 0x1f543d380c3020e 0x4444d8907049a 0x1742126c01b0072 0xe46b5831b05e6)))) (q (q (q (w 0x934071801b0aea 0x1fe4008811f0476 0x251c6bb8aba8073 0x15d456685b7146e) (w 0x6c00880390026 0xfc6bb8950823f 0x47c08a81130eca 0x47e00d85750026)) (q (w 0x1f240188bf71739 0x1643cd82d10186 0x2792018c0130f92 0xc6018824d89d6) (w 0x47c0088039159a 0x47c08a87ee823f 0x233c139411f8026 0xe408f8acd0062))) (q (q (w 0x9b409640318022 0x233c01880e381c6 0xc60088039023e 0x7a40638c9f1019) (w 0xb440b689b7173a 0x1f2402c879b103a 0xa0401040398026 0x21bc3ad40218252)) (q (w 0xd5a08fc7c70f22 0x1a0c136c371062e 0x187c39f84ab023e 0x15d444d8655120e) (w 0x44010811b0036 0x9de2d78a8484e7 0x15d42dd803904e6 0xc4008807d0036)))))) (q (q (q (q (q (w 0x2e240c5880c84e7 0x226c4a8890700fe 0x44c3e48765007e 0x1f40098273022a) (w 0x1d5a139c01b0062 0x18ac01f80ff12ae 0x21ec39f8a5b023e 0x226c32a89070c3e)) (q (w 0x31e40d08970823f 0x2bcc0ee8377063e 0x9de2ba82768533 0x9dc01c8299023d) (w 0x15d42dd82730476 0x6c018801100fa 0x44139823b01c6 0x241c44a819a8073))) (q (q (w 0x20744068bdb0d1e 0x4c3e480590f36 0x196c000813c80b3 0x8540a3864d115a) (w 0x153c15681b5030e 0x162000c16d1152 0x1662ba85bb146e 0x191c46b88eb0001)) (q (w 0x34401f8b890c86 0x1f2440e880d0eca 0x8d402c81150226 0x11c42ba85bb0a42) (w 0x336402c40018026 0x336400080e309d6 0xe42758123006e 0x6c2ba80310b76)))) (q (q (q (w 0x9241dc40018022 0x2d4c3708cff0023 0x34a46928d35024e 0x15d417385ab12a6) (w 0x6c2ba8caf09e2 0x752018ca170002 0x4b44a9803989d2 0xb9c4da85ab0c92)) (q (w 0x1642b78a1480b3 0xc600085ab0062 0x20740f480c31bc5 0x46c4fd879b0f92) (w 0x39c0ff81290dfe 0x161a02cc013062e 0x12342a783ef0a4a 0x1fe43fb87ed1a8a))) (q (q (w 0x1f0c3fa87f30fe2 0x38e022835c80fb 0x100c20d842100f9 0x187c43087ef032a) (w 0x226c32a874d0db2 0x1c74073825b0622 0x15d4009800100b2 0x302a02cc0310036)) (q (w 0xf3c1eb80830996 0x1af45228c8714ee 0x1dec3fb879508d2 0x1fd43f987f10ff2) (w 0x1c0c44d89070f86 0x1f63a686f714a6 0x96c14187ef022a 0x6c1cf80130632))))) (q (q (q (q (w 0x333a073c0590062 0x208440d881d10a6 0x21e45ce411f903e 0x862091c17f02da) (w 0x48c4188769038a 0x1bdc08f811b014a 0x12c432a874d025e 0x39c161831305f6)) (q (w 0x6c2ba80130002 0xa0c03e40e78062 0xc7418f82fb04b6 0xe7c000805901ce) (w 0x460980310036 0x298a02cc01b0aea 0x13340f4860f12f6 0x161c29b82530436))) (q (q (w 0x186c09781330276 0x178c0bf834f10c2 0x214c0b686550e9a 0x207c40d8823103a) (w 0x32c203ec5750f92 0xdac143839d14de 0x1694149853f0aea 0x6c18c81b700b2)) (q (w 0x2ad44fd40e78002 0x1f408d80e6823f 0xc640db82930a7e 0x1694018801b0026) (w 0x153a03ec00100b2 0x92c29a880d03d2 0x187c43085870a7e 0x207442986550e9a)))) (q (q (q (w 0x39e3e4881f1046 0x4ee2d285750a65 0x185a008c5750021 0x2e741578069042a) (w 0x327c6a2862b0216 0x1d743a0816d0022 0x1d34483861f10c2 0x148411a889b0caa)) (q (w 0xa3209ec53f04b6 0x4f409d417f8b4a 0x1f412d80e7022a 0xc400d85750026) (w 0x2ea400080590b4a 0x1f602c801b0aea 0x1f2440e888d0f35 0x241c091873e81cf))) (q (q (w 0x5fc052889b0caa 0x15d400980e70236 0xbec1898ba90036 0x6c2ba807d0586) (w 0x1f600080590062 0x7a40bf804f0f85 0xb0c17d811f01ce 0x15d4009831b063e)) (q (w 0xc600080310036 0x16942ba80110a79 0x1f402c801b0062 0x15d402c8ba90002) (w 0xbd466840118036 0xb601687d28063 0x216c40684ed123d 0x42027c57500fe)))))))) (q (q (q (q (q (w 0x124008c82b13ce 0x16617c88e08093 0x119418e85130bb9 0xee203ec42105f6) (w 0x1f2432a888f009e 0x13ac657801b0026 0x400885730092 0x60088049049a)) (q (w 0x1fd43bd827110c5 0x1dea008c7f10fae 0x1dea00dc7d704e2 0x46000801107aa) (w 0x1fdc3f880610ff5 0x2f0c3a340498fea 0x28746cc8d951546 0x18657a87d8809f))) (q (q (w 0xf0c3f5809b1285 0xeec6208060814b 0x29400840618786 0x29602f80498092) (w 0x1f840b185ad1a15 0x6fc26384c9035e 0x186c47588b50266 0x1f7c3f4822b03be)) (q (w 0x16f463a87ca81cf 0x287438880b51bf6 0x39c290887105fa 0x12411a80010146) (w 0x3dc3fa80a50022 0x4600880490ade 0x3332024c0010fad 0x31d41b0826f04d6)))) (q (q (q (w 0x1a6c38888ab0892 0x2960e1887105fa 0xf2c49485431961 0x70c1918367014a) (w 0xf943f540a58b72 0x1fc2073c3c3016b 0x1fd40248011014a 0x12620f83fa8023)) (q (w 0x1fe2052c2c70c29 0xc9435340f78022 0x2e4c1d28093011a 0xe1c1a48b988127) (w 0xb541f6874b0a52 0x294c31680a719da 0x21c439e874d0e46 0x1843bc4123900e))) (q (q (w 0x1fa436f806187aa 0x4ee36f87fa8267 0x102423481230c39 0x29c40088071006) (w 0x4ec1e183cb07a2 0x111400082350266 0x4ce1c08de88247 0x1fcc3fb81e90fe2)) (q (w 0xa7409186390fd6 0x1d34391844507ca 0x10240d6861c8247 0xf2c1e880a719da) (w 0x1cf4222813b0786 0x12bc27481d510e2 0xf9407b84f50246 0x2ffc02f4123888a))))) (q (q (q (w 0xb040c9817900bf 0x15bc2d88207057a 0x13a091c0f70246 0x2ef42c2826f0926) (w 0x1d3443085411436 0x1fb209ec8710d36 0x9bc0e541238246 0x16e02d899282ff)) (q (w 0xd7c5e58a31117d 0x287407e88610806 0x29fc71040fd8e9a 0x6562f58352830f) (w 0x113c1af87c3030e 0x39c09188710dc6 0x16c4174187888a 0x1b7c483852103ca))) (q (w 0x61c07b87eb1136 0x39c22283e50246 0x62439c405b888a 0x2c3c5de85850b82) (w 0x1a6c20785410596 0xd1c438873d0e62 0x91c87d143a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9150584965792367902814),(1,17531416866987303042629638),(7,846849518089057878094811643976),(8,5030631862445897054109883159027806),(9,869295341987176542),(12,15034212505),(13,105563317805113),(14,62870636630567371377090700),(15,136355549864151),(16,76171218835662160956563612),(22,9150593984536695742522),(23,139104731619553),(24,1139516820879220912),(25,297140974715045566830726447156),(26,544997683627565111),(27,76171219038350535688724649),(28,139104396075195),(30,1139543209829400749),(36,9335178523264364552346),(37,708174245916458613843268862046),(38,37782510950181813489213480),(39,2596457943597154669230941817700392),(41,76171513983568989845381297),(43,72544183090852946040463403),(44,1139516820207960209),(45,337598327793684501268851276012709481267291),(46,16510541974),(47,614092617389658032584764383415),(48,67102467362561482436583488),(49,8892402627795620307104),(54,16912490593),(55,1080990364070625329),(57,38689500507848806349799466),(61,72844754293769922965373080),(62,626473226376217991893348515997),(73,6936868841791104481315904727646218),(76,25993897478173524536410118),(82,15089729419809256800296),(83,9298167937122211668057),(84,10551960996359551819801),(88,37478951172067865624117276),(89,4722911475605470642232),(90,1117015867789860950),(91,4722803383716654276633),(93,3911128619624664481798),(95,1080987064529297504),(96,5111768931523496903680929656176736),(103,1558304301049856011),(105,1824007880823758854),(106,471003302292031396619141248257605373231130),(107,122605210910735),(113,15973728400),(114,1414163272303001629),(115,74961665957351761422065753),(116,15503908879),(117,15033958529),(120,1139547610694869214),(121,139104932995265),(122,75264709168096399968370840),(123,614090803521227667738022649950),(124,1414199006430904349),(125,1179663),(126,626470506329580442429489397848),(129,38689205310393581171818510),(133,10552519480648845975574),(134,14361747479),(143,9076834013346746745009),(144,4237642504136466491769222900821201007961079848),(145,21270183533375360350106033516232319035),(146,222104838832168),(153,111829881547431942942285874),(154,13208413748962376736809),(157,138544975405144),(158,2596457950851484417737552919461953),(162,1108018015256690875),(168,132506721845393),(174,544987236320862256),(181,2176950011520534855686),(183,133605361377397),(185,32038674276311596202786826),(187,76170628539850698779402289),(191,11806492734451232350225),(197,133605361377430),(199,626472015937594205542758580374),(202,16577708240),(209,2029367051181713702926),(210,4722830405312002261006),(214,63140926257732844179407098236942032968),(231,106115557187752),(234,1139543212849717435),(237,136905372278929),(240,4612208486017445404701),(243,6288294768480509702892160167493654),(277,233104854622302),(279,921139219441970303187357696050),(285,1085473625350676640),(296,1121502422369714342),(307,1396182408629731369),(310,8892375602349565485217),(314,132506722246832),(328,837769592356388891),(329,76473782561672416254722225),(344,12685041835),(345,15772377230),(346,423364756070678542),(366,9335178534260957520045),(374,9224353924940186337436),(376,563001636575256635),(382,62128715735100),(383,1117012566838542363),(385,75264709114053204439924888),(388,11806479192865622130736),(411,1139539913844965559),(412,1085498367718178993),(421,279803768429039432424491483185),(423,576512432571498534),(424,9298276025712023183453),(426,1704078),(444,1080994767486828688),(445,132506923557050),(450,76473782543654718270832812),(453,7121285486749087531176),(454,56831352556529929865878990329846833225),(461,139104933036275),(466,12618090910408166268998),(473,76473413581743947922235564),(483,1824024375511933004),(486,1080994214576455824),(489,16779141306),(498,1117015867790123191),(504,4722803383716654194714),(522,38689869402176441069002778),(532,1117021362931564587),(534,576523980732325917),(535,871584749912737490003192111121),(536,1139547611231649980),(539,391843957598208014),(548,175929444278328),(565,61479310120983581885907971940762877992),(576,135255501365414),(583,13577312604388663763017),(586,157236001693710),(589,139103993290938),(590,9150422813660022513722),(591,891425031574052344718489354278),(600,74357866981713966171349158),(608,1126030764498362541),(619,33853944816841031007174696),(620,2515318405289453831147565816905772),(640,9335178530960946200733),(646,623997044508990752146509455510),(649,130307833077937),(659,4722888963654916227154),(664,138005152481459),(679,1414189112973811762),(680,1013416031648391321),(688,76473708680091388760924314),(703,316950433453469274220672852028),(704,103915929870504),(735,1135026965348057115),(740,20602568719),(744,609139647826833824919875649704),(745,134706416558269),(753,28455207006),(771,213856219643910),(772,128655813968043),(773,216055242899462),(774,218254266155014),(775,213308745809960),(776,222652312666118),(777,37783212016547851070570576),(778,224853617901608),(780,3449143),(781,3481969),(782,576514084926357584),(783,3547451),(787,137455128633530),(788,1139534415615197339),(789,10552519480648845975566),(792,9187568552321285021865),(793,981902378725490711),(794,3449113),(795,3514649),(797,9298275989428407902297),(799,9150269686874108518416),(800,10589007612394074726480),(804,76473782579687914745594029),(805,76473745663680668939780263),(806,216057524879400),(807,663567),(808,220455571390504),(809,316947410253454002462005059606),(810,28992077918),(811,42041906548522824982390168636171313308),(812,767598389157479723068165505046),(816,3383599),(819,20335034462),(821,3547439),(822,3186995),(827,297140370178357800864439533623),(828,1053921481601671183),(831,3547447),(832,999917878961954969),(835,3383611),(836,4612194984015461744688),(844,157236001693722),(846,4612208486566060326968),(847,1121528813870096557),(848,98967926169768),(849,3547457),(850,3187043),(851,3099395317538511470598),(852,3187015),(853,218258695880776),(854,3285329),(855,222656742391880),(856,224306009833544),(857,3318099),(859,13208386729564038815799),(862,38690090848697360352739384),(863,1085473625149415596),(867,3383639),(870,2941271),(871,3514711),(873,86441406214258966426402826),(874,135255031472278),(876,3514715),(879,68725987041368),(880,130304208887976),(882,126451555590243),(883,4243161012903637884942),(884,981886983817609243),(885,2332704912893443004169322554957849),(887,68725987041360),(888,222109000056931),(890,2941243),(891,3449191),(892,3481959),(895,1139516820946133137),(897,3416427),(898,3481963),(901,8633945489401927565418),(903,137453853433883),(905,5050929123097377566679299564994608),(908,9335133471322756522128),(909,869295344739156113),(910,1139516820879220896),(911,11879587985),(912,35063091961341453757923366),(913,3449203),(914,14966522007),(915,38690090862204860699959352),(919,309521584107542002496432750657),(921,316949224343182218854402818104),(924,36573880323514957748928556),(930,16175055056),(931,576512433712496688),(933,4722929496601989464156),(934,28186771550),(935,1121520015226929305),(937,316949224343168704206558650393),(942,7626800101776549144912080545464376),(983,10552222236475899723791),(1058,1008885488952279089),(1060,166029477363729),(1061,3383583),(1062,2629919),(1063,1121520015226888345),(1064,2941231),(1065,9150621011627119288416),(1066,9150621011629736509529),(1067,8486340029205837258813),(1069,157236270161942),(1070,86447346669393527331102742),(1072,3449209),(1074,1008908577555570715),(1076,1585337444088873040),(1078,1035947773545725979),(1080,27717009502),(1081,38690090808156164995727385),(1082,75264709168105197135134887),(1084,8855274910682846732315),(1086,576514084926324816),(1087,15704997931),(1089,38689869460746878073749542),(1091,1117027963626176743),(1092,3023135),(1095,3547423),(1096,1360143716006101034),(1101,28723642462),(1102,423361457267326990),(1103,8855139778499468304443),(1106,157236270161934),(1107,8855198355534348337206),(1108,1360145915297792014),(1111,11437526296992653131814),(1114,1657391190910009385),(1116,102266998014131),(1117,1139548161054187691),(1120,1085473625149415592),(1121,1139548160853393643),(1122,132504104632497),(1123,106115288629401),(1124,132506252411040),(1125,3514721),(1126,131951059927055),(1129,869293696008650897),(1130,86322065391674),(1131,3416379),(1132,2580767),(1137,36574286156395327020269648),(1138,3099395317540793450536),(1139,9335178522163108225184),(1140,133605562712279),(1141,3481903),(1142,391843407372566542),(1144,968375087236792470),(1146,1292563883072208918),(1147,3449175),(1148,9335174031210951671976),(1149,396364600662237198),(1150,3088727),(1151,2547999),(1152,623997044472097268397136863376),(1153,1878059874592972850),(1154,3416445),(1155,3514655),(1156,9187586568370538348697),(1158,9150593972441799458873),(1159,213310893555784),(1161,9224241334399545000109),(1162,9187573042176412975271),(1163,9335178507319298637978),(1166,18136064257745605194104854),(1167,1139545961628680411),(1168,137455464145121),(1170,3416411),(1171,2842967),(1173,1139547611231748312),(1175,138555109933185),(1176,136355549806721),(1177,4243161012903637884945),(1178,1117015865105063990),(1181,9187586561774139924664),(1182,1117019163639873575),(1183,1753183),(1186,8634085096041432768608),(1188,1117019166458519654),(1189,423364755802210318),(1192,70375052591118),(1193,9224425985283003441333),(1195,11585118287070851473434),(1196,1116994424628682904),(1198,135804183306390),(1199,138554572284001),(1200,9224425982534224330924),(1201,76171219038350535755694252),(1202,1035947773277192231),(1203,1835103),(1204,1126033513680527582),(1205,1670866251771428886),(1206,1126003273486385203),(1207,1126003273485410347),(1210,130856783036497),(1212,1126002723596443802),(1213,213858971246598),(1214,1080992565912535083),(1216,1918659564040838266886),(1217,3947837442596651810822),(1218,3416435),(1219,1360145915297710094),(1221,9335169529810549293227),(1225,10552672637127211581454),(1227,37783101309053561691414554),(1229,16980517099),(1230,1139533315969605789),(1231,13023977843318680387640),(1232,15973728337),(1235,136352327213111),(1236,123154966773775),(1242,1085473625686335657),(1243,4722848419710847377458),(1244,1085498367650955373),(1245,37480832969660159670714408),(1246,132506252443864),(1247,130857387212905),(1248,9335178535359059861691),(1249,869297543963713689),(1250,14020088508102268911676),(1252,133605562736794),(1253,13577366650333239574576),(1254,15503966350),(1255,15503966416),(1257,2029367054480517152790),(1258,864793390217691179),(1259,76171514222288910711308504),(1261,8634112159971199967296),(1262,1121531561641844793),(1265,137454457438391),(1266,132507124900062),(1267,16175079646),(1268,130857723322555),(1269,1108011964452716694),(1272,869296994879168672),(1273,17833685210871661313736710),(1275,995415377369866427),(1276,74960522106096258303393944),(1277,9076834013346746745000),(1278,9224241334398806737050),(1280,106115221528736),(1281,139104933011634),(1282,1292563883072307222),(1283,15772377296),(1285,131953543487632),(1286,100065222246415),(1287,1139532766213791901),(1289,157236001456153),(1291,16308986039),(1292,1085473625417654417),(1293,4612231017210527285304),(1294,576514084926357592),(1295,4722789871818260496410),(1296,3947873480190435049486),(1297,1292566082363932698),(1299,9187586557925647900822),(1300,1085498363892015185),(1301,3468240117676453838862),(1302,1080966174814453809),(1307,1974497),(1308,710644987285523768764405342222),(1310,1121530463808970936),(1311,9298244511517399384272),(1312,1126034609567867050),(1313,137453853433949),(1314,1288081174434127894),(1315,1094505566234435767),(1316,9261351020068693541037),(1318,106114483200145),(1320,15436488871),(1321,27918336094),(1323,569508638730345775145205293104),(1324,869297544769020057),(1326,15200693646216236204092),(1327,75264709168105747360973009),(1329,4722789853673566847002),(1331,4722789852024635015190),(1332,38690090763120168722120729),(1334,13872496542763753201720),(1335,135254830145625),(1338,224855966539786),(1344,1558296054712582203),(1346,1135044561695850739),(1347,8302039255196167012536),(1348,1396163716999209010),(1349,4722789854223926706202),(1350,1121528814205984976),(1351,1441214007528054809),(1352,1121530462130938039),(1353,133605361377434),(1354,15503909072),(1355,15503909014),(1357,16779018459),(1359,15973753040),(1360,1842129483595890698),(1361,1842040971433844776),(1363,137455262818529),(1365,264944558653512676857186967592),(1366,1288079527045734425),(1367,1139540462862344379),(1372,1085491220154384544),(1373,70375052623894),(1374,1950129011758170168),(1376,576512433712496696),(1377,940873120095320660024565923891),(1378,138554573152475),(1380,136902151184556),(1381,544983389170769934),(1382,1126032413497737399),(1383,130856783577103),(1384,15772401806),(1386,8855306451275012636816),(1388,1085473625619144864),(1389,8892380097153099825312),(1392,137455464177889),(1393,3763460089243790032902),(1397,1126003273485410331),(1398,3039579),(1400,114852675792886373922201692),(1401,1085473625686147217),(1404,36572404376805883791949839),(1405,1630361895557636173),(1406,36271648864101102483046444),(1407,15503909046),(1410,1139516821147566234),(1411,9224462010781151871130),(1414,1855553419583356976),(1415,563001634830377008),(1417,15704924331),(1418,1135039063466533051),(1420,1108007568621101079),(1421,1135035761441079339),(1422,1121502422705299632),(1424,9076888081831243997334),(1426,130304812941480),(1430,1121502421899804825),(1431,9187586561773535764633),(1432,11806492736650255753272),(1433,1139547610493149365),(1434,1139547609687875765),(1435,75566792796825545340256426),(1439,9335178530961013186717),(1440,1121523315305275561),(1441,134706416238771),(1442,1108016365989249211),(1444,9335178535360200933549),(1445,1288081174165667865),(1446,9187586568370605449369),(1447,14314966166514163875880),(1448,9335178535360469106861),(1449,869297544769175725),(1455,137454927306938),(1456,136905372803239),(1458,15973728271),(1463,1842034374364004401),(1465,1121502422705299616),(1467,614088989689614236998236381232),(1469,103916332564659),(1474,16712081639),(1475,129207314808974),(1476,157236270161937),(1479,12215263399),(1480,316949224232501754411876884536),(1481,12618090910408166268950),(1485,3468240117676453863438),(1486,4722789854223926640666),(1487,1950089428668301334),(1491,76171514222288910174060724),(1492,135256239595742),(1493,1126033513479200990),(1494,133606435250398),(1495,104575551798932480008347677),(1496,1121523865061097655),(1500,34456378341592113233592347),(1501,224854087524358),(1502,1441220608355999797),(1503,213309618290737),(1505,222105711312945),(1507,9335178535359059763379),(1508,3911052058430999224326),(1510,1139546510109139101),(1514,106115020071065),(1521,1896072624640639014),(1522,15200693639618360901680),(1524,1126035163081818294),(1525,114852675792886373519163437),(1527,18438037404183536125165574),(1528,135255904018614),(1530,1053965470590042155),(1533,1094495120404201654),(1534,1139544312361238743),(1536,3800263490556664102922),(1539,111829918476942290041921591),(1540,135255702618299),(1542,16510705883),(1543,1878064824006098994),(1544,235851351547921),(1545,139104731619550),(1546,11437499272096421175334),(1547,1085473625619234989),(1549,137455464227038),(1550,1035951071812124711),(1551,11585118260682304167978),(1552,13651113095329869389874),(1554,13651113095330943262770),(1555,1139548161390330099),(1556,16980582643),(1558,1080966175620202523),(1561,137455665578227),(1562,4612109392530448465962),(1563,1139516821147066461),(1566,6936818044912748806298),(1567,76473782579687914410049716),(1570,1126002723596443818),(1571,9335169527061300076717),(1572,626473226671194738295756398762),(1573,1139544862184259755),(1581,75566792796825545541599386),(1584,16846086294),(1585,76170628670473785845219484),(1586,1139547611231781052),(1587,8486321992267675230262),(1588,1121502421899878560),(1589,76473782561672416254722220),(1591,9076798002144061341848),(1592,5111783788617652277633343510970535),(1594,13577348635934797389889),(1595,1139516821147680944),(1599,9335174003719671251113),(1600,1121523865061089449),(1601,9335178535360469491900),(1603,1630362445917470779),(1607,16040927400),(1610,9150404799260976144438),(1612,1121523865061171383),(1614,1117015867252736089),(1617,74357866968202067710476454),(1620,76171514199768713148104873),(1621,1121502422637977753),(1623,1139545961628680379),(1624,4464634545523806421080),(1625,1067475719784079514),(1626,15503909006),(1629,15503917271),(1630,136905506644149),(1631,15503909030),(1632,16510673078),(1633,136905171468519),(1634,436900847076180033),(1636,74960522101592658407694488),(1637,1126021967331410013),(1639,13208386729564038815782),(1640,869298094457921712),(1642,74962477695186041887326374),(1643,9298276032309361516649),(1647,9187586561771723751605),(1656,8265136729060617158800),(1658,9187564022332975931565),(1660,968375087236792473),(1662,1094478076094857386),(1663,1139516821147631786),(1665,8781708645409131815095),(1668,1013416031648415889),(1672,842273747646120104),(1675,16779010202),(1677,75564763632450092364177562),(1678,7121285486199533084817),(1680,132506721984657),(1681,1139544861982556347),(1682,76473708765686720051503284),(1683,76473561182725831608721580),(1684,5132063721132225743661129644015788),(1685,42041866010943438212262158025358778540),(1686,1121520016837755031),(1687,136904298930327),(1688,1135041808822624435),(1691,8523238036351483216022),(1692,4612231017210527318076),(1696,1013416030842986649),(1697,616567288136508743590943850657),(1698,119857236893723),(1699,138005421367527),(1701,1139513522210095258),(1706,123159933321309),(1707,15385638485552504725554),(1710,1139544861982597307),(1711,837755298705260571),(1712,963872585039691799),(1713,117659959230487),(1714,1053944579600334891),(1716,1396163716999208998),(1718,481935191867523089),(1719,747734221765796387574675292166),(1721,10551960980966120595481),(1722,1441222257086570556),(1723,135254830145559),(1724,11437247068317056942099),(1726,123160268374102),(1727,123160268374106),(1728,27179237391),(1733,91282533493058972573630478),(1734,13356005721448725102651),(1738,1824026575072108616),(1739,15839617247),(1740,1837537373954220104),(1741,1094475326778867880),(1743,747746613329252432615513079848),(1745,1914089222441812010),(1747,309521583996843517607345029160),(1748,9187586568371209437337),(1751,4612194984015730294826),(1756,28411970635968100255842318),(1758,213858702778378),(1759,93702893101279751723859995),(1761,2176950012070290743302),(1762,38690238337057365235744810),(1763,1121502422705283232),(1764,9187347846801076322464),(1765,1360119526280503334),(1769,75264672189038760520261792),(1770,139103120883931),(1771,37782510950181813489139761),(1773,1414189110893436978),(1774,117657408552975),(1775,5111783788617652277633343510962343),(1778,1139548160517415093),(1786,13429788193594314154028),(1788,1107989424464371878),(1789,563012082137047099),(1790,292762566369886223),(1798,122607761047606),(1801,166037463318542),(1808,576512435457318934),(1810,38689205319407381858934843),(1819,137455463710834),(1822,391843957598208026),(1823,8228117154419229171866),(1831,869298644482097320),(1836,1585381974309797953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577346 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ef469c83d11bad 0x1a6c165813d161e 0x16c3f6413d90e2 0x13c359838c80b7) (w 0x103c5de81bd1786 0xf0c43e8a1d161e 0x226c36788710d36 0x321c1838072809f)) (q (w 0x14fc26387270b0a 0xf0c16185db0bba 0x294c38188710e62 0x6e45dc407382da) (w 0x26dc156826b04de 0x5b40398ac10e8e 0x20642d280fd1022 0x287430f8403009e))) (q (q (w 0xf0c29087c70caa 0x203c3ed82350fd6 0x16c2db840081fb 0x1846658a1c830f) (w 0x122c4dc84b48337 0x1614234816d06be 0x16cc03087e110fa 0x1cc4381819b0bce)) (q (w 0x1fa4438854114a6 0x1863ef87c10fca 0x16a09ec13d0f11 0x100c1fc419b8802) (w 0x18ea0e5c05b143a 0x26c24e8855027a 0xf0c1ea87eb1642 0x1840cd85e50396)))) (q (q (q (w 0x16c07b84450002 0x89c5e34061830e 0x1842d48400827b 0x16e02d89c900b6) (w 0x1faa030c13b0fd9 0x11141f280610786 0xb6c20b8d3880c3 0x1e543fb87fb0fae)) (q (w 0x48c3f8413b81b2 0x1f0c3fb87fb0fae 0x403080e70276 0x24a030c05b088a) (w 0x1b3c36c8405019e 0x226c50e838107e2 0xf943fb87f10fd6 0x2f422287f30fda))) (q (q (w 0x18407b803900b6 0xf0c22280b48073 0x290c50e40398072 0xe405a83c30127) (w 0xe603084450b56 0xe601c80df00b5 0x1fc40b680731739 0x1ce3f987c30fae)) (q (w 0x18401c85a90125 0x285c01cc44501ce 0x1fec2d2807280c3 0x287420180bd0dbe) (w 0x43f583c301fa 0x18401c805b01ee 0x1f5a049c44507ca 0xf9c3fd87c3009e))))) (q (q (q (q (w 0x28742018072809f 0x13c1e185af017a 0x148404980610fd6 0xf94000805b0072) (w 0x15bc02f404f888a 0x13c2d680f70c4e 0x16a402440398072 0x16e08a807c809f)) (q (w 0x1fd43fd8af10fe5 0x107406d405f8bc2 0x259c2158a9307ee 0x18649f8a170b5e) (w 0x184039c4350fd9 0x1f621583f680c3 0x24e03989670836 0x1d0c4308a6f0b09))) (q (q (w 0x2d624685e10856 0x2d402f840300f9 0x1fd43fd85750a82 0x1fe41ec89d680bf) (w 0x259c3fb87f100be 0x24c49f857500c2 0x106c273405f80e6 0x131425f819707ee)) (q (w 0x17c4b3842b09e2 0x10ac1a9405f80e6 0x222428140618bce 0x132401d80bd0202) (w 0x1fec1ae83f900fe 0x1841af83b90fe6 0x17942f0842b091a 0x1fe42d485b30bce)))) (q (q (q (w 0x18422c835280c3 0x1fd44b385e70856 0xebc49f805f0fe2 0x24fc02f85e50856) (w 0x1f61ec83ae80c3 0x17944b3842b127e 0x17e039806100be 0x17e02f8a3712cd)) (q (w 0x259a030c93f152a 0x32ea030c06106e2 0x1844b3801f07b2 0xd4a02fc93f00be) (w 0x27436a40618bce 0x259c1ed896700be 0x24e2f2893f00bf 0x10ac04985e5075d))) (q (q (w 0x1cc21583f7127e 0xf642b383ae8127 0x10ac02f83ae813b 0xeba02fc42b032a) (w 0x2d64b384590856 0x1fcc2a0848d0c25 0x1fd43fb87f90fe2 0x159c2b88ac50ff6)) (q (w 0x106c2018371016a 0x17c1af809312ce 0x10ac02f845911d2 0x1cc49f89670126) (w 0x1ce16d89c480bf 0x24e2f28563166d 0x2d62fd85f31079 0x37e2f985f51075)))))) (q (q (q (q (q (w 0x15fa073c1d918d1 0x199c0da40fd80be 0x210a080c05f0272 0x23d408240b5816a) (w 0x2364157412380be 0x1fbc2fe87f88277 0x10a42fe881c830f 0x1f8a0cac29d02da)) (q (w 0x37c05a419b913e 0x1d9c09c8758816b 0x77e21d85f08397 0x79641481390f71) (w 0x2fe4af80bf1049 0xb9c63582931991 0x86602f8a1e83ff 0x412125c05f0e65))) (q (q (w 0x17c084410580be 0x93602f844a8213 0xfba083c05f020d 0x17c226427380be) (w 0xa0e02f83a884ef 0xe9a143c05f0755 0x17c1f9428d80be 0xb0602f89508533)) (q (w 0x28aa166c05f1295 0x17c50e42d380be 0xb5e02f8a1a85ab 0x299a16dc05f1489) (w 0x17c534431180be 0xc9602f88708647 0x195219ec05f0e5d 0x17c3a6435780be)))) (q (q (q (w 0xdae02f8a5286cb 0x178a1bbc05f1135 0x17c3a9437d80be 0xe3602f8a628707) (w 0x3a1cec05f1575 0x17c587400f80be 0xea602f887c874f 0x2eba1d5c05f1869)) (q (w 0x17c44143bf80be 0xf5e02f8526879f 0x33121f2c05f11c5 0x17c30e43e780be) (w 0xfb602f8cb087d3 0x1d2a1f7c05f1695 0x17c31543f380be 0x104602f8a5687f7))) (q (q (w 0x2a2a20bc05f1a71 0x17c6b9441980be 0x57602f815c884b 0x36ba115c05f0455) (w 0x17c4db442b80be 0x10d602f86888867 0x1d1a222c05f1bf5 0x17c6e2444780be)) (q (w 0x113602f8db88897 0x38921a7c05f069d 0x17c0d2444f80be 0xfc602f83f0834b) (w 0xbc2239c05f1739 0x17c05b42f180be 0xd602f8034816f 0xbf224bc05f1735))))) (q (q (q (q (w 0x17c20a42fd80be 0xad602f82b4882b 0x1af2009c05f0025 0x17c44e449980be) (w 0x42e02f810a893b 0x2a2025c05f0095 0x17c05940a980be 0x602f80008167)) (q (w 0x3da01cc05f0071 0x17c00840f780be 0x12ae02f8b908023 0x2e9a02fc05f1c41) (w 0x3cc09484a7052a 0x4b41718208896f 0x146a104c3190446 0xc7c58e845f0342))) (q (q (w 0x132e14285e703a6 0x129c2658d9b0a71 0x132e2b182850b3a 0x139e22f83170a39) (w 0x13e62f48adb08c9 0x362a208c4110f51 0x42c32388eb159e 0x358c10481b70822)) (q (w 0x13e422f811b022a 0x14e445c859d094e 0xf7c1ec85630996 0x16b42d785e70bd2) (w 0x2ae2104cc330b62 0x8242508a3d09ce 0x82661985e70bd2 0x12863fd85f90fad)))) (q (q (q (w 0x12820d1c1390345 0x1282104cc290412 0x1282265c9630d7e 0x179c2d684cb1492) (w 0x165c2c985551852 0x11542f844cb8412 0x30a42768563147e 0x115626582090b26)) (q (w 0x147422f82b10641 0x128429e84c5118a 0x165c265845509d2 0x30a410485550b26) (w 0x8263fb89bd0ac6 0x49c0ad84e50a3d 0x128408a84268563 0x232410487f71852))) (q (q (w 0x16bc21c85f08643 0x13b43fb85630642 0x165c500812c8643 0x158c07385330aaa) (w 0x116c3fb8c290942 0x114403082090642 0x186104832108b2 0xfda06dc0db0801)) (q (w 0x10e460d420988b6 0x109e21c83f68643 0x117451f8045170d 0x46c27680f3084e) (w 0x10e418c83390636 0x684727445189da 0x1174253851b01b6 0xc5408a84391a86))))))) (q (q (q (q (q (q (w 0x13b40308521137a 0x14542d1431588a2 0xc7c21384670ba6 0x1842908451062a) (w 0xb8431343158872 0x18c22c812d147e 0x3cc18d842701ce 0x10e418a858f0412)) (q (w 0x9b2104c32109da 0x9b619082090b22 0x164413680630259 0x13b41048295051e) (w 0x249413940638642 0x216c6af42098c86 0x10ec1d7426d820a 0x241c08443158ace))) (q (q (w 0x3122190c1b10cd2 0xd3428344518b56 0xd84371871104ee 0x1286061810688ab) (w 0xc82265c0d91a35 0x5240d744e7807e 0x340a48bee89f3 0x6cc0d880670052)) (q (w 0x223c3358109020e 0x16ac56640678436 0x147622183b68a2b 0xc32292c4f91b3d) (w 0x19e351830f00ce 0xede00c83dd076d 0x72293c88f06ad 0x24141b5401d833e)))) (q (q (q (w 0x1b444478108833f 0x14de0b6838c8a6b 0x212229cc601016d 0x15cc244453d838a) (w 0x15261c082188a87 0x14640ad80190605 0xc0e2f785ed094e 0x167a2a5c3810531)) (q (w 0x17b42f485591bca 0x15ee21e80ea8aab 0x20722bec5691689 0x1fd22bfc7651ada) (w 0x3aa2c7c7d70c06 0x2f413940eb86e2 0x3ac2c745bb924a 0x3ac3a2858e81d7))) (q (q (w 0x311459b40eb8af6 0x163e49987808af7 0x22423b86cd0519 0x7d439045bd8272) (w 0x61415645cd8272 0xebc3f54185831a 0x169c27484be831b 0x2bb413944bf8fe6)) (q (w 0x174e0f480bd0a56 0x17860c685670fd5 0x2c32270c4e1167d 0x2d343d645e3864a) (w 0xf5c04a877b0a7e 0x1fcc23482c1016e 0x1fdc46183810fe2 0x1fbc3f58c270fda))))) (q (q (q (q (w 0x17b422184410076 0xd4c1aa8a370bd2 0x184e2768b8501d6 0xfa420184e11aa9) (w 0x11042aa8303025a 0x1fbc1af85e90886 0x33c550430386e2 0xf0449289070d62)) (q (w 0xb0420284070742 0xfa41d4836b06ee 0x100c3208106819f 0x16a420083f7017a) (w 0xd7401d80cf0fda 0x13b425f83030bc2 0x33e1b887ef06be 0xd741e0803b0da5))) (q (q (w 0xe041eb43038bc2 0x297c3f587ed0a7e 0xc0c2f684430882 0x2bec25984b50056) (w 0xddc1cb8703120e 0x11a41f483a906d6 0x143c3f9892b0fee 0x1fbc06784c709ba)) (q (w 0xd7c27680eb0fe2 0x9b43e3402b86e2 0x2e1401540cf8216 0x1c8c1b2402b8c26) (w 0x2a1c2d0410b8a52 0x1b3c143426d8bda 0xc0e607836a850f 0xdc61ba84ed0a35)))) (q (q (q (w 0x30f21cbcabd06ad 0x102412643a197aa 0x15562d585dc89c3 0xf82114c22919bd) (w 0x1c141be46138032 0x17d41928a5c8c2f 0x46400c461d8992 0x19ac33f81e68c43)) (q (w 0x9de1b6827683cf 0x6440ce8c650af5 0x30dc28346258b56 0x357213bc36d04ee) (w 0x15646354627898e 0x2904691462b8256 0x3492175c5ab05d6 0x127a316c5ab1bca))) (q (q (w 0x73c6e44639846e 0x13740bc463b81ce 0x18f62d58de5188a 0x171225fc4dd097d) (w 0x15c516419f833e 0x1a9a26ec1b3036a 0x2a04035838f004e 0x1c36c83f1077e)) (q (w 0xe741bb8907020e 0xfa416a83330186 0x1c0b4898080d7 0xe7408382ad004a) (w 0xdac46b8377120e 0xef41e086b08667 0xc6c0ad86a0871f 0x17ac24143bd863a)))))) (q (q (q (q (q (w 0x67e165819e877f 0x3aa2e2c54107e5 0x16945d546419402 0xff620d83fc8cab) (w 0xdaa261c4df0985 0x185c25c44df81d6 0x1f4c13287c08973 0x204c06887ce8c2f)) (q (w 0x19761a684d68cb7 0x17560d085d509c9 0x3ac49782dd1261 0x199e4c284de8cbf) (w 0x6ba1c6c1f50719 0x12ec62546738386 0x1d54134876e8ceb 0xff62db83fc8d07))) (q (q (w 0xa145b98053063d 0x1a2646c80f880a7 0x153200bc14d002d 0xb2c0cf85c10732) (w 0x183a0a6c3250e7a 0x3fc6de82ab058a 0xc444bd8b4e8a9b 0x187c4f9854d073a)) (q (w 0x153618280eb06ae 0xc2a32ec1890cb9 0x51c0a5823f053e 0xad2348c30501d6) (w 0x4442324695807e 0xfc16644658842 0x1ace21e80188d4f 0xd9235dc9790259)))) (q (q (q (w 0x15a45d346bd97c6 0xf646d4809e8d7f 0x57c63b89d68d83 0x15a410386311682) (w 0x112361cc990492 0x4b45a980459a3a 0x92410086c30d97 0x92410086ca8d87)) (q (w 0x1160228c7e8d97 0x157c36080bf0581 0xec03f8201008a 0x1b2c31882490ad2) (w 0xb02022c2070d86 0xec03f804501d6 0x42e234810a808b 0x157e1d68d2d0c25))) (q (q (w 0xe0442786670a55 0x10ec3f6809f0fd6 0x1fd2295c7f70872 0x64392461381e6) (w 0x167c29f852b0ccf 0x81c12481e90abe 0x1b943f9452b8ad2 0x16ac2f884f309e2)) (q (w 0x15a429f8d310a52 0x14ac10387f703d2 0xd5472c87ee8abf 0x157c2cf83bb0d82) (w 0x3ac3eb83771196 0x11602282490ad2 0x15a4427807d013d 0x180430987fa80fb))))) (q (q (q (q (w 0x1f43f780130bee 0x137c4c2804480fb 0xb02022c52b00fa 0x14ae00982499352) (w 0x1d942afc5390ed5 0xfc06b8ddd0eaa 0x474076855481af 0x38fc63b8ad5079a)) (q (w 0x206a309c2ef01e6 0x332c16a46c3928a 0x1b360e189ca8d97 0xfa2369c0eb06ed) (w 0x180400946d58816 0x167e360859e8dbb 0x1afe14484a70d7d 0x1afc12b8d371bbd))) (q (q (w 0x81c2b4812d0512 0x1fba144c0450402 0x33d405f86bf8026 0x35c373880c8d83) (w 0x20843c087ff0996 0x1a8468e8013023a 0x17a460b8b530636 0x327417181270402)) (q (w 0x1b0449782070032 0x208416b882481af 0x6464e80131046 0x1b0406b825b125e) (w 0x15144c140d7840e 0x20445a8587096a 0x1c4439887050106 0x214c192837d073a)))) (q (q (q (w 0x1e0440f881d0d86 0x335400988231042 0x158432f84c7017a 0x91c142862d188e) (w 0x49c2f785ed04b6 0x81c16e801905c6 0x184c69240838bd2 0x20c5a9819d1a3a)) (q (w 0xb8c0938201040e 0x110c06b40838032 0x24c429540838106 0x63c68e807f008a) (w 0x4b414089b50632 0x20c10085ed05ce 0x35c49786be81af 0x20e04180d70512))) (q (q (w 0x50c4a98b851629 0x35e2f785e9025a 0x56464083ad07c1 0x244c00c825501ae) (w 0x20c12885ed0bd2 0x1b743f74083850a 0x20c07982018fea 0x1fe42fe80128107)) (q (w 0x20e04182478fde 0xeb63ea84a10f4d 0x2292265c0870211 0x6404f45278a4e) (w 0x5641f08c808a57 0x4b400c852b04ae 0x14ae22182850bda 0x35f22b0c4331039)))))))) (q (q (q (q (q (q (q (w 0x1a3c483885b010e 0x20343c080d10556 0x20c3e480190882 0x17a4260857e8c27) (w 0x20c3e481b70bde 0x14ac1618b1d03a2 0x211435344c19afe 0x365c40e462d8eca)) (q (w 0x209432188d712ae 0xbe40d080c305b6 0x74452683190f36 0x207c04187c90c5a) (w 0x95403f8253025e 0x14ac260861303d2 0x1ea0d0c2850bda 0xc7c18c807b85ee))) (q (q (w 0xa1400c81a103a6 0xf43fd41a18a56 0xa140d080130bee 0x304433444c18a56) (w 0x107c09781b31026 0x1dac08e8ca3007e 0x6740e88c650bba 0x1f3c17c8b1d036e)) (q (w 0x17b42f484c1017e 0x4c32086dd0032 0x14ac14280830342 0x4c2b087c88343) (w 0x6860d082468983 0x2032123cb770025 0x77412387c90afe 0x91e01880f3036e)))) (q (q (q (w 0x1dc416181dd19a1 0x28e446b803f055a 0x16fc58d8a130c86 0x1c2c3ea878d1016) (w 0x1fbc00985fd0bee 0x9ec00c8443048e 0xdec04184f50342 0x17f43e442478106)) (q (w 0x91a0cac429032a 0x10fc21142478882 0x1c642ed86ff01ea 0x24c405f82f50ab2) (w 0x9ec00c85ed0bd2 0x113a0d0c2470342 0xcd457e42478812 0x108e0ab86ba86f7))) (q (q (w 0x14a295cb850fe9 0x2029cb7305ce 0x29422b0c5ed0ad2 0x15fe1428b5313c6) (w 0x1c4448385090095 0x2dca2edc32506ee 0x2309cb1d00a2 0x154c149462d80fa)) (q (w 0x1a2416d465f8b4a 0x1584298859e8d13 0x6ba2cfc001050a 0xaa434688eb02ee) (w 0x5de58d87d5107a 0x17046ee816f0ec5 0x265c26480a9081a 0x1dac3b487570eaa))))) (q (q (q (q (w 0x241c39e81b5007e 0x1a34347868711d6 0x28b402b88790552 0x6bc33c84dc82df) (w 0x13746ab866289bb 0xb341ec8d608cf3 0x1d6c264803f0e26 0x5bc33c87cf0f9a)) (q (w 0x16020b7c11b022a 0x5dc0b7831f02aa 0x5be0f4812f0586 0x5de0008561144d) (w 0x1a1e3ad8d610d4d 0x1dcc3cb803f0995 0x2a440544cb8eae 0x132c33c82d10f1a))) (q (q (w 0x1a1c26e8669120e 0x2dcc0db811b022a 0x83a054c84f163a 0x4bc054822302de) (w 0x158412a81e904ae 0x5dc000884f050a 0x71433c40a98c5a 0x6d20b7c8050ec2)) (q (w 0x1a3c47589070f5e 0x15c43c82a70d1a 0x2dca02bc16f0cf2 0xdf20b7c11505f6) (w 0x2c740db84dd11d6 0x7a409780570586 0x95c0bb884f04aa 0x5bc2b082850c5a)))) (q (q (q (w 0x4b202bc0010152 0x46c38d80590e3a 0xc7c0aa8ad482df 0x137651686868997) (w 0x4bc054816f00ae 0x213c2b0828504ae 0x15e31681770002 0x122c1a9835f0bb5)) (q (w 0xc6416184188153 0x137405481b710f2 0x7a409784cb022a 0x14342788177109e) (w 0x15c01782551752 0x4142862d04ae 0xdcc54f402f8ac2 0xbe02b84f1005e))) (q (q (w 0x203416880c70831 0x158419b8c0d104a 0x247c41240578f36 0xabc16880c7101a) (w 0x6bc33188d70552 0x13cc02b881d02da 0x15e009879b0ac2 0xc7c38d82230b01)) (q (w 0x234a054c28516e6 0x2ea406040c782aa 0x41c01d8cb50ba2 0x1a3c04389070ffe) (w 0xbe441280f90d12 0x30c12a81e9025a 0x1302060c7c90f36 0x30409383011826)))))) (q (q (q (q (q (w 0x95c06383190586 0x45c3c0811303d2 0xa1431682550152 0x4c01785610002) (w 0x21d40db80568183 0x3041118227163a 0x95c09780a90226 0x1584316825503d2)) (q (w 0xbc3e48001050a 0x282c10740578026 0x1ffc161818b163a 0x1e0440e80871442) (w 0x1e6c406810f181a 0x19a448384a11712 0x211401f82cd0366 0x207c02b84cb0eca))) (q (q (w 0x4bc0f4802f0f92 0x1584316825704aa 0xbe0098001050a 0x15a4142807d04a9) (w 0x1fd42fd87f880af 0x18ac2f3835a80fb 0x184c02a84a9066e 0x2fc1118b330062)) (q (w 0x1f402b80a90236 0x74458e4031805e 0xc4096408785f2 0x2a408d80bf010e) (w 0xc6017807d00ae 0x192c29f8c251071 0x95c65a88a710ea 0x41c16d803b00fe)))) (q (q (q (w 0x1a2c48387230096 0x304c15588310d1e 0x8d43e787a1185a 0x2fc089811703d2) (w 0x15a402b80a90236 0xc40eb83190586 0x12e017807d050a 0x14fc41086c30a51)) (q (w 0x95c65a88750c96 0xb6c01d87ff00fe 0x241c39181071426 0x30c155868f0d16) (w 0x1f243cd87811826 0xc64161804b0c02 0x44c05f803103ae 0x7a405481170236))) (q (q (w 0x1f42b4828500ae 0x192c1074031805e 0x4a412b8255027e 0x472025c5690502) (w 0x320417d80af1a5e 0x5540ac84cb0632 0x12e02582810062 0x4a4025839b1945)) (q (w 0x1fea025c5690502 0x21e3fa80578bea 0xbc03e802f0096 0x2a603e802e8097) (w 0x15a427988f90ba1 0xc4142871901c6 0x2c72060c0a90096 0x4bc2588ca31416))))) (q (q (q (q (w 0x191c5d488eb0366 0xfc15a83ad1636 0x71408a87a70186 0x2fc3ea877115aa) (w 0xa143fa85f50182 0xc402580a90ad2 0xce458e402f805e 0x14c42ce84ed1bf2)) (q (w 0xbc14282511836 0xc64057807a8063 0xc409681d30c82 0x94412b85311522) (w 0xc60178c1b050a 0x12e13d8df90635 0xc4054c9e5125d 0xc7a018c02f09da))) (q (q (w 0x2c72025c04b1182 0x2bc09681d300f6 0x460d85311522 0x2be01f82c080f7) (w 0x2c740ee859f0491 0x1fc025807b1bf2 0x4c142825104ae 0xbc60d80310002)) (q (w 0x89c51e8b208027 0xc6142824f0406 0x13d4018852b023d 0x28f44fd4031850a) (w 0xc458e82230462 0x2d845244031850a 0xc41428c1b025a 0xc405480008063)))) (q (q (q (w 0x4e01784ed0026 0xc601f863f1bb9 0x4c2b480a90ac1 0x1582009c02f09da) (w 0x2025c569125e 0x2ea4654407b925e 0x454025807b096e 0x4c01081d90476)) (q (w 0x61a009c02f09da 0x30c34a402181e6 0x3cc01080008097 0x13b44f2802f0026) (w 0x68435f4013805e 0x4e009802f887a 0x2a63f786010fe9 0x2060c11501b9))) (q (q (w 0x11741a9400180fa 0x80421e8000818f 0x14c08d89008003 0x2a4422f835281f3) (w 0x15a4657805301f2 0x4c100843d0002 0x566022825681f3 0x5be142856904a2)) (q (w 0x15a46ef847d0a19 0x15fc0c74177850a 0x15a421e804502ee 0x3e42f38201050a) (w 0x5de009800102de 0x254c4b082e718e1 0x5dc4898c0909e6 0x15a421e80f90bce))))))) (q (q (q (q (q (q (w 0x40b78201050a 0x34bc48a40f98026 0x16c4103891304aa 0x15a4142816f01f2) (w 0x600982010002 0x115c04140f989da 0xa1448a80f9148e 0x467a816f00a6)) (q (w 0x351c4a940538026 0xb846688145023e 0x14c318812d01ae 0x3cc0b78cf50512) (w 0x40098569050a 0x9ec0ea860880a7 0x26d46888cff025a 0x13b42d582e705ba))) (q (q (w 0x14c000801300f6 0x1ee2f987f880a7 0x14e00089e700a5 0x4c029843d0105) (w 0x16c40178c1a80a7 0x4c00080530ade 0xa2c04f89ea8003 0x49c2b484f313f6)) (q (w 0x1f7c08587e48027 0x1142017c0eb0fc2 0xf0c12640538256 0x15a40ac82528107) (w 0x35e2b38908813f 0x109a07cc1c312f9 0x16ac4e0410b8836 0xae079802a823f)))) (q (q (q (w 0x320a0a2c5b31a2d 0x13ac01b41598b4e 0x5be2fc8b30806f 0x3aa0bbc6031ae9) (w 0x18c075418b9592 0x63e2fb84e080c7 0x115201cc5fd0071 0x10e41fe41a18c02)) (q (w 0x5fe2ff817e835f 0x199a049c5690125 0x17f41254201887a 0x81e0b082b08407) (w 0x1892107c12b0c79 0x16ac0ff423b8332 0x46300801083ff 0xeda124c6050955))) (q (q (w 0x181407e424b8aea 0xc14075830c81fb 0x62e0c580b4849b 0x126201cc5790071) (w 0x16cc1e9424f8bf6 0x94e2f985c484a3 0x230a0cfc5f9033d 0x15e400842558b4e)) (q (w 0x26e04d824a8023 0x21ca125c5fd0859 0xf0c101427b891a 0x2f5408783bc8407) (w 0xa061678bea821f 0xa163b785fb0ed5 0xa263d285fb0f41 0xac63e785fb0fa5))))) (q (q (q (q (w 0x206c41086c30d79 0xb4609e812c859f 0x1ec20c7c99f031d 0xc4217dc77f010a) (w 0x1e044118269010a 0x1ddc13887d2861b 0xce65a485d6866f 0x41a186c30d0f65)) (q (w 0x48a1adc3fb0dd2 0x6c3fc439b810a 0xfee30b87a8875b 0x1ee43f182651075) (w 0x1ae205806a87fb 0x632213c26502dd 0x7d4420439f873e 0x10b615682af0596))) (q (q (w 0x179c28b85cb147d 0x77e2b381de88a3 0x177a22ac5630be1 0x15407144579ba6) (w 0x17a42f3846108c6 0x117e0cc819d0bba 0x117c229845d139d 0x3ac0008cc088a7)) (q (w 0x12661928be488fb 0x10f4233835f08fa 0x2e142b287f508a6 0x12a2229c48b036e) (w 0xae09384530056 0x6640ce8c650fed 0x7d44b58c0688a7 0x1dcc3cc878f0112)))) (q (q (q (w 0x1eb4375877a88cf 0x14fc233847d8fda 0x16342ec44678b36 0x96c14b84670bca) (w 0x117c20d84210806 0x40cc819d0056 0x17ac0638ad488cf 0x74423385a104da)) (q (w 0x114c015812701e6 0x111a063c45f0332 0x166a136c1b70592 0x1f5a233c5d90bca) (w 0x10843ca80eb04da 0x1fb2063c0c708be 0x1f02136c45f0836 0x1c8c1878c2112da))) (q (q (w 0x9cc36d86d70d46 0x6dc1368381018a 0x171c29f84030322 0x6640ce845f08ce) (w 0x2ec412d800101d6 0xe042e9426d8056 0x1e443cc82bf0576 0x1084201819104da)) (q (w 0x119c2e3853f0836 0x6640ce845f0056 0x31940c880528057 0xac3e18199033a) (w 0xc543f58453018e 0x17942b68c3e8057 0x674095843b075e 0x1ba2063c02b0332)))))) (q (q (q (q (q (w 0x82408241999a8a 0x9b60b684728413 0x1fb2148c2910f61 0x1fac3fb83030702) (w 0x289c00081e901d6 0xaec02283390a7e 0x15a417785dd032e 0x10f41fb85ab087a)) (q (w 0x4cc41440458b56 0x201441c88131062 0x4ac022855c8267 0xbb2022c5ab0672) (w 0x108420d819705de 0x1682176c5ab008a 0x17c4224825b191e 0x16ac2b486a3087a))) (q (q (w 0x165c0a1809e862b 0xc540994339824e 0xd940f48723005e 0x49c1cf801306ae) (w 0x11420d853f0be2 0x15a419c800101d6 0x4ac1768d250bb2 0x10f42d589e305de)) (q (w 0x13c42be8c468027 0xc0a009c43d0026 0x1fac1c0854915d6 0xce43f683af0fee) (w 0x2d4428a85690a7e 0x100c20d80130c92 0x4075843d008a 0x4e50b82ef0b56)))) (q (q (q (w 0x1d419486a90c5d 0x2b41ca8217002a 0x191403886350156 0x561e481091596) (w 0x191400286350159 0x21424b8109002a 0x190a00ac2690792 0x16a43cc80cf1206)) (q (w 0x1e8c0fa85a70f3e 0xef2017c7910b4a 0x16c415e82bf040a 0x2efc6e5860e808b) (w 0x35e203ac25d04c2 0xd24259408f811e 0x52423b40cf8682 0x16c44b4413382a6))) (q (q (w 0x1a6c11b83088293 0x5b41928433069e 0x17dc1f942178596 0x1f3423487ca846f) (w 0xbb663387b6857f 0x1eca177c3c30751 0x5b444843159c7a 0xce600087d68653)) (q (w 0xa661c080d10531 0xd060e0803f00cd 0x1d8c3aa80b70ec9 0x58468843498ec2) (w 0x1ffa12bc25704b2 0x1d9440688210b1e 0xd061a0835684b3 0x1f2440f84451049))))) (q (q (q (q (w 0xe7e178880e872b 0x1c2a1d7c37306a5 0xf2607585fd0bee 0x4821f9c1c30bc5) (w 0x486135826f0b06 0x1bc2139c92704e5 0x5b445488911b02 0x3604080846c8877)) (q (w 0x6fc30781250d4a 0x5b46c6843b0376 0x1e6c03087a48877 0x2ff2229c5f70be6) (w 0x11143eb445f8886 0x63a233c7fb0fea 0x21cc411418f87aa 0x5321eac7b30f02))) (q (q (w 0xeac5b785230e5a 0x1c142648c1f096a 0x18741ab861f0456 0x9740b7414d8596) (w 0x1412236c3570d46 0xeac0a685230066 0x1c1430d8c1f096a 0xe641ab861f0456)) (q (w 0x67c1a382cb0c3a 0xcd455540338992 0x141413083470066 0x8ac30d8309086a) (w 0x18741cc83570d46 0x70c264819f0596 0x1f4c41a84f501be 0x1f4c27a80df08da)))) (q (q (q (w 0x13f46d383e48067 0x16ac48b40df89f6 0xfbc1348a04829b 0x10e400c419f810a) (w 0xc266e383bc8457 0x2cda19ac1c509cd 0x8741cb43478b6a 0x8765b78aa30c3a)) (q (w 0x365435783cb05a9 0x71c1b48363024a 0xc9434d8bbd02fe 0xe5c150831082ff) (w 0x71e18280eb073a 0x1aac0f8837f0a59 0x26ec38387090c0e 0x6240a784fb09b6))) (q (q (w 0xd3c19780270016 0xd5c3358ccf036a 0xdac4c2837d0df2 0x7c623484b9068a) (w 0x243a197c5410c39 0x1fda1a2c405080e 0x5b422543639852 0x7ac0f9843a86d3)) (q (w 0xda4335870503ea 0x1e1a0f5c35706fa 0x17f4300878b01e6 0x9da0f9c5f70f1a) (w 0x349a13bc7110dc6 0x18043d9437f9a56 0x7cc3c043998f72 0x64462d831887cb))))))))) (q (q (q (q (q (q (q (q (w 0x16ac000805305ce 0x4bc24281e487df 0x101e00086010246 0x48c09784811839) (w 0x358c1ce8399080e 0xb741f780bd0002 0x16ac45d858d0b2a 0x4ac0cb8d25052e)) (q (w 0x14c0c8831904b6 0x1d8a16ec2e70002 0x316a19ac813066a 0xc6416e81150c52) (w 0x65c1de8191155e 0xb9c2d5800100a6 0x256418c40538256 0x22ec0c8855305bb))) (q (q (w 0xfbe17385ab0002 0x27f421e805b01b9 0x101e2d5805307de 0xc6c18e823b13f1) (w 0x8ee09582e70002 0x2abc21883cd05b9 0xb7609382e70002 0xb7420d84c3080d)) (q (w 0x16ac1f7823b0236 0x1084314440780a6 0x16ac08c804511ce 0x305a218c05305ce) (w 0x10c420380f312b2 0x38f43de44078002 0x7a429f83150406 0x2f420182bb1a46)))) (q (q (q (w 0xef412d8297033a 0xc6c18e804511ce 0x4ac17385ab0fd6 0x116000840700a6) (w 0x223c218ca0d020d 0x162439b84359c7a 0x10ee18a85fd0786 0x2abc20182030fdd)) (q (w 0x10ec0f482bb032e 0x101c17385ab0fd6 0x412d8045022e 0x1d9401f84368877) (w 0x2abc20182030f66 0x2c140a6819703d2 0x101c3f5843b017a 0x412d8045022e))) (q (q (w 0x20c21a86ec8407 0x7a44fe80bd062a 0x14ec45d84031262 0x80c29f811f16a2) (w 0x14c17385ab0fd6 0x11408b8001080e 0x20ea101c29704b6 0x58c49e853d12d2)) (q (w 0x186447582bb1ad2 0xb4c322864703d2 0x1dbc04a803f0212 0x96c14b82030f7a) (w 0x14c17385ab0fd6 0x45c00084070032 0x10bc4114203808a 0x307218ac9310ede))))) (q (q (q (q (w 0x254122842f89e6 0x1b8c18a80830f66 0x4322884b0c32 0x1a6421840839262) (w 0x14bc2f880010106 0x348c63280bd0806 0x6440ce89fd155e 0x244c63b803d03d2)) (q (w 0x6402281170406 0x14c17385ab0fd6 0xc8c3c04045880e 0x208a041c2d50f66) (w 0xb72041c08305aa 0x31dc01e81d119e2 0xfbc4fe823b080e 0xf62d58053008a))) (q (q (w 0x11401e8c290535 0x4095812700a6 0x168422d83e0807b 0x4b463f815f02b6) (w 0x16ac59b83bd007a 0x15641738c290002 0x1142f589e8808b 0x156459b81790b9e)) (q (w 0xf417385ab0002 0x30a410640459852 0x17ac1ac40538002 0x15402880f50bda) (w 0x31dc18d83cd0236 0x357402981290442 0x14607982e7008a 0x472029c28f0465)))) (q (q (q (w 0x57c0eb85a308b6 0x14c0968c7f02b6 0xaec18480ed00f2 0x16ac0228051057a) (w 0x2032022c03d05ce 0x1d92028c8130c02 0x157c3aa405389ce 0x14a02ac33509ce)) (q (w 0xef40b180550182 0xb9c2d58b35166e 0x472029c0f30002 0x14c6ea80d9087a) (w 0xef43f582bd1ac6 0x30a400085ab166e 0x31fc0eb81b705ce 0xf40228b35025a))) (q (q (w 0x30a4022811f1686 0x282c63b40458002 0x16ac00083470af6 0x25bc169405385ce) (w 0x9ec3b340558642 0x1d543b782850396 0x1e0a03cc8cd007e 0x15449e813904d2)) (q (w 0x35a202ac079059a 0xc6409c861904b6 0x4240db806f0c8a 0x156000807900aa) (w 0x1614282853f0c4d 0x191432388610c36 0x42424685fb038a 0x1ef43ac87b90f6a)))))) (q (q (q (q (q (w 0x358c02a8c95141a 0x11417385ab0fd6 0x196203cca370002 0x127432281630c32) (w 0x32ba060c1390212 0x31ac25d853b0aee 0x8b46f28c450442 0x46c579831b13f2)) (q (w 0x16ac000843d00f2 0x1e6022803d05ce 0x203c409824f102d 0x15dc2a485f107ea) (w 0x14ec05e84030fee 0x24c408f8c6b0976 0x3794622822112f2 0x27e412d820f045a))) (q (q (w 0x16ac00087eb0636 0x1e464e803d05ce 0x2f41ce40d9808a 0xb5418640f5857a) (w 0x3d40f4813d0806 0x449882e70b56 0x155c102853a823f 0x358c08f413d8b56)) (q (w 0x1e40228c9d0002 0x1e449882c0823f 0x64600080451ac6 0x206c40f848d07a9) (w 0x6764988823183a 0x6460c8803b15a1 0xeca041c0010105 0x32740c880830806)))) (q (q (q (w 0x11403c803d1262 0xc42041c1e90fd6 0x1540eb831904b6 0x1dd429c8e0c80ab) (w 0x7a404180550f72 0x4b449882e70b56 0x1e40ce803d023e 0x43f580451ac6)) (q (w 0xb9c2d58d6301ea 0x402280791262 0x20e0008d6280ab 0x58c31180171121) (w 0x8c01f8b050c16 0x1409180c1017a 0xa0c14680650662 0x18dc36780ab015a))) (q (q (w 0x90c33d867d11d6 0x206c3d9878104d2 0xb9c2d58823183a 0x1fac03c8045193a) (w 0x247a002c0830002 0x4741a48441179a 0x17f4439848b1a42 0x15409c84ed000a)) (q (w 0x5e3f5807901b2 0xc640b0820f0259 0x19617381dd1a42 0x1943b780170ecd) (w 0x5e02a8045007a 0x2ae01f85ab0181 0x5601f801511f5 0x47407080ab105a))))) (q (q (q (q (w 0x3641738017008e 0x1fac03c8045193a 0x1943aa40178106 0x5c3c180c1007e) (w 0x15401e82e70b56 0x283c08e40178106 0x1ec401e80650882 0x15449a8775016e)) (q (w 0x143f5807901b2 0x1600b8001008a 0x258469482271a4d 0x43d640178b56) (w 0x1962fe886880ab 0x1e627583bf090d 0x349c1bf852f0909 0x120a041c5ab12c2))) (q (q (w 0x58403c808309de 0xb9c0eb831902ae 0x4bc25684828107 0x25e405e81230157) (w 0x13bc09685ab04b6 0x2b438f8c76815b 0x4b4173813d002e 0x1402a8d630106)) (q (w 0x2b601e8001008a 0x2b40ee820f0631 0xf41738083025a 0x283a041c005008a) (w 0x543b140ad933a 0x24cc40b4015816e 0x5600a80d98ede 0x1d545c9803f0a69)))) (q (q (q (w 0x17f406c40f58efe 0x2b412c80f5002a 0x11c43f5811d01c2 0x32740418055000a) (w 0x5609e87f7008a 0x128c18c815700f1 0xb9c00a812d03b2 0x46b18005007a)) (q (w 0x16ac27588c2802b 0x117454f4079800a 0x14275812905a2 0xf403c8961002a) (w 0x258410685ab05ce 0x5421e896900f2 0xf417385ab0002 0x2a9c00b4015800a))) (q (q (w 0x11401e82e70b56 0x120a03cc015000a 0x13bc0f1815502be 0xc6412d82d281b3) (w 0x67a06cc2e701b2 0x3d43ab876f018a 0x36419a8031007e 0x14c0b182b7035e)) (q (w 0x7a403c8bad0fee 0x14022803d0fd6 0x45421e80150106 0xc60008d6300aa) (w 0x2584277808301c5 0xc4002843d007a 0xd22018c5ab05ce 0x546b18931015e))))))) (q (q (q (q (q (q (w 0x20c0188001008a 0x20c018811d015a 0xc6c12d8122802b 0x1540028d630156) (w 0xc7405e820f02b6 0x379462289790cea 0x44fc822d0b56 0xb9c00a831b008a)) (q (w 0x31dc0008b8e800b 0x56002803d118e 0xadc17585110905 0x4f42bb81d512c2) (w 0x407981d9025a 0x16ac2f8801518ee 0xf4463831b0c42 0xde200ac00505ce))) (q (q (w 0xc6c31081170232 0x14173803d118e 0x14bc5a14015802a 0x258415b82ea8063) (w 0x764274850b025a 0x40a022c2e70b56 0x180401f836d0806 0x1d7c06e83f7012a)) (q (w 0x1143d687f50fde 0x16ac3f580bd002a 0x46463b80011386 0x231c18d8621022e) (w 0x5600282e7007a 0x180429e866104ed 0x1e60e589d280a7 0x20e3ac809509e6)))) (q (q (q (w 0x2543dc80530f65 0x20e000808309ce 0x1dbc0a2824b0669 0x19542b287f7002e) (w 0x25403c85ab0be2 0x402987590eae 0x7a4582816305ce 0x23344764017829a)) (q (w 0x58c00080170f72 0x2542734017960a 0x20c00b87b30eca 0x2c140b181b70002) (w 0x2c4a00bc14d03d2 0x5c462822702b2 0x188400a8b05029a 0x31dc18d8119022e))) (q (q (w 0xf400289c3118e 0x12a002c7eb05ce 0x1d643db87a902da 0x18045fa40158f1e) (w 0x5e0ca80f312fa 0x2c6a01ec6010791 0x3ac00b87c90bee 0x31a00bc7f302da)) (q (w 0x4b411d805387b6 0xc742bd820502b6 0xb9c0028cff0636 0x3ac000887f0b56) (w 0x1ec3fd407982c6 0x20e03c83d900f7 0x3ac170855107c5 0x764103831e8157))))) (q (q (q (q (w 0x2d456c80ab025a 0x16f2055c45901d6 0x11443f6848b0702 0x16ec0f340ad8b6e) (w 0xe045c986d10d92 0x11a405680630fda 0x1dec3f880890272 0x403087ad151a)) (q (w 0x18e0db840301d6 0xc7c32084e5010e 0x3ac3f583bb0fe6 0x20c05583df08b2) (w 0x142c031408980f2 0xeec3f987f5147e 0x16641ef84590fd6 0x1e404180ab0112))) (q (q (w 0x62a02bc07900ae 0xc7417185d50a3e 0x3ac044859900ae 0x1e404180ab08b2) (w 0x21c21e8ab880af 0x15e464807900ae 0x18e3b885f50ed5 0x4dc0fb81ed1305)) (q (w 0x20e12182410262 0x43df85f50f71 0x15c043408981d6 0x1fcc0b687c300f2) (w 0x3ac56c863a80af 0x31140ad812c80f3 0x16ac173831b063a 0x3ac56c8079125e)))) (q (q (q (w 0xc7432f8b3680f3 0x24c42d582e70c56 0x15c00b8079017e 0x15e0b180eb0002) (w 0x159c3158c27166d 0x24c42d582e7000a 0x1e60758001017e 0x27621e809d0009)) (q (w 0x33f43fb40ab81d6 0x1fda056c08303d2 0x2143bd40af8b62 0x1e40558086818f) (w 0x17ec3de40ab82c6 0x36607580010f72 0x116c55782dd09c5 0xc4520820d18de))) (q (q (w 0x10f42d5800519fe 0x46c05580b503fe 0x3ac00080790232 0x5b43e1805702c6) (w 0x28dc08e40318fe6 0x1fdc2d882bb05ca 0x58c24b808303d2 0x3ac43f80310fe6)) (q (w 0x4243228619008e 0x1e60518057007e 0x2ae03c82690ff1 0x3d640d85f7105d) (w 0x6dc1668139170a 0x28dc08e82e50632 0x1e412d80ab01e6 0x3ac43f803100ae)))))) (q (q (q (q (q (w 0x11e051803f008e 0x20c60e81490fed 0x1e607580010486 0x2ae2d885631835) (w 0x40e0188a370032 0x47e37e82130c99 0x3074099849f048a 0x1fdc5c2881b0d86)) (q (w 0x1e0400c80790206 0x13d43f981670002 0x28dc2bc86f70c32 0x127a03cc0eb0062) (w 0x11a41228153023e 0x2e1441781390d6e 0x1fcc0b387f70106 0xc4079857909ea))) (q (q (w 0x64055808381d6 0x28dc03c85f703e6 0x1bdc30c80eb0062 0x1e342f9878a80f3) (w 0x2ae075892f0232 0x11fa081c1190ef5 0x144408189490ae2 0x764022812d05d6)) (q (w 0xb4c12d8c1718ee 0x33fc58280c103d2 0x2ac2d582e7000a 0x424322804700f2) (w 0xc402b8163007e 0x1d92023c0eb10fe 0x1a0c3b781190bfa 0x90412d8c7703ba)))) (q (q (q (w 0x2f408286450c32 0x33fc58280f303d2 0x17dc3b2407981d6 0xc6404181dd0157) (w 0xc407582e1197a 0x258a041c6f70c32 0x4b40ec84a709da 0x24bc0758c170106)) (q (w 0xc443f804700f2 0x902041c16300ae 0x20c12d8313015a 0x21fc07587f30c32) (w 0x30f2041c05702c6 0x58c0008313051e 0x2b602b892f01d6 0xe2a055c0ab0ee1))) (q (q (w 0x305c05581dd03b6 0x191408280bd015a 0x1e4075892f0106 0x15c018887f008e) (w 0x11e0188a3702c6 0x11660b804518ed 0x1e3203cc05501d5 0x20e4978567076e)) (q (w 0x20c2fb83b70f01 0xd4a041c92f0ace 0x3b4289811d0032 0x77409682d105d6) (w 0x305c63b804503b2 0x3ac2d58b0519fe 0x15ec276845e8033 0x20c2d582e70032))))) (q (q (q (q (w 0x1fac042807f0206 0xc403c8047012a 0x3ac000816300ae 0x5c08c87768033) (w 0x3ac02380850032 0x1fcc0b6805700f2 0x660e780ea802f 0x2072018c3e501d5)) (q (w 0x214435b403d807a 0x17dc3df40459122 0x11e07580010f66 0x11ec2b383a30fd5) (w 0x114245859d0a5a 0x1bdc331898508d2 0x22443328619048a 0x25402340578272))) (q (q (w 0x2b402e87ea815b 0x1fc02b87f70ac6 0x4e43328619048a 0x28f407a80471122) (w 0x24bc096828f044e 0x74c0ec81b703d2 0x5c01e802101d6 0x902010ca3701d6)) (q (w 0x6c43328619018e 0x8404340ad807e 0xa3c6848a0a8183 0x3ac000865f0416) (w 0xa24025828481db 0x27c407581150236 0x3ac00080ed0562 0x30401081b7002e)))) (q (q (q (w 0x27e402988c68097 0x3ac00280010636 0x31c273828480a7 0x36402981190236) (w 0x31ba029c1b701d6 0x14c3a7856707b2 0x16ac0028293044e 0x5c07580010096)) (q (w 0x12e060843d0042 0x42d58b430525 0x197c108865f01d6 0x3ac000804b1262) (w 0xd6a010c0c10042 0x832025c1990276 0x14e11080eb0002 0x13b422f80051171))) (q (q (w 0x3ac18c800100a6 0x30a449840c18042 0x88400080c1041a 0x30601080eb0632) (w 0xfc0e284970f0d 0x36414280ad815a 0x46412d80171852 0x9d206cc0eb0236)) (q (w 0x364030829b02c2 0x30408c80530a42 0x418e83190442 0x14e01081e901d6) (w 0x28dc04480ad00c5 0x22607581190236 0xfc055837506a9 0x11c05f84970076)))))))) (q (q (q (q (q (q (w 0x22449782970062 0x3ac18e831904b6 0x14c01081e9002e 0x14e51b80868043) (w 0x4044c2e716f5 0x30c48e40ad81d6 0xfc50687570eb6 0x3060758001093a)) (q (w 0x3ac0008089010d 0x358c19040d98042 0x3b60758001007e 0x184081c5210419) (w 0x8411180eb0002 0x4044807b01b2 0x82030c02101d6 0x2c941b840ad815a))) (q (q (w 0xfc05581dd03b6 0x2b406cc0eb125e 0x47603080210446 0xc0409c869f01e9) (w 0x24bc161829d1442 0x17dc3ea411f808e 0x20c3f541298f92 0x1fc04280950107)) (q (w 0x6401b80f50346 0x840f4801701d6 0x4b200cc061008e 0x4e417b80f5006e) (w 0x640948a21023e 0x3ac08e80ad008e 0x8411182c303d2 0x2fa00cc061007a)))) (q (q (q (w 0x6407580010112 0x24a00cc02100c2 0x19dc28c81290dc2 0x1fdc12d828f0b22) (w 0x17ac2b18ca90632 0x11c01e84f501d6 0xdc2010c92f0af2 0x2f405582b90dc2)) (q (w 0x21424e8123007e 0xa5c33b80310252 0x5c18c825b051e 0x15e401e84f50032) (w 0x12dc3fb80470272 0x860758021125e 0x2ac08984530f4d 0x1274091803f0186))) (q (q (w 0x96c14b8031010a 0x24bc075831d0632 0x4e400b8129008e 0xde0108521008e) (w 0xaf401880bd0735 0xc642d8825b052e 0x640758021006e 0x860238139125e)) (q (w 0x125403f80850105 0x2ac01f8047059a 0x1e9c2fb879a806f 0x19a4483803680c3) (w 0x840db81dd1122 0x11c00b80eb0272 0x4e406c849c8043 0x24bc5c280f50042))))) (q (q (q (q (w 0x11c0188085002e 0x30c5118424806f 0xb84179812900c2 0xdc161804701d6) (w 0x2e1407a80210062 0x2aa01bc017125e 0x254226803f1432 0x35c03087eb0186)) (q (w 0xb8411882f30252 0x3ac01b82970586 0x11c5c280f50042 0x20a030c017125e) (w 0x241c24e849500fe 0x18406c81b50cd2 0x4e401080370146 0x24bc0238b8501ea))) (q (q (w 0x1dda010ca37002e 0x1bd41544037810a 0x61a023c1f5199e 0x3ac01080f3146e) (w 0x1862b88cae8043 0xad451681f50095 0x12e01080170332 0xad400a80bd0299)) (q (w 0x43dc8759038a 0x8400c801701d6 0x16c32b8cfe802b 0x20e2f780eb0bce) (w 0xad43fb8aa700dd 0x8400b81990096 0x16c06d404b8bce 0x1be2f780eb0bce)))) (q (q (q (w 0x23ac0da81390095 0x5c00a835b0c8e 0x46c2f785e700b6 0x3ac18e808300de) (w 0x180421740158032 0x5c042849d0fea 0x3ac00080210732 0x5449882970062)) (q (w 0x5607583190042 0x33fa018ca030fed 0x18043e4404b9626 0x18043cd40898f9e) (w 0x30c028804f0f42 0x7d415780bd0a9e 0xe6432f87f70112 0x17bc000803d1262))) (q (q (w 0x6c433188d70042 0x540258017036e 0x42201ec0eb0032 0x1e3c3a78773010a) (w 0x14607580010512 0xac43d4874f006d 0x128201bc0eb0002 0x6dc0d88669120e)) (q (w 0x1440848037002e 0x6c433489070042 0x540258017036e 0x179c01e805b0032) (w 0x3b200ac5ef01d6 0x78c031815f1276 0x5c0c5831b0236 0x3ac05a874f0bd6)))))) (q (q (q (q (w 0xf60db8021017e 0x560108015010d 0x1f2049c021010d 0x241c21240a38042) (w 0x2b601080a88157 0x2b42f585e71241 0x7d409c8a20815b 0x1f0c3d687f30fe2)) (q (w 0x40568a030fee 0x24c17382c30032 0x8403e80eb002a 0x168422d8384802b) (w 0xc6c18c803d02be 0xa542f585e70042 0x3ea01ec0a301d6 0x24e075801503ae))) (q (q (w 0x302031c03f00c5 0x1d643ad808503ea 0x1fdc01f81cb0eaa 0x13cc0318a0305ce) (w 0xc7c6a0811b022a 0xa5401e82c30126 0x6400b80eb0002 0xf605180150042)) (q (w 0x3ea049c2f50c55 0x2b600a80eb0236 0x8407580930259 0x24e01e80a30bce) (w 0x4b418d8c8f0451 0x8407580930316 0x2b401e80a30bd6 0x2cb41b9801c807b)))) (q (q (q (w 0x18c08d81d1063a 0x3ea00ec12701d6 0xe6a02cc0eb00b2 0xfc0cc87550396) (w 0x1bc0758001141a 0x16c18c825b0106 0x13cc17c874f0bce 0x6407580590236)) (q (w 0x54051803d003a 0x177202dc0210bde 0x16c1e6802b08b6 0x7417c80590236) (w 0x84075803d024e 0x2a405180150bce 0x14fc02b40158042 0x13dc33b85cd04b6))) (q (q (w 0x1143318703096a 0x7d42bc889108d2 0x206c3008828803b 0x3ac0008140807b) (w 0x5466184a50912 0x22400e803d0aca 0x1fdc07580190096 0x8400b81b70cbe)) (w 0xc6c22d85de807b 0x78c01585990b26 0x3ac66184a5079a 0x8b)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581239),(1,17531416866987303042629638),(2,139102583791803),(7,103375185313602399407587400),(8,72544035679051387587403873),(9,1139534413333717165),(10,16040935553),(11,15704530987),(12,15704940673),(13,105563317805113),(14,5050639414599966944729353064677418),(15,136355549864151),(16,16175153281),(21,9335174021313803460781),(22,9150593984536695742522),(23,76473819193905593784172566),(24,139104932479090),(25,614088988508747883508341940279),(26,66528037314615),(27,72543851058489912965152791),(28,1035949972367810657),(30,5132066194593862172210428321292343),(34,42041886280972432213177238870354428033),(35,2332742055024220779640721947050022),(36,9335178523264364552346),(37,9335106449725260710065),(38,37782510950181813489213480),(39,1139532766213546138),(40,708174246322295990662589546510),(41,16913277057),(42,1581110),(46,16510541974),(47,70374851567638),(48,9335124485016840233147),(50,1585333595798175824),(51,1950129011758071822),(53,576514084724760605),(54,16912490593),(57,114852565058373786924490781),(58,117276946628805965713432614),(60,1056822),(61,16913465473),(62,16644964481),(67,16913399937),(71,11437373171306787553299),(76,25993897478173524536410118),(77,1121519466947469465),(78,1139547610023469243),(79,1121499123901980838),(82,15089729419809256800296),(83,9298167937122211668057),(84,16107962497),(85,1932076679426187289),(87,16845856882),(88,37478951172067865624117276),(89,576527279736946744),(91,576514084724989977),(93,3911128619624664481798),(99,10200997911),(103,1630361895557537869),(105,1824007880823758854),(106,471003302292031396619141248257605373231130),(109,1126021967331672220),(111,2535600817008984088950525611352104),(113,15973728400),(114,1414163272303001629),(115,1121528811319795872),(116,15503908879),(117,1572993),(120,1139547610694869214),(121,139104932995265),(123,74962256289212361784426593),(124,8855491099952333332523),(125,1179663),(126,4612231007314788229180),(128,576517380843585550),(129,100067639189619),(130,19193348118),(131,19193348110),(133,139104999973083),(134,14361747479),(135,869298093652418713),(144,517290344743233387603466977292448157933625),(146,222104838832168),(153,1612345298024603689),(154,13208413748962376736809),(168,132506721845393),(174,66524816007216),(181,2176950011520534855686),(183,1441220604597854264),(185,32038674276311596202786826),(187,175929444278332),(191,316950433453469267072035201041),(194,1414190210337841178),(195,16644833409),(198,135254830153814),(199,316950433453500801067264704537),(205,8855301932278463569979),(208,1855545175393804336),(210,576517380843634702),(214,63140926257732844179407098236942032968),(227,292766415130648598),(239,1126036812014035159),(240,4612208486017445404701),(242,1080990366620844071),(245,4722929494952654626871),(248,2596455473157795774643870345019430),(256,1826967),(260,414381199000289302),(267,38690238395607459194921008),(268,576511335945879578),(270,1012673642373863717014589546536),(277,14967070873),(279,921139219441970303187357696050),(283,563013732344275036),(291,4722929486155488092219),(292,4464621025927824416824),(294,175926223011888),(295,544997684231733304),(296,15772377274),(297,563016481593196636),(298,139104396099819),(299,74357534931311790071791766),(307,1396182408629731369),(310,576519580202524698),(313,1544785255830536218),(320,114852675792886373519155245),(323,1932092074401251350),(328,981886985562406939),(332,12765664862997775466555),(345,15772377230),(351,8634112156672665083962),(352,8590114830),(359,599233709661082659456545456166),(362,70375254491224),(363,563016481593032760),(365,157234122432534),(374,8634112154473641828406),(375,576527279267176528),(376,68725584175163),(381,981884784526180375),(382,7583834172),(383,1117012566838542363),(385,576524531696025650),(388,1121502422705201312),(392,576491542320398358),(402,3383424),(404,11142315362309506523184),(407,4612231017211802509372),(409,316944991036607071517747134482),(411,9150422813657874776121),(412,1499200),(414,37783396497502685851615297),(416,8590467089),(418,1747449987975569480),(421,279803768429039432424491483185),(423,70371965747238),(424,9298276025712023183453),(426,1704078),(427,3539072),(433,16980582514),(434,3440768),(436,4722929491650898485298),(437,3408000),(440,132506990280849),(443,3506304),(445,36271648864106050285371436),(446,3473536),(449,38690090862199362336251929),(454,4722884429266077171738),(455,1837521980254511180),(458,9298240000217968279617),(459,70373106745400),(462,8590147606),(463,8486484127351482884155),(464,477901681577580705850852589721),(466,12618090910408166268998),(467,68723839295536),(468,70375254458448),(469,562985691509047338),(470,136352327991353),(471,130856985018513),(483,1824024375511933004),(486,1080994214576455824),(487,4722884455657577693222),(489,16779141306),(491,576524531696156754),(499,53332488683585),(500,70375254491216),(502,544999334170386520),(504,576514084724908058),(505,70376328011832),(509,9150449853955188408377),(510,9150666030035837517881),(520,69520097636375302228099120),(522,4722884429816101527578),(523,563016481593065532),(524,576493741612089370),(529,9224214311701463752858),(531,11806479223652350386231),(532,1117021362931564587),(533,563012083009732650),(534,777502515926371432365142917146),(537,576519580202524722),(546,68727060570171),(547,70373106745392),(548,175929444278328),(551,4722803382617142648891),(554,1126036812349685982),(555,5132066195198362128651921118404768),(562,9335065933272942092441),(563,138554572800059),(565,61479310120983581885907971940762877992),(574,4422015949713788341712424331051037),(583,13577312604388663763017),(586,157236001693710),(588,576522881690370096),(589,139103993290938),(590,23092294500366),(592,157234122432526),(604,576519582752784426),(607,139104396075114),(619,33853944816841031007174696),(620,2515318405289453831147565816905772),(623,3408064),(627,26391097819153),(636,1360118426768850985),(640,9335178530960946200733),(654,135254427492502),(658,747746613439941906456316837930),(659,70374851567630),(667,576519580135342106),(668,508960090314432537),(670,166033839439889),(673,130857387352230),(676,4722884447410435317786),(677,12765664862997775466522),(678,160950038792278780000107315206),(679,1414189112973811762),(682,1139540462862303419),(735,1135026965348057115),(740,20602568719),(752,136904097595478),(753,70373106712624),(771,213856219643910),(773,216055242899462),(774,218254266155014),(775,213308745809960),(776,222652312666118),(778,224853617901608),(780,3449143),(783,3547451),(793,981902378725490711),(796,59822521210098784730594229708680224808),(807,663567),(808,220455571390504),(809,316947410253454002462005059606),(813,1080983769819512859),(814,33853944816850376856051752),(815,76473745663680669208248497),(821,3547439),(822,3186995),(825,1360149214235279398),(831,3547447),(832,999917878961954969),(840,792375319292005981896594251817),(844,157236001693722),(846,4612208486566060326968),(849,3547457),(852,3187015),(854,3285329),(855,222656742391880),(856,224306009833544),(857,1826969),(859,13208386729564038815799),(865,8634112177563386011744),(867,3383639),(869,75566055066656039840260184),(870,13577366650333239574593),(871,3514711),(873,3506368),(874,576514084724932637),(876,3514715),(879,68725987041368),(887,68725987041360),(891,3449191),(892,3481959),(897,3416427),(903,137453853433883),(913,3449203),(924,36573880323514957748928556),(935,1121520015226929305),(942,7626800101776549144912080545464376),(1062,2629919),(1067,8486340029205837258813),(1070,86447346669393527331102742),(1074,1008908577555570715),(1076,1585337444088873040),(1078,1035947773545725979),(1091,1117027963626176743),(1095,3547423),(1096,1360143716006101034),(1111,11437526296992653131814),(1117,1139548161054187691),(1125,3514721),(1130,86322065391674),(1131,3416379),(1138,3099395317540793450536),(1141,3481903),(1144,968375087236792470),(1147,3449175),(1150,3088727),(1151,2547999),(1155,3514655),(1158,9150593972441799458873),(1198,135804183306390),(1202,1035947773277192231),(1210,130856783036497),(1214,1080992565912535083),(1217,3947837442596651810822),(1218,3416435),(1219,1360145915297710094),(1221,9335169529810549293227),(1225,10552672637127211581454),(1229,16980517099),(1232,15973728337),(1235,136352327213111),(1247,130857387212905),(1250,14020088508102268911676),(1254,15503966350),(1255,15503966416),(1258,864793390217691179),(1261,8634112159971199967296),(1262,1121531561641844793),(1268,130857723322555),(1273,17833685210871661313736710),(1275,995415377369866427),(1283,15772377296),(1289,157236001456153),(1291,16308986039),(1300,1085498363892015185),(1302,1080966174814453809),(1307,1974497),(1324,869297544769020057),(1334,13872496542763753201720),(1338,224855966539786),(1346,1135044561695850739),(1348,1396163716999209010),(1351,1441214007528054809),(1355,15503909014),(1357,16779018459),(1366,1288079527045734425),(1377,940873120095320660024565923891),(1388,1085473625619144864),(1392,137455464177889),(1393,3763460089243790032902),(1404,36572404376805883791949839),(1405,1630361895557636173),(1407,15503909046),(1411,9224462010781151871130),(1417,15704924331),(1418,1135039063466533051),(1420,1108007568621101079),(1421,1135035761441079339),(1431,9187586561773535764633),(1434,1139547609687875765),(1455,137454927306938),(1458,15973728271),(1474,16712081639),(1481,12618090910408166268950),(1487,1950089428668301334),(1501,224854087524358),(1502,1441220608355999797),(1508,3911052058430999224326),(1524,1126035163081818294),(1528,135255904018614),(1533,1094495120404201654),(1536,3800263490556664102922),(1540,135255702618299),(1546,11437499272096421175334),(1551,11585118260682304167978),(1558,1080966175620202523),(1581,75566792796825545541599386),(1584,16846086294),(1585,76170628670473785845219484),(1594,13577348635934797389889),(1603,1630362445917470779),(1621,1121502422637977753),(1625,1067475719784079514),(1626,15503909006),(1629,15503917271),(1631,15503909030),(1632,16510673078),(1639,13208386729564038815782),(1643,9298276032309361516649),(1660,968375087236792473),(1665,8781708645409131815095),(1672,842273747646120104),(1675,16779010202),(1682,76473708765686720051503284),(1701,1139513522210095258),(1706,123159933321309),(1714,1053944579600334891),(1719,747734221765796387574675292166),(1723,135254830145559),(1728,27179237391),(1738,1824026575072108616),(1740,1837537373954220104),(1745,1914089222441812010),(1758,213858702778378),(1759,93702893101279751723859995),(1761,2176950012070290743302),(1764,9187347846801076322464),(1773,1414189110893436978),(1786,13429788193594314154028),(1790,292762566369886223),(1801,166037463318542),(1819,137455463710834),(1822,391843957598208026)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577346 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1e543f5847d0f85 0x100c20d842107b2 0xf340f184570056 0x412d831702b6) (w 0x142015c43d01d6 0xc6c08a84110942 0x6c433489070056 0x5c000804501f6)) (q (w 0x197c3fb81b7002a 0x1d3c00c804b0042 0x3722015c0eb007a 0xac08d81d103ae) (w 0x1faa015c0eb007a 0x7d40618e3d15fe 0xba01ec0eb0002 0x17c401e8773010a))) (q (q (w 0xa5c12d80150aca 0x1dea017c43d01d6 0x30c157868f0156 0x1d5c0e2801c807b) (w 0xbc01e87a10f3a 0xa5c010801703ea 0xc7408a811b0632 0x139a017c0eb0056)) (q (w 0x5c3ad8a2d006e 0x169422a40378042 0xbc01b403d887a 0x3ac015831d0236) (w 0xae00a803d0fee 0xac2d581df0009 0x84054801501d6 0x3ac00087ad0fe6)))) (q (q (q (w 0x7427f80468057 0x1fcc3e187f10272 0xb0c01080170fea 0x1e4075802b05ce) (w 0x5c2b28bf0802f 0xc400a80eb0002 0x56010807d0032 0x5e3f585710771)) (q (w 0x560108015010d 0xb84184401987a6 0x39c56c84c5025a 0x21a00ec0eb09d2) (w 0x3ac00c801d013a 0x169c0294019802a 0x5200cc0150032 0x3ac08d80e309e2))) (q (q (w 0x1fd200cc43d0032 0x1fe403d85fb097e 0x5600a8019095e 0x3ac079806d0fdd) (w 0x61c00a80a9002a 0x25741da4015802a 0x86439e8ac28033 0x7600a83250832)) (q (w 0x1fda010c18909ad 0x16bc3fb402b8ade 0xc62b687f6805f 0x1fda01bc5630fed) (w 0x16b43fb403d8a66 0x11e290855a808b 0x21a2025c015061d 0x16943fb4051802a))))) (q (q (q (q (w 0x15e2a987f680a7 0x162a02cc0150b11 0x542c2405b802a 0x1b600a858680c7) (w 0x140a037c0150a0d 0x542824079802a 0x1f600a85c080f7 0x1fda041c0150b85)) (q (w 0x5418540878ad6 0x24e00a85088113 0x262a04ec0150581 0x5416a40a38a42) (w 0x2ae50b87f68153 0xc42056ca850fed 0x5419240b5802a 0x30600a8356817f))) (q (q (w 0xdaa06bc01506c9 0x541bb40d9802a 0x3ae00a837c81cf 0xe72076c0150705) (w 0x2fec3fb40f3802a 0x3ee00a83a881eb 0x316a084c015079d 0x541eb41138a42)) (q (w 0x46e00a83e8822b 0x1fda08ec5211a49 0x54219411f97d2 0x4a600a84468247) (w 0x113a098c015069d 0x540d2413b802a 0x51600a81ac827b 0x194a0a4c01507e1)))) (q (q (q (w 0x5405b414d802a 0x54e00a875c816f 0x2ca0aac0150829 0x5407b40b3802a) (w 0x17e00a805e81ef 0x19a080c0150201 0x542a44067802a 0x56600a85e282af)) (q (w 0xcca0adc0150719 0x5425c415f802a 0x1ae00a806a82c3 0x91a0c3c0150d95) (w 0x1484583418b802a 0x5429082ce8323 0x66600a8302832b 0xe5a0cec0150501))) (q (q (w 0x5429b419f802a 0x696290842c8347 0xd020d6c0150a4d 0x5413641af802a) (w 0x73e00a83f28397 0x12620c7c015031d 0x5410b41d1802a 0x75600a86d483a7)) (q (w 0x5fa0ebc0150439 0x54177417f802a 0x76e00a81f083b3 0x7aa0eec01506d1) (w 0x6041264015802a 0x8e430782c7054e 0x187c351826104ba 0x66e0cd87ce8303)))))) (q (q (q (q (q (w 0x368a0efc3950fb9 0x13920f1c0eb08d2 0x5ea0f3c197097a 0x65c25e81e70b56) (w 0x376c10f819882f7 0x666060861f03de 0x1ea0f3c48d199d 0x1fb2037c06f06f6)) (q (w 0x1adc3d441eb8b52 0xd2a0f6c7cd0f96 0x1adc3d541f186ce 0x7fe394822e83e7) (w 0x7ce3ef81f30fc1 0x35a101c1f50345 0x152a102cb9311ee 0x21c5f84207804e))) (q (q (w 0xf602b803c8417 0x4f202bc23517e1 0x18e4117420d807e 0x194430a87290e02) (w 0x1ec2107c25d04c2 0x2e4a108c7a9035a 0x3a109c38104e6 0x1504076400f8702)) (q (w 0x85e132808881db 0x1e210cc4c903c5 0xf0c124407986be 0x7c408d421d84ca) (w 0x7160e2820c83e3 0x8363e781cf0f81 0x210a10fc28701cd 0x2c6c29e40a7814e)))) (q (q (q (w 0x4e40844221907a 0x88e3d687f10fe6 0x89e172810f0741 0x1b402d8541014d) (w 0x16030800480b7 0x5ca030c6f701ad 0xb2407240a78306 0x5ce21e89cc81cb)) (q (w 0x226082884d0111 0x734058840b03e1 0xff40cf40b18392 0x72605f869b02ee) (w 0x8c065800b15c5 0x274079821f0782 0x18a011c381040a 0x18e2498475065a))) (q (q (w 0x142032c3c300c9 0x23fc0824051878a 0xf7400f41058482 0x37f409841f19976) (w 0x81607588eb130e 0x41210fc4691061 0x4163e7865b03ea 0x1ee40f28b9f0181)) (q (w 0x42e2d4810a83cb 0x42114c43d08c9 0xa8c0d8401189ea 0x1a8c3358107049a) (w 0x8b636980c1120e 0x1f843e684271069 0x333a118c8370f6e 0x9bc307406180c2))))) (q (q (q (q (w 0x2ef4094815905b2 0xaaa11cc0bf0d36 0x83a014c2a90052 0x11a416386f90e46) (w 0x4a407580d702b2 0x83e418815d074e 0x21613180850209 0x19fc0b886910a99)) (q (w 0x3040ad81ad0d36 0x20c4414820f017e 0xb1c0cf417183e2 0x2143c3881302e2) (w 0x38f43f581050122 0x2163e781f50cb6 0x2fc2082c9d50fc1 0x5f42778b5f0bca))) (q (q (w 0xbc43fd4171846a 0x2d7c2d985a70fda 0x43eb817d09de 0x5c63e181710f5a) (w 0x1fbc0ea835f139d 0x1fd20eac7950fda 0x1fec2068073146e 0x1f5c3ca81d50026)) (q (w 0x384a039c7ed0002 0x13cc1ae85430076 0x1dec05b87ee83ab 0x23ac0ea86b3087a) (w 0x1fc24e41f181d6 0x32d454b812f0076 0x7c4107c7eb197e 0x1dec1e283e683e3)))) (q (q (q (w 0x1fbc20187eb0477 0x10e41ff843f0456 0x1fb446a85b70802 0x43eb829d03e2) (w 0x284c05e8d1683e3 0x1dec11581d48483 0x39c48385b70482 0x1dea0eac0eb11d6)) (q (w 0x1fb455680730d66 0x39c39e890703aa 0x7c41078795017e 0x5c40b181750fe6) (w 0x5d62778d0280e7 0x1fc5c283ad0111 0x23c467c82c3162a 0x31421182bd1a96))) (q (q (w 0x1fac0ba87ed01ba 0x34442da80010fae 0x150c09f812d02e2 0x1e54039817909de) (w 0x1fec2a081e08113 0x13bc5c282550ff2 0x1fd40e1813081bb 0x3c206ec38101ba)) (q (w 0x221c6a58b3507ea 0x281a078c4ef162a 0x3743f680f10a1e 0x2ac0b187950112) (w 0x11fc4f480010fae 0x5c4688812f0ae6 0x13bc2a1813f025a 0x8ca044c07302f2))))))) (q (q (q (q (q (q (w 0x1fba03bc07704fa 0x1dec00d818f146e 0x1fe402387fb00ee 0x122c0008b8504aa) (w 0x6e2b984ef08fe 0x156413f80ef0465 0x6c58a8887166a 0x22417482bd11aa)) (q (w 0x150c09f8d11025a 0x1cc0bc84ef0b6a 0x5c414e85730156 0x50425684848037) (w 0x11e2758179024e 0x1c4409789bf00f5 0x1fd40e180bf0262 0x28c4f48255098e))) (q (q (w 0x17b404380050fae 0x6c0b8816317e2 0x17ac2778046800b 0x3302002c01b000a) (w 0x6c00280478aca 0x1fac04a80f2800b 0x100405e8bf10ae2 0x5c42db801b0f5a)) (q (w 0x6c5f840738882 0x2541e1814c80ef 0x159404387eb0ff2 0x1fbc20480770ae2) (w 0x1cc3f6801b0f5a 0x1e5203dc0050ff6 0x22605e80c5044e 0x118c63189f7021d)))) (q (q (q (w 0x46404482130776 0x1dec04a85ed02e2 0x1fe43f6838101da 0x1fec2b887eb0aca) (w 0x22600d87ad000a 0x2e2051c3810411 0xaf40898103044a 0x28c05e869d0586)) (q (w 0x23f402c40a38a82 0x44405183bb1726 0x1f5c4d381e10f2a 0x1504076877b0112) (w 0x2843fc8381012a 0x17942b885650fd6 0x1fb400287fb02e2 0x6c3d6807b00e6))) (q (q (w 0x269a044c01b17e2 0x1cc402c825b14b2 0x118c1dd8b930d8e 0x1504076877b0222) (w 0x1fac3fc8381012a 0x1dc2f685710aca 0x224201840d0f2a 0x1fb400287fb00f6)) (q (w 0x1eb40b8820b00e6 0x432002c4f30036 0x4e4122807f0772 0x35c30c85eb0bde) (w 0x2ac71b87ad03d2 0x17ac2f380050fe2 0x17ac2f78c088037 0x88c0ed81e280b3))))) (q (q (q (q (w 0x8d42dc80590fe6 0x1fd2039c7f10272 0x1de3f9821909da 0x1cc3fd8c090fe2) (w 0x142f585ef02c6 0x16403b40738036 0x178202cc7f10ff6 0x100c2cb828b0476)) (q (w 0x50c2aa87ef013e 0x64c00988bb023a 0x17bc0958127032e 0x16400087d70bce) (w 0x1400d80730f5a 0x30240bc401382c6 0x4e2f585ef0026 0x4e00984f102f9))) (q (q (w 0x1fd200dcb5f02f9 0x4c424584fb0a32 0x2c4c0f18061032e 0x4c0b187f302f2) (w 0x143f887ad0272 0x1dec05b87ea80b3 0x1acc22187ed0fde 0xec2f682b315c2)) (q (w 0x164080803b06ba 0x143f881630f5a 0x1443f540598026 0x110c1af877b0fde) (w 0xd741aa86b3087a 0x544659825680a3 0x17b410080bd0a36 0x1d7c1ba8353020e)))) (q (q (q (w 0x6dc0e181c10fea 0xec0da81b1025e 0x241c46588eb00a2 0x43eb80e701d6) (w 0x4c0b1801b00b2 0x1fd41b8875e80a3 0x43eb81c30382 0x4040d887ad036e)) (q (w 0x3ac475835d0076 0x58c02885e902f6 0x14600287f10026 0x16602280af02f9) (w 0x2ac3d681630201 0x14400980590036 0x1fb2002c0050fe2 0x11043f5877b016e))) (q (q (w 0x1200dc4430d66 0x16009835d0076 0x4e21e801b0fdd 0x107c06d4005800a) (w 0x2f4083401b87ee 0x1f6c06887c080a3 0x1ce1dd8cba80b3 0x47a019c0331085)) (q (w 0x110c3404077808a 0x70c03380c080f7 0x110c58c80f280cf 0x28a405940898776) (w 0x32c079409f81f6 0x2400581088143 0x2e0a584f88013 0xd12051c2c70a49)))))) (q (q (q (q (q (w 0xe94195800f0d52 0x39c05480fb0d9e 0x2a6432880c801f 0x5242a58bc9020d) (w 0x2ae07386d9120e 0xe3a057c0050989 0x3c011814914ea 0x3c10381ac801f)) (q (w 0x1b643d987a90522 0x8c054400f81ce 0x241c00780950d32 0x6ca007c7eb01ce) (w 0x1ec2011c1b501f2 0x1ecc3d4878f00d6 0x23405d854a8167 0x10c65a87eb02ae))) (q (q (w 0x6b436c803b0082 0x2de06880e700be 0x1f52039c0730fd5 0x2e63e983fb05ae) (w 0x38a05dc0e90359 0x316009835306ea 0x36f430740cb89d6 0xeec65d802c81b7)) (q (w 0x3760d7875a805b 0xb1c071c16d0a49 0x5dc0e180b704d6 0x304351866b0892) (w 0x1fd43fc823508e2 0x2de3f680cb0f86 0x1f22074c0cb0fe9 0x3ae3e983fb0492)))) (q (q (q (w 0x3c65d83bb0176 0x3e07480b708e2 0x922016c02d01d5 0x1ec410e826500e6) (w 0x3c40b8813101a 0x1ea2007c0b70196 0x2dc07487f9006a 0x6b401d817280e7)) (q (w 0x1ec2007c00f00e6 0x3c40b8813006a 0x3e3eb80cb016e 0x3c2798087110d) (w 0x2940af400f8196 0x10141b3808d0d62 0x4ec0ec805f0292 0x2434135826f0f6e))) (q (q (w 0x1efa039c0d104ca 0x3a052c3a702ba 0xd43d940b784a2 0x1e940fa80e48177) (w 0x762072c7d30f7a 0x28a074c4f31342 0x28e10d87d30852 0x3b6009897503b1)) (q (w 0xec07680e31039 0x28c3e1822d058e 0x73c0e182fd0436 0x13cc23882350fea) (w 0x7c060866b0fd6 0x1f3a051c0b70196 0x2f4027402d805a 0x1ef407280330d32))))) (q (q (q (q (w 0x187c07389071076 0x3a2019c0130182 0x7d4544404f8026 0xcc02787b3121a) (w 0x35c30c80a3005a 0x3c065801f0fd6 0x16a400d401f816e 0xce009800f005b)) (q (w 0x61a00fc01f0fad 0x13e00980f3017a 0x4c017801b0159 0x3e007801f010e) (w 0x37422282210ee1 0xcc1d780c10cd6 0x2dc27987f5001e 0x3e3eb80130196))) (q (q (w 0x4c00780390ff1 0x6c5b282108037 0x6e00984ed0fde 0x30430f81f50a9d) (w 0x661dd8018803f 0x1fc04a809f0fd6 0x9940ae81c7036e 0x1f0c00d84ed0ff2)) (q (w 0x2a4101881c8067 0x1f0c4cd801b0066 0xce009802c8037 0x262043c0130071) (w 0xcc00d409983f2 0x4600980108037 0x54c1e585450161 0xfec075815d042e)))) (q (q (q (w 0x1cc4008809f8f52 0x1f3c3e380bf0d36 0x16e400787d30f92 0x4c07b40118036) (w 0x181c0c084488147 0x1ef40ad808b004a 0x3440d680070146 0x30440b883b10ba)) (q (w 0x39c48380bf0d36 0xb1416384d88147 0x5240e481cf18ea 0x1ed43d882910f72) (w 0x2b600780bf0e22 0x51c6e181a9020d 0x71c16282c7001a 0x5741328217115e))) (q (q (w 0x28c04380ad03ea 0x39c48380bf0d36 0x3600780d70c32 0x2f22051c57500b9) (w 0x55c14c808d0686 0x28c05d40ad800e 0x17c03f80ad0fd6 0x2a4411881f035a)) (q (w 0x39c36c800d101a 0x44257801b0b72 0x6c07b400d8936 0x1f1a008c013001e) (w 0x1a6c3e987cf013e 0x1ef204fc0bf0e62 0x28e40b8835003e 0x2161fe80850f71)))))))) (q (q (q (q (q (q (q (w 0x10403982710131 0x17c00481cf0a9e 0x1edc3da87b10422 0x28c04280c10c3e) (w 0x3400885b9013e 0x21401a801b001e 0x16e4008809f0146 0x46007801b001a)) (q (w 0x133416281f91801 0x31d417e854f0082 0x206c40f81ad03ce 0x203440e87c91046) (w 0x1bdc05f87110022 0x34060861f01ae 0x209a006c00f0036 0xd43da401181c6))) (q (q (w 0xb4006401b9052 0x8403e400d8026 0x1f4137865c80e7 0x5bc1d38bbd0106) (w 0x208c41285410596 0x34400e40838f92 0x944421881706a2 0x763e988430596)) (q (w 0x1b7c1e583d10289 0x2fc39e84090dde 0x21412887c6810b 0x21625787d50a82) (w 0xb1c012869101b5 0x1efc10b81a5058a 0x264c02f8087014a 0x2fc34d88190b7e)))) (q (q (q (w 0x35c30c80e7120e 0x8204cc0c10c3e 0x3f403e826f0826 0xb2c1d3816f177a) (w 0x1cf434d80990a82 0x740428251017e 0x1cf4041800f095e 0x12bc00680bf0d36)) (q (w 0x484036401d89ea 0x1cc439e83cb07a2 0x150405f83ed0e22 0x1f3c3ea87cb091a) (w 0x111441d40218fa6 0xbc422288128107 0x1fec01c8082810b 0x3400e800f0042))) (q (q (w 0xf4409040998026 0x1cf420783fd07da 0x3f40cf801b0e22 0x2642a082cb017e) (w 0x3c01087fb0106 0x741ca801d001a 0x5fc1b7401d801a 0x8e4129811b099e)) (q (w 0x19c433686ad1b2a 0x33c08d40838cde 0xb6402683cb0e72 0x85c09a80b900da) (w 0x20c0fd823504ca 0x2ef4031852900e2 0x1cc437b87230e06 0x35c26f84f50d46))))) (q (q (q (q (w 0x3042a08115017e 0x1f543e582bf0042 0xe22010c7d30f9a 0xe4c30a801f0d8a) (w 0x14a416282c70116 0x4d405a8a890a5a 0x1efc0fa8265042e 0x19fc37b8723010e)) (q (w 0x30423480d70d46 0x844178843106e 0x7e007800d003a 0x1360b484d10969) (w 0x3240f78c010409 0x10a40e58123019a 0x137c381804d106a 0xb2c416883508d2))) (q (q (w 0x3400e8021003e 0x9bc039404d801e 0x67c39e841304d6 0xb2c05f83a701fa) (w 0x1ed403188e480e3 0x9ac137819d05da 0x1bdc209840f04ca 0x67c03887310e7a)) (q (w 0xb2c05f80d701fa 0x7c02680870a82 0x3400e802109ea 0xe4421401f801e) (w 0x1fc00c40398026 0x99405a824900b6 0x335c01c87bf03ea 0x2fc3988843107a)))) (q (q (q (w 0x13242478d988033 0x20d441d89c503ae 0x2fc39e8711105a 0x13606f88308073) (w 0x20a4472846900c5 0x103c0c4804d065e 0x2ef407e807d0826 0x5bc0a580390a82)) (q (w 0x1bdc00c82cb074e 0x35c34d87310e7a 0x3c010801f017e 0x239200cc01d001a) (w 0x52c57d801f8722 0x105c5de8063033a 0x1cf437b8703033e 0xe9c08a869b0e62))) (q (q (w 0x2fc06b84df0596 0x208c40d88250a82 0x64361881d0f92 0x36007800d003a) (w 0xa7c25a8df502c1 0x1854386872d045e 0x35c39182c5058e 0x53c0a380608033)) (q (w 0x11a40cf81590032 0x1c01386108033 0xa7c079810702c2 0x1cb411781f90542) (w 0xb141638615024a 0x35c39180e7120e 0x7651b800c800f 0x1e2010c4490335)))))) (q (q (q (q (q (w 0x12340494027898e 0x8a41af87f10fea 0x9c4183877b0f2a 0xe616480bf0e22) (w 0x14fc23080270bbd 0x12341278a6d0776 0x8421087f50fe2 0x2fc39887110d36)) (q (w 0x8600980390586 0x8409481c30fe9 0x743fc800d0f86 0x1f4a006c7fb001e) (w 0x1faa010c83b088a 0x135409283c700f6 0xfec19b826f09a6 0x1cc4036833d177a))) (q (q (w 0x2fc24683bb0d36 0x15043e587cf07da 0x52c22284d6804f 0x105c1a6819f04d6) (w 0x2fc39e807d0312 0xe9c01085410596 0x454031801e8073 0xe4264882908d2)) (q (w 0x9ac03e834d0312 0x1cc439e86f70296 0x35c1d3819f082e 0x9c1658541017e) (w 0x34007801d0042 0x3443f6400d8fae 0xbc200401d8f86 0x4c05e800d003a)))) (q (q (q (w 0x7e27680c4803b 0x4c03f802b0771 0xb141638af88043 0x2343fa82fd039e) (w 0x241c08380210fd6 0x7c00680e701e6 0x8600e87c30ff2 0x9e00980311aed)) (q (w 0x4c0188d7701e5 0x1fac34c87ac8057 0x8407389070056 0x1faa006c01d001a) (w 0x1724083401d81ea 0x22436f402183fa 0x3600687d68057 0x55201cc1cd0095))) (q (q (w 0x20f43e787b90596 0x98401c404b8cb6 0x1361d5882e8073 0x13a02dc0751829) (w 0x25400b404f8786 0x27200bc01300fe 0x4c00b84f316ca 0xf74597401780aa)) (q (w 0x359421587be80c3 0x18e17687b70f72 0x36fc09c81dd105d 0x5b403181f50406) (w 0x30433580d70c32 0x400b802d00c7 0x1a5a016c7f30026 0x7bc16f806d8c22))))) (q (q (q (q (w 0x614021804100d2 0x38402f854f0396 0x1ec4148821103c6 0x5b418287b50166) (w 0x5c00080c10c3e 0x153c4b28dbe80e3 0xb403881f50406 0x19ac30f80630b72)) (q (w 0x406b80c10c32 0xb63f9816d002e 0x912031c015105d 0x4e40df81bb13e6) (w 0x18e06680630652 0x307c34283c504f1 0x36040c3804f0016 0x18c40f81e5107a))) (q (q (w 0x1fcc0b68001060a 0x187c33580d70c32 0x32405e80950182 0x241c24a80430d32) (w 0x122027c01301ce 0x6ec4f940498026 0x9146168063837e 0x1243ce83290272)) (q (w 0x2f40668043009e 0x25434c849505b6 0x1fac01787f300aa 0x39c483802d01ea) (w 0x30433580d70c32 0x16fa017c0170002 0x4c200ac65b002a 0x204a024c16d00c6)))) (q (q (q (w 0x12440f883d0056 0x24411e80410062 0x3cc0d181070fd6 0x39c48380150d32) (w 0x36fc0218062802b 0x196c19481390202 0x18640b6886d019a 0x126060866b01ae)) (q (w 0x1fac0f480311c6d 0x14c02486990346 0x1540738907002a 0xbc01687f3002e) (w 0xc7a016c251002b 0x96c08b813d036e 0x30543b180ff05f6 0x196c4b281c5048a))) (q (q (w 0x186400080d110da 0xbe0fa801701ae 0x12603f856700b9 0x684035833f01a9) (w 0x5aa027c83b102e 0x86c024804f04ce 0x183460a86930d72 0x5940d581a70c0e)) (q (w 0x22c04880410fd6 0x41c34c815502b6 0x7d4016802f01e6 0x2fc00a84af060a) (w 0x186407386d9120e 0x18c448402d81ae 0x114387402f854a 0x1a6400e40458026))))))) (q (q (q (q (q (q (w 0x760738907008a 0x11dc17f848b00c1 0x8fc6e1846f04be 0xa940b281bf0de6) (w 0x40409e8bbb0062 0x3fc048863305f6 0x21b406b86f70c32 0x344000801712ca)) (q (w 0x914021802e808b 0x196c4b28045013a 0x406880cd10da 0x30433580d70c32) (w 0x9c3f54017802e 0x7400b80f30d32 0x542578001005a 0x1eb43f780e7120e))) (q (q (w 0x4c1ae40158002 0x8200ec03b002f 0x3cc4838069042a 0x8607381a30396) (w 0x563e1801f0029 0x31c3f583db0761 0x1e5420e83f8804f 0x2f406880c30fda)) (q (w 0x1fc013402d8026 0x39c48380f30d32 0x1eb400987c3005a 0xaba00ac001002a) (w 0x187c0f7819907d6 0x4c0c640278182 0x3600a800c8027 0x91404780971add)))) (q (q (q (w 0x94053402d8272 0x963e5813d1122 0x7d4163802d08d5 0xe40e7821b004a) (w 0x2fc34d81c305fa 0x1c8c060867f0cd6 0x13c4057402d81ae 0x974012402f8b4e)) (q (w 0x8340e182fd0072 0x1a6c00a87c10f9e 0x96060866b017e 0x19fc122807f0a39) (w 0x1f5a022c5670182 0x10c2a64049802a 0xe416389930082 0x2fc34d8177088a))) (q (q (w 0x12402580c1111e 0x94017823504a2 0xf740224025895e 0x1e34022c1390fd6) (w 0x1114547882f005a 0x7d405f869b0af2 0xde01b80768097 0x960068235004a)) (q (w 0x4e40208dbd00b5 0x20bc4c9881900be 0xa406d8244809f 0x4e40dc81bd04ba) (w 0xe7c1d3816f0596 0x1f0c0fa8251009e 0x223c33580bf0d36 0x124060861f0cfe))))) (q (q (q (q (w 0x8d401b80251336 0x5405b4025801a 0x13bc02b4029804a 0x9601280290aca) (w 0x7fa014c21f1051 0x244c1865103ee 0x97401186730306 0x4e4246849102ee)) (q (w 0x1f343e087cf041a 0x543e582bf03da 0x19ac05f869b046a 0x35c39186f70182) (w 0x13ec6434009804a 0x1f844ed81f30652 0xde11a87df0fc6 0x209c3c2802d0089))) (q (q (w 0x2401b81f51062 0x35c37b80d90e06 0x5401280c10cd6 0xd454788350af2) (w 0xdc05f869b1062 0x1bdc06c87030012 0x94060866b01ae 0xc1c60a402d802a)) (q (w 0x7d409181390652 0x25940f58500806b 0x49409b84c701a6 0x73c01c867300de) (w 0x20a400d88570386 0xb0c16282c7006a 0xb40b682030246 0x5400481f5006e)))) (q (q (q (w 0x2fc388869b046a 0x1bdc060867f0cd6 0x9406c870301ae 0xdc3e040098b72) (w 0x1bdc060866b002a 0x9406c870301ae 0x1b3432780228037 0x1f343e787d50272)) (q (w 0x19ac05f87110f96 0x2400d80250182 0x20c402582308047 0x2fc34d8235002a) (w 0x8c004801b004a 0x5b401a804c805b 0x24011802d03ea 0x304335867f0036))) (q (q (w 0x11c00a800e8013 0x341b182350012 0x74c3f940098ff6 0x1243e181c30012) (w 0x20da004c7f5004a 0x22007c831088a 0x62c3f54009803e 0x1fa43ed80590056)) (q (w 0x543ee80150f82 0x8e00a81048037 0x1fea012c0090f59 0x1240178251010a) (w 0x1cac117402b8f86 0x10c0208d810006 0x1f0c01984668007 0x10c036402d802a)))))) (q (q (q (q (q (w 0xcec26681f905be 0x68c013806b035a 0x1f6c0b081e30396 0x8c3ee89db00b2) (w 0x1f043f187df0fc2 0x8e016802b002a 0x2841c380690a59 0x19c4c2821b0006)) (q (w 0x8343e384df05fa 0x2400a87cf057e 0xe015800d0af2 0x2044055832b064d) (w 0xa8c0ca847903a2 0x494098849102da 0x1ad406b86f71802 0x1040218d810c16))) (q (q (w 0x1fac04d8784804f 0x68c079808d0102 0xbe00681f90192 0x86c16380270021) (w 0x70c17e81cf045a 0x3043358009002a 0x2c00382ac804f 0x20c4014865b0032)) (q (w 0xbc013882912fa 0x30446b87030cd6 0x342bc801509be 0x8c001802b004a) (w 0x151c3574019805a 0x8dc2478361024a 0x86c099840902ce 0x86426486cd05fa)))) (q (q (q (w 0x1f2c15f820d0f8e 0x1bdc04287cd0f9e 0x35c0ef80190e22 0x6c0158015017e) (w 0x340128569005a 0x6c2dc80188037 0x15a4029803c8033 0x16fc010800e8037)) (q (w 0x641b1800c801f 0x6400a84668033 0x7411640198f86 0x13cc00a87f50386) (w 0x42c00c80490f86 0x11a40058006802b 0x1fcc060866b02da 0x19ac16282c70022))) (q (q (w 0xc06082fd039e 0x342bc8009002a 0x1240e185b90056 0x13cc00e80668007) (w 0x1fea001c0490006 0xc3e18049088a 0x111400740038fea 0xc00d80090f86)) (q (w 0xb400680250056 0xe00f87f50092 0x70c0e789dd03a1 0xc0288190800f) (w 0x2e2db80028013 0x46a001ccab0005 0x1fbc0058a9b0806 0x17400480308017))))) (q (q (q (w 0x1f5c03f800118c2 0x39c033809d120e 0x7c3fa80050fd6 0x19c19c87ac8003) (w 0x1fd40738907092a 0x3ea000c001003e 0x1f5a002c0130776 0xeec6aa80070006)) (q (w 0x19407d811b0ff2 0x14e43bd80e71196 0x1fbc002800b0fda 0xd7c01f875f06e6) (w 0xec00b85eb06aa 0xf87f50002 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h16 h23 h55 h59 h61 h67 h69 h73 h79 h95 h97 h99 h101 h103 h105 h106 h113 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R u97 (R Z3968 u79 79) 97)
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u31 := (R u63 (R u23 (R u15 Z1573 15) 23) 63)
  have good : Claims4 f s2577346 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4118,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1262,(R (R Z2328 u101 101) u105 105),(R u63 Z3272 63)⟩,⟨(R u15 Z513 15),Z1425,(R Z2642 u113 113),Z3582⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1551,Z2878,Z3800⟩,⟨(R u18 Z1077 18),Z2076,Z3089,Z3931⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4138,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1316 82),Z2371,Z3341⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z1453,Z2678,Z3618⟩,⟨(R u18 Z890 18),(R Z1658 u128 128),Z2912,Z3835⟩,⟨(R u82 Z1120 82),Z2174,(R Z3122 u128 128),Z3957⟩⟩,⟨⟨⟨(R u23 (R u15 Z314 15) 23),Z4166,(R u23 (R u15 Z314 15) 23),(R u23 (R u15 Z314 15) 23)⟩,(R (R Z1364 u31 31) u59 59),(R u127 (R u103 Z2422 103) 127),Z3460⟩,⟨(R u15 Z620 15),(R Z1499 u95 95),(R Z2748 u113 113),Z3697⟩,⟨(R (R (R Z964 u67 67) u81 81) u87 87),(R u34 Z1906 34),Z2966,Z3875⟩,⟨(R u23 Z1190 23),Z2228,(R Z3199 u61 61),Z4050⟩⟩,⟨⟨(R u1 Z411 1),Z1399,(R Z2482 u128 128),Z3536⟩,⟨Z671,Z1527,Z2794,Z3756⟩,⟨(R u82 Z1011 82),Z2025,(R (R Z3017 u106 106) u114 114),Z3907⟩,⟨(R Z1230 u87 87),(R (R Z2271 u100 100) u106 106),(R u63 Z3235 63),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4122,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1282 u73 73) u81 81),Z2332,Z3318⟩,⟨Z522,Z1429,(R (R Z2646 u99 99) u113 113),Z3591⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R Z1628 u31 31),(R Z2884 u55 55),Z3813⟩,⟨(R u18 Z1089 18),(R Z2086 u33 33),(R Z3094 u59 59),Z3937⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4154,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1325 82),(R (R Z2381 u102 102) u106 106),Z3392⟩,⟨Z574,(R (R Z1469 u31 31) u61 61),(R (R Z2696 u100 100) u114 114),Z3633⟩,⟨(R u82 Z907 82),(R (R Z1769 u33 33) u39 39),(R (R Z2934 u59 59) u61 61),Z3847⟩,⟨(R u23 Z1135 23),(R Z2195 u59 59),(R u127 Z3153 127),Z4034⟩⟩,⟨⟨Z363,Z1370,Z2456,Z3465⟩,⟨(R u15 Z630 15),Z1503,Z2755,Z3718⟩,⟨(R u18 Z972 18),(R u34 Z1917 34),Z2977,Z3881⟩,⟨Z1197,Z2233,Z3210,Z4056⟩⟩,⟨⟨(R u1 Z420 1),Z1404,Z2499,Z3542⟩,⟨(R Z695 u16 16),Z1532,(R u127 Z2834 127),Z3762⟩,⟨Z1032,Z2029,(R u127 Z3051 127),Z3913⟩,⟨Z1235,Z2283,(R u127 Z3255 127),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1287 u73 73) u81 81),Z2342,Z3325⟩,⟨(R u15 Z529 15),Z1436,Z2654,Z3596⟩,⟨Z816,Z1643,Z2898,Z3826⟩,⟨(R u82 Z1103 82),(R u34 Z2122 34),Z3106,Z3945⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4158,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1332 82),(R u63 (R u15 Z2392 15) 63),Z3415⟩,⟨Z603,Z1478,Z2706,Z3641⟩,⟨(R u23 Z922 23),(R u34 Z1803 34),Z2945,Z3858⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R (R Z2218 u99 99) u105 105),(R u127 Z3163 127),Z4040⟩⟩,⟨⟨Z387,(R Z1388 u95 95),Z2462,Z3491⟩,⟨(R u15 Z634 15),Z1510,Z2762,Z3724⟩,⟨(R u18 Z984 18),(R u34 Z1924 34),(R Z2991 u50 50),Z3885⟩,⟨Z1222,Z2240,Z3221,Z4062⟩⟩,⟨⟨(R u1 Z426 1),Z1413,Z2594,Z3560⟩,⟨Z707,Z1536,(R u127 (R u103 Z2846 103) 127),Z3773⟩,⟨Z1043,(R u103 Z2045 103),(R u127 Z3061 127),Z3917⟩,⟨Z1245,(R Z2300 u61 61),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R u97 Z4092 97)⟩⟩⟩,⟨⟨⟨⟨Z184,Z4132,Z184,Z184⟩,(R u18 Z1297 18),Z2354,Z3333⟩,⟨Z536,Z1440,Z2665,Z3613⟩,⟨Z822,(R (R Z1654 u95 95) u128 128),(R Z2907 u128 128),Z3830⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),Z3117,Z3951⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z4162,(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,Z1344,(R u127 Z2411 127),Z3445⟩,⟨Z614,(R Z1494 u95 95),(R (R Z2726 u55 55) u61 61),Z3665⟩,⟨(R u23 Z935 23),(R u34 Z1814 34),(R (R Z2962 u105 105) u113 113),Z3866⟩,⟨(R u23 Z1184 23),(R (R Z2222 u99 99) u105 105),Z3177,Z4046⟩⟩,⟨⟨Z403,(R Z1393 u95 95),Z2472,Z3498⟩,⟨Z654,Z1515,(R Z2778 u50 50),Z3739⟩,⟨(R u82 Z1000 82),(R u103 (R Z2008 u101 101) 103),Z3004,Z3901⟩,⟨Z1226,Z2255,(R Z3225 u128 128),Z4068⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u106 106),Z1420,(R (R Z2619 u55 55) u59 59),Z3575⟩,⟨Z720,Z1541,Z2871,Z3789⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R Z2063 u100 100) u102 102),Z3071,Z3925⟩,⟨Z1254,(R (R Z2324 u101 101) u105 105),(R u63 Z3268 63),(R u97 Z4100 97)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4119,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1265,Z2329,(R u63 Z3273 63)⟩,⟨(R u15 Z517 15),Z1426,(R (R Z2643 u99 99) u113 113),Z3585⟩,⟨(R (R u15 Z746 15) u16 16),Z1552,(R Z2880 u55 55),Z3803⟩,⟨(R u18 Z1081 18),Z2077,Z3091,Z3934⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4139,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1319 82),(R (R Z2377 u102 102) u106 106),Z3352⟩,⟨Z565,Z1455,Z2680,Z3619⟩,⟨(R u18 Z891 18),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2921,Z3837⟩,⟨(R u82 Z1121 82),Z2185,(R Z3123 u128 128),Z3958⟩⟩,⟨⟨⟨(R u23 (R u15 Z317 15) 23),Z4167,(R u23 (R u15 Z317 15) 23),(R u23 (R u15 Z317 15) 23)⟩,(R (R Z1366 u31 31) u59 59),(R u127 (R u103 Z2425 103) 127),Z3462⟩,⟨(R u15 Z621 15),Z1500,(R (R Z2751 u101 101) u113 113),Z3704⟩,⟨(R (R (R Z966 u67 67) u81 81) u87 87),(R u34 Z1910 34),Z2968,Z3876⟩,⟨(R u23 Z1191 23),Z2229,(R Z3200 u61 61),(R u97 Z4052 97)⟩⟩,⟨⟨(R u1 Z414 1),Z1400,(R Z2484 u128 128),Z3538⟩,⟨Z678,Z1528,(R (R Z2802 u102 102) u114 114),Z3758⟩,⟨Z1023,Z2026,(R u127 Z3045 127),Z3908⟩,⟨(R Z1231 u87 87),(R (R Z2273 u100 100) u106 106),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4123,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1283 u81 81),Z2333,Z3319⟩,⟨(R u15 Z524 15),Z1430,Z2647,Z3593⟩,⟨(R (R u15 Z750 15) u31 31),(R (R Z1629 u16 16) u31 31),Z2889,Z3816⟩,⟨(R u18 Z1093 18),(R Z2088 u33 33),(R Z3096 u59 59),Z3938⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4155,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1328 82),Z2382,Z3395⟩,⟨(R Z588 u16 16),(R (R Z1470 u31 31) u61 61),(R (R Z2697 u100 100) u114 114),Z3635⟩,⟨(R u82 Z910 82),(R u34 Z1800 34),(R (R Z2935 u59 59) u61 61),Z3848⟩,⟨(R u23 Z1141 23),(R Z2196 u59 59),(R u127 Z3154 127),Z4035⟩⟩,⟨⟨(R Z374 u16 16),Z1371,(R Z2458 u16 16),Z3467⟩,⟨(R u15 Z631 15),Z1504,Z2756,Z3719⟩,⟨(R u18 Z981 18),(R u34 Z1918 34),Z2978,Z3882⟩,⟨Z1199,Z2235,Z3211,Z4059⟩⟩,⟨⟨(R u1 Z421 1),Z1407,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3543⟩,⟨Z699,Z1533,(R u127 Z2837 127),Z3763⟩,⟨(R u23 Z1037 23),Z2030,(R u127 Z3055 127),Z3914⟩,⟨Z1236,Z2294,(R u127 Z3257 127),(R u97 Z4082 97)⟩⟩⟩,⟨⟨⟨⟨Z158,Z4129,Z158,Z158⟩,(R u18 Z1290 18),Z2343,Z3327⟩,⟨(R u15 Z530 15),Z1437,Z2655,Z3598⟩,⟨Z817,Z1644,Z2901,Z3827⟩,⟨(R u82 Z1107 82),(R u34 Z2125 34),Z3111,Z3946⟩⟩,⟨⟨⟨Z287,Z4159,Z287,Z287⟩,Z1337,(R u63 Z2394 63),Z3424⟩,⟨Z604,Z1479,(R (R Z2721 u55 55) u61 61),Z3642⟩,⟨(R u23 Z924 23),(R u34 Z1810 34),(R (R Z2959 u105 105) u113 113),Z3860⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R Z2219 u105 105),(R u127 Z3164 127),Z4041⟩⟩,⟨⟨Z394,(R Z1389 u95 95),Z2465,Z3493⟩,⟨Z637,Z1512,Z2767,Z3733⟩,⟨(R u18 Z985 18),(R u103 (R (R Z2005 u99 99) u101 101) 103),Z2992,Z3886⟩,⟨Z1223,Z2241,Z3222,Z4063⟩⟩,⟨⟨Z459,Z1414,Z2598,Z3561⟩,⟨Z712,Z1538,(R u127 (R u103 Z2849 103) 127),Z3774⟩,⟨(R Z1048 u17 17),(R u103 Z2046 103),(R u127 Z3062 127),Z3918⟩,⟨Z1247,(R Z2302 u61 61),(R u63 Z3265 63),(R u97 Z4094 97)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z4135,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,(R u18 Z1299 18),Z2358,Z3335⟩,⟨Z548,Z1444,(R Z2670 u50 50),Z3614⟩,⟨Z823,(R (R Z1655 u95 95) u128 128),(R Z2909 u128 128),Z3831⟩,⟨(R u82 Z1114 82),(R u34 Z2135 34),(R Z3118 u128 128),Z3952⟩⟩,⟨⟨⟨Z300,Z4163,Z300,Z300⟩,Z1349,(R u127 Z2414 127),Z3452⟩,⟨Z615,(R Z1495 u95 95),Z2730,Z3670⟩,⟨(R u23 Z936 23),Z1872,(R (R Z2963 u105 105) u113 113),Z3868⟩,⟨(R u23 Z1186 23),Z2223,Z3196,Z4047⟩⟩,⟨⟨Z404,Z1394,Z2474,Z3500⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z1516,(R Z2779 u50 50),Z3741⟩,⟨(R u82 Z1007 82),(R u103 (R Z2009 u99 99) 103),(R (R Z3012 u106 106) u114 114),Z3902⟩,⟨Z1227,Z2256,(R Z3226 u128 128),Z4069⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),Z1421,(R (R Z2620 u55 55) u59 59),Z3577⟩,⟨Z722,Z1542,Z2872,Z3793⟩,⟨(R (R Z1074 u69 69) u81 81),Z2065,Z3085,(R u97 Z3927 97)⟩,⟨(R Z1256 u17 17),(R Z2325 u105 105),(R u63 Z3269 63),(R u97 Z4102 97)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z92 1),Z4120,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1268,Z2330,(R u63 Z3274 63)⟩,⟨(R u15 Z518 15),Z1427,(R (R Z2644 u99 99) u113 113),Z3586⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z1606,(R Z2881 u55 55),Z3806⟩,⟨(R u18 Z1083 18),Z2080,(R Z3092 u59 59),Z3935⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4140,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1322 82),(R Z2378 u106 106),Z3353⟩,⟨Z569,Z1464,Z2682,Z3620⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1754,Z2922,Z3840⟩,⟨Z1126,(R Z2191 u59 59),(R u127 Z3151 127),Z3959⟩⟩,⟨⟨(R (R (R (R Z347 u67 67) u69 69) u79 79) u87 87),(R (R Z1367 u31 31) u59 59),Z2435,Z3463⟩,⟨(R u15 Z622 15),Z1501,(R (R Z2752 u101 101) u113 113),Z3706⟩,⟨Z970,(R u34 Z1911 34),Z2969,Z3879⟩,⟨(R u23 Z1192 23),Z2230,(R Z3201 u61 61),Z4054⟩⟩,⟨⟨(R u1 Z415 1),Z1401,(R Z2485 u128 128),Z3539⟩,⟨Z681,Z1529,(R (R Z2804 u102 102) u114 114),Z3759⟩,⟨(R u23 Z1025 23),Z2027,(R u127 Z3049 127),Z3909⟩,⟨(R Z1232 u87 87),(R (R Z2275 u100 100) u106 106),(R u127 Z3253 127),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4124,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1285 u73 73) u81 81),Z2339,Z3321⟩,⟨(R u15 Z525 15),Z1432,Z2652,Z3594⟩,⟨Z814,(R (R Z1630 u16 16) u31 31),Z2892,Z3817⟩,⟨(R u18 Z1094 18),(R Z2089 u33 33),Z3101,Z3939⟩⟩,⟨⟨⟨Z249,Z4156,Z249,Z249⟩,(R u82 Z1329 82),(R u63 Z2385 63),Z3399⟩,⟨(R Z590 u16 16),(R (R Z1471 u31 31) u61 61),(R (R Z2699 u100 100) u114 114),Z3637⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1801 34),(R (R Z2938 u59 59) u61 61),Z3849⟩,⟨(R (R u23 Z1150 23) u31 31),Z2203,(R u127 Z3161 127),(R u97 Z4037 97)⟩⟩,⟨⟨(R Z377 u16 16),Z1375,(R Z2459 u16 16),Z3488⟩,⟨(R u15 Z632 15),Z1507,Z2757,Z3721⟩,⟨(R u18 Z982 18),(R u34 Z1922 34),(R Z2989 u50 50),Z3883⟩,⟨Z1200,Z2236,Z3212,Z4060⟩⟩,⟨⟨(R u1 Z423 1),Z1410,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3553⟩,⟨Z701,Z1534,(R u127 (R u103 Z2840 103) 127),Z3764⟩,⟨(R u23 Z1038 23),Z2031,(R u127 Z3056 127),Z3915⟩,⟨Z1239,(R Z2297 u61 61),(R u127 Z3258 127),(R u97 Z4084 97)⟩⟩⟩,⟨⟨⟨⟨Z159,Z4130,Z159,Z159⟩,(R u18 Z1293 18),Z2344,Z3328⟩,⟨(R u15 Z531 15),Z1438,Z2656,Z3602⟩,⟨Z819,Z1646,Z2904,Z3828⟩,⟨(R u82 Z1108 82),(R u34 Z2126 34),Z3112,(R u97 Z3948 97)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z4160,(R (R (R Z295 u66 66) u69 69) u102 102),(R (R (R Z295 u66 66) u69 69) u102 102)⟩,Z1341,(R u63 (R u15 Z2398 15) 63),Z3434⟩,⟨Z610,Z1480,(R (R Z2722 u55 55) u61 61),Z3644⟩,⟨Z926,(R u34 Z1811 34),(R Z2960 u113 113),Z3861⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R Z2220 u99 99) u105 105),(R u127 Z3165 127),Z4044⟩⟩,⟨⟨Z399,(R Z1390 u95 95),Z2466,Z3495⟩,⟨Z638,Z1513,Z2768,Z3735⟩,⟨(R u82 Z997 82),(R u103 (R (R Z2006 u99 99) u101 101) 103),Z2995,Z3895⟩,⟨Z1224,Z2242,Z3223,Z4064⟩⟩,⟨⟨(R Z484 u2 2),Z1415,(R (R Z2615 u55 55) u59 59),Z3572⟩,⟨Z713,Z1539,Z2859,Z3786⟩,⟨Z1058,(R u103 Z2047 103),(R u127 Z3063 127),Z3923⟩,⟨Z1248,Z2306,(R u63 Z3266 63),(R u97 Z4096 97)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z4136,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,(R u18 Z1303 18),Z2359,Z3337⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z1447,(R Z2671 u50 50),Z3615⟩,⟨(R Z825 u79 79),(R (R Z1656 u95 95) u128 128),(R Z2910 u128 128),Z3832⟩,⟨(R u82 Z1115 82),(R u34 Z2137 34),(R Z3119 u128 128),Z3955⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4164,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1355,(R u127 (R u103 Z2416 103) 127),Z3456⟩,⟨Z618,(R Z1496 u95 95),Z2735,Z3691⟩,⟨(R Z941 u17 17),(R (R Z1874 u33 33) u39 39),(R (R Z2964 u105 105) u113 113),Z3873⟩,⟨(R u23 Z1187 23),Z2224,Z3197,Z4048⟩⟩,⟨⟨Z405,Z1395,Z2476,Z3506⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z1525,Z2781,Z3745⟩,⟨(R u82 Z1008 82),(R u103 (R (R Z2010 u99 99) u101 101) 103),(R (R Z3015 u106 106) u114 114),Z3903⟩,⟨Z1228,Z2259,(R Z3227 u128 128),Z4070⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z1423,Z2627,Z3578⟩,⟨Z723,Z1545,Z2875,Z3794⟩,⟨(R (R (R Z1075 u69 69) u81 81) u87 87),Z2067,Z3086,Z3929⟩,⟨(R Z1259 u17 17),(R Z2326 u101 101),(R u63 Z3270 63),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4121,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1274,Z2331,Z3317⟩,⟨(R u15 Z519 15),Z1428,(R Z2645 u99 99),Z3589⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z1617,(R Z2883 u55 55),Z3810⟩,⟨(R u18 Z1087 18),Z2083,(R Z3093 u59 59),Z3936⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4153,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1323 82),(R (R Z2380 u102 102) u106 106),Z3375⟩,⟨Z573,(R Z1468 u31 31),Z2691,Z3632⟩,⟨(R u82 Z906 82),(R (R Z1768 u33 33) u39 39),(R (R Z2933 u59 59) u61 61),Z3841⟩,⟨(R u23 Z1132 23),(R Z2193 u59 59),(R u127 Z3152 127),Z3960⟩⟩,⟨⟨Z353,Z1369,Z2446,Z3464⟩,⟨Z628,Z1502,Z2753,Z3716⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),Z2971,Z3880⟩,⟨Z1196,Z2231,Z3209,Z4055⟩⟩,⟨⟨(R u1 Z417 1),Z1403,(R Z2486 u128 128),Z3540⟩,⟨(R Z694 u16 16),Z1530,(R (R Z2805 u102 102) u114 114),Z3760⟩,⟨(R u23 Z1027 23),Z2028,(R u127 Z3050 127),Z3912⟩,⟨(R Z1233 u87 87),Z2276,(R u127 Z3254 127),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4127,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1286 u73 73) u81 81),Z2341,Z3323⟩,⟨Z528,Z1433,Z2653,Z3595⟩,⟨Z815,(R (R Z1631 u16 16) u31 31),Z2897,Z3823⟩,⟨(R u18 Z1095 18),(R u34 Z2119 34),Z3105,Z3944⟩⟩,⟨⟨⟨Z261,Z4157,Z261,Z261⟩,(R u82 Z1331 82),(R u63 Z2388 63),Z3412⟩,⟨Z598,(R (R Z1473 u31 31) u61 61),Z2700,Z3639⟩,⟨Z917,(R u34 Z1802 34),Z2942,Z3854⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R Z2217 u99 99) u105 105),(R u127 Z3162 127),Z4039⟩⟩,⟨⟨(R Z378 u16 16),Z1381,(R Z2460 u16 16),Z3489⟩,⟨(R u15 Z633 15),Z1509,Z2761,Z3722⟩,⟨(R u18 Z983 18),(R u34 Z1923 34),(R Z2990 u50 50),Z3884⟩,⟨Z1202,Z2239,Z3220,Z4061⟩⟩,⟨⟨(R u1 Z424 1),Z1412,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3559⟩,⟨Z704,Z1535,(R u127 Z2843 127),Z3765⟩,⟨(R u23 Z1039 23),(R Z2034 u39 39),(R u127 Z3057 127),Z3916⟩,⟨Z1242,(R Z2299 u61 61),(R u127 Z3260 127),(R u97 Z4086 97)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z4131,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z1296 18),Z2345,Z3331⟩,⟨Z532,Z1439,Z2664,Z3603⟩,⟨Z820,Z1649,(R Z2906 u128 128),Z3829⟩,⟨(R u82 Z1109 82),(R u34 Z2128 34),Z3113,Z3950⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z4161,(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,Z1343,(R u63 (R u15 Z2401 15) 63),Z3437⟩,⟨Z612,Z1490,(R (R Z2724 u55 55) u61 61),Z3651⟩,⟨(R u23 Z934 23),(R u34 Z1812 34),(R Z2961 u105 105),Z3864⟩,⟨Z1182,(R Z2221 u99 99),(R u127 Z3166 127),Z4045⟩⟩,⟨⟨Z401,(R Z1392 u95 95),Z2468,Z3496⟩,⟨Z643,Z1514,(R Z2776 u50 50),Z3737⟩,⟨(R u82 Z998 82),(R u103 (R (R Z2007 u99 99) u101 101) 103),Z2998,Z3896⟩,⟨Z1225,Z2243,(R Z3224 u128 128),(R u97 Z4066 97)⟩⟩,⟨⟨Z497,Z1418,(R (R Z2616 u55 55) u59 59),Z3574⟩,⟨Z718,Z1540,Z2870,Z3787⟩,⟨(R (R (R Z1070 u69 69) u81 81) u87 87),Z2057,Z3068,Z3924⟩,⟨Z1251,(R (R Z2323 u101 101) u105 105),(R u63 Z3267 63),(R u97 Z4098 97)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z4137,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1306 18),Z2365,Z3339⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z1452,(R Z2673 u50 50),Z3616⟩,⟨(R Z827 u79 79),(R (R Z1657 u95 95) u128 128),(R Z2911 u128 128),Z3833⟩,⟨(R u82 Z1119 82),Z2170,(R Z3120 u128 128),Z3956⟩⟩,⟨⟨⟨(R u23 (R u15 Z308 15) 23),Z4165,(R u23 (R u15 Z308 15) 23),(R u23 (R u15 Z308 15) 23)⟩,(R (R Z1363 u31 31) u59 59),(R u127 Z2420 127),Z3458⟩,⟨(R u15 Z619 15),(R Z1497 u95 95),(R (R Z2747 u101 101) u113 113),Z3692⟩,⟨Z952,(R (R Z1875 u33 33) u39 39),Z2965,Z3874⟩,⟨(R u23 Z1189 23),Z2226,(R Z3198 u61 61),Z4049⟩⟩,⟨⟨(R u1 Z408 1),Z1398,Z2479,Z3517⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z1526,Z2788,Z3747⟩,⟨(R u82 Z1009 82),Z2011,(R (R Z3016 u106 106) u114 114),(R u97 Z3905 97)⟩,⟨(R Z1229 u87 87),Z2268,(R Z3229 u128 128),Z4073⟩⟩,⟨⟨Z512,Z1424,(R (R Z2641 u99 99) u113 113),Z3579⟩,⟨(R u15 Z735 15),Z1546,Z2877,Z3799⟩,⟨Z1076,Z2074,Z3087,Z3930⟩,⟨(R Z1260 u17 17),(R (R Z2327 u101 101) u105 105),(R u63 Z3271 63),Z4115⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
