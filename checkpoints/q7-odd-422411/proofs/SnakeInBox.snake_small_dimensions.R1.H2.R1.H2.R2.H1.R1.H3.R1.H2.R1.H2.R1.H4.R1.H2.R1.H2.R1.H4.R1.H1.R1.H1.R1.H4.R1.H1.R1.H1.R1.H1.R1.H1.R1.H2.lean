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
private def s2094442 : Store4 := (node (node (node (node (node (lf 155655) (lf 48934106587159) (lf 1523770) (lf 155655)) (node (lf 85232590957988797898440714) (lf 64329148424243) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106114751766673) (lf 3375385) (lf 106114751766673) (lf 106114751766673)) (node (lf 1126003273486385306) (lf 3162467) (lf 1126003273486385306) (lf 1126003273486385306))) (node (node (lf 9887797121270329483274) (lf 1794139) (lf 2031736) (lf 9887797121270329483274)) (node (lf 106113677893785) (lf 138555110105268) (lf 106113677893785) (lf 106113677893785)) (node (lf 133053122248883) (lf 3309861) (lf 133053122248883) (lf 133053122248883)) (node (lf 103916399599773) (lf 3449251) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 1812127763) (lf 68725987057693) (lf 1812127763) (lf 1812127763)) (node (lf 7046832169) (lf 16980598971) (lf 7046832169) (lf 7046832169)) (node (lf 1396146674501828630) (lf 3440961) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 178126521466952) (lf 117657408552976) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 1253401) (lf 2040041) (lf 1253401) (lf 1253401)) (node (lf 11611234445) (lf 3162371) (lf 11611234445) (lf 11611234445)) (node (lf 101717107974297) (lf 3359063) (lf 101717107974297) (lf 101717107974297)) (node (lf 1818766) (lf 105563585773596) (lf 1818766) (lf 1818766)))) (node (node (node (lf 4764803079) (lf 1540278906820018198) (lf 136351925076026) (lf 4764803079)) (node (lf 51131384569883) (lf 1126035163149394098) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953460881) (lf 3244315) (lf 12953460881) (lf 12953460881)) (node (lf 68723570860061) (lf 3285391) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 139279) (lf 1558296054712582170) (lf 133055269191766) (lf 139279)) (node (lf 1008911880453062800) (lf 16577880247) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7852171315) (lf 3277107) (lf 7852171315) (lf 7852171315)) (node (lf 106115557073053) (lf 3219847) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 10182981059645553156114) (lf 1843423) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 15637749927) (lf 2056379) (lf 15637749927) (lf 15637749927)) (node (lf 1107986675685277846) (lf 3178821) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 5436416009) (lf 138548129792016) (lf 5436416009) (lf 5436416009))) (node (node (lf 119307817394327) (lf 2048236) (lf 119307817394327) (lf 119307817394327)) (node (lf 15906218125) (lf 3293443) (lf 15906218125) (lf 15906218125)) (node (lf 101717107875993) (lf 3539287) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843409) (lf 123155772080156) (lf 1843409) (lf 1843409)))) (node (node (node (lf 4764917767) (lf 53332287348821) (lf 123158187999296) (lf 4764917767)) (node (lf 103914654638235) (lf 68727597867123) (lf 103914654638235) (lf 103914654638235)) (node (lf 63225610002451) (lf 3359007) (lf 63225610002451) (lf 63225610002451)) (node (lf 68723839311901) (lf 3424627) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 44533509398543) (lf 1810525) (lf 136354072559706) (lf 44533509398543)) (node (lf 12081004712) (lf 1693419988130267224) (lf 12081004712) (lf 12081004712)) (node (lf 12416622771) (lf 3424567) (lf 12416622771) (lf 12416622771)) (node (lf 175926223011896) (lf 3539325) (lf 175926223011896) (lf 175926223011896))) (node (node (lf 1677910023) (lf 193520556802136) (lf 1677910023) (lf 1677910023)) (node (lf 1417261) (lf 1711436585662906428) (lf 1417261) (lf 1417261)) (node (lf 35737953558569) (lf 3293509) (lf 35737953558569) (lf 35737953558569)) (node (lf 5436448843) (lf 1245208) (lf 5436448843) (lf 5436448843))) (node (node (lf 1946378259) (lf 1941613) (lf 1946378259) (lf 1946378259)) (node (lf 319503) (lf 3514795) (lf 319503) (lf 319503)) (node (lf 106115288604825) (lf 3539291) (lf 106115288604825) (lf 106115288604825)) (node (lf 63227757748243) (lf 102266795671606) (lf 63227757748243) (lf 63227757748243)))) (node (node (node (lf 11275534473) (lf 66526426882073) (lf 1753174) (lf 11275534473)) (node (lf 19193348118) (lf 13724936101522781667380) (lf 19193348118) (lf 19193348118)) (node (lf 133602945179827) (lf 3490079) (lf 133602945179827) (lf 133602945179827)) (node (lf 106115557187757) (lf 3342709) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 114910844690577) (lf 53332555816989) (lf 138553498501216) (lf 114910844690577)) (node (lf 3288670247) (lf 1121531563521802424) (lf 3288670247) (lf 3288670247)) (node (lf 16443187381) (lf 3522875) (lf 16443187381) (lf 16443187381)) (node (lf 106115490054304) (lf 100065222246416) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 5838659603) (lf 2015464) (lf 5838659603) (lf 5838659603)) (node (lf 7315365933) (lf 1139548160517701820) (lf 7315365933) (lf 7315365933)) (node (lf 66524816023605) (lf 3342663) (lf 66524816023605) (lf 66524816023605)) (node (lf 7315496973) (lf 136349643374616) (lf 7315496973) (lf 7315496973))) (node (node (lf 6107127827) (lf 15839592656) (lf 6107127827) (lf 6107127827)) (node (lf 4362477609) (lf 3457297) (lf 4362477609) (lf 4362477609)) (node (lf 1414163272303001626) (lf 3440993) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 7852466261) (lf 119858981978166) (lf 7852466261) (lf 7852466261))))) (node (node (node (node (lf 141838208024582) (lf 1540279456911474758) (lf 117660227125306) (lf 141838208024582)) (node (lf 120409073885339) (lf 1666395641519816754) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953460909) (lf 3424537) (lf 12953460909) (lf 12953460909)) (node (lf 1126002723126591642) (lf 3211625) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 11543904397) (lf 51133398212635) (lf 2064508) (lf 11543904397)) (node (lf 106113677893777) (lf 2040055) (lf 106113677893777) (lf 106113677893777)) (node (lf 133053390684339) (lf 3326245) (lf 133053390684339) (lf 133053390684339)) (node (lf 139100906021037) (lf 3506553) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 5570224147) (lf 123160135155868) (lf 5570224147) (lf 5570224147)) (node (lf 3825541129) (lf 2056435) (lf 3825541129) (lf 3825541129)) (node (lf 1396146674501730326) (lf 3506497) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 179225227747334) (lf 119856431841296) (lf 179225227747334) (lf 179225227747334))) (node (node (lf 10330573011789929414664) (lf 1908905) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15906218155) (lf 3187075) (lf 15906218155) (lf 15906218155)) (node (lf 106115288719529) (lf 3408215) (lf 106115288719529) (lf 106115288719529)) (node (lf 1712209) (lf 1277980) (lf 1712209) (lf 1712209)))) (node (node (node (lf 1543626759) (lf 135254830153943) (lf 138550948364346) (lf 1543626759)) (node (lf 10478164998020038606868) (lf 1126035163149394098) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 864788446778294416) (lf 3326235) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 35738221977629) (lf 3482023) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 122891) (lf 1558295504352788506) (lf 136353804124246) (lf 122891)) (node (lf 160532187676712) (lf 2023639) (lf 160532187676712) (lf 160532187676712)) (node (lf 7852204085) (lf 3309875) (lf 7852204085) (lf 7852204085)) (node (lf 9298010295745849426076) (lf 3375485) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 99516339658901) (lf 1827035) (lf 99516339658901) (lf 99516339658901)) (node (lf 1400875) (lf 68727329235005) (lf 1400875) (lf 1400875)) (node (lf 1107986675685179542) (lf 3195205) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5973286921) (lf 85772107743256) (lf 5973286921) (lf 5973286921))) (node (node (lf 101715631349909) (lf 16779149482) (lf 101715631349909) (lf 101715631349909)) (node (lf 401447) (lf 3326211) (lf 401447) (lf 401447)) (node (lf 136901614297241) (lf 3359067) (lf 136901614297241) (lf 136901614297241)) (node (lf 1712273) (lf 133051376877596) (lf 1712273) (lf 1712273)))) (node (node (node (lf 4765048839) (lf 53332287348809) (lf 133053792796736) (lf 4765048839)) (node (lf 121506840682651) (lf 66528306159701) (lf 121506840682651) (lf 121506840682651)) (node (lf 11289920813158069854226) (lf 3408159) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 68723570810909) (lf 3506547) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 10035389090457605750796) (lf 53332555817045) (lf 138553095848026) (lf 10035389090457605750796)) (node (lf 1368103) (lf 1693419988130136120) (lf 1368103) (lf 1368103)) (node (lf 12685058227) (lf 3506487) (lf 12685058227) (lf 12685058227)) (node (lf 175926223011888) (lf 3383707) (lf 175926223011888) (lf 175926223011888))) (node (node (lf 3691192343) (lf 193520556802128) (lf 3691192343) (lf 3691192343)) (node (lf 4094042157) (lf 1711436585126035516) (lf 4094042157) (lf 4094042157)) (node (lf 35737953558553) (lf 3342661) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241787981) (lf 117657945423896) (lf 6241787981) (lf 6241787981))) (node (node (lf 3959660571) (lf 200118431744044) (lf 3959660571) (lf 3959660571)) (node (lf 1360113478563840014) (lf 3547567) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 136902151184537) (lf 3318163) (lf 136902151184537) (lf 136902151184537)) (node (lf 12470512453668838203410) (lf 105565330604086) (lf 12470512453668838203410) (lf 12470512453668838203410)))) (node (node (node (lf 2885787659) (lf 66526963769429) (lf 1785946) (lf 2885787659)) (node (lf 19193348110) (lf 136905641320629) (lf 19193348110) (lf 19193348110)) (node (lf 133603213615283) (lf 3522847) (lf 133603213615283) (lf 133603213615283)) (node (lf 106115557187741) (lf 3252619) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 7674638247921714299016) (lf 68725718605853) (lf 136355683172466) (lf 7674638247921714299016)) (node (lf 3825541159) (lf 1121531562716496056) (lf 3825541159) (lf 3825541159)) (node (lf 16443220149) (lf 3350935) (lf 16443220149) (lf 16443220149)) (node (lf 106115489988768) (lf 102264245534736) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 5838921751) (lf 16510681254) (lf 5838921751) (lf 5838921751)) (node (lf 7315234829) (lf 2056415) (lf 7315234829) (lf 7315234829)) (node (lf 66524816023577) (lf 3342667) (lf 66524816023577) (lf 66524816023577)) (node (lf 1818832) (lf 138548666662936) (lf 1818832) (lf 1818832))) (node (node (lf 3959644171) (lf 15839396016) (lf 3959644171) (lf 3959644171)) (node (lf 4362477585) (lf 3178773) (lf 4362477585) (lf 4362477585)) (node (lf 1414163272302936090) (lf 3490145) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6241820693) (lf 123157516910646) (lf 6241820693) (lf 6241820693))))) (node (node (node (node (lf 1006706695) (lf 1540279456911474710) (lf 119859250413626) (lf 1006706695)) (node (lf 14631010459) (lf 1666395641519685682) (lf 14631010459) (lf 14631010459)) (node (lf 106114751733905) (lf 3490073) (lf 106114751733905) (lf 106114751733905)) (node (lf 1548349) (lf 3244397) (lf 1548349) (lf 1548349))) (node (node (lf 1171471) (lf 1558296054712647754) (lf 119861129461846) (lf 1171471)) (node (lf 106113677861009) (lf 16712130743) (lf 106113677861009) (lf 106113677861009)) (node (lf 1482805) (lf 3522863) (lf 1482805) (lf 1482805)) (node (lf 139100906021021) (lf 3539321) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 3422773267) (lf 1135030266232520860) (lf 3422773267) (lf 3422773267)) (node (lf 7046897705) (lf 16846315707) (lf 7046897705) (lf 7046897705)) (node (lf 1396146124410372118) (lf 3522881) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 5436416071) (lf 133050571571216) (lf 5436416071) (lf 5436416071))) (node (node (lf 10330573028832560988180) (lf 16712016041) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12685025453) (lf 3227907) (lf 12685025453) (lf 12685025453)) (node (lf 106115288719513) (lf 3424599) (lf 106115288719513) (lf 106115288719513)) (node (lf 53331750395921) (lf 117658213859356) (lf 53331750395921) (lf 53331750395921)))) (node (node (node (lf 2617368583) (lf 135254830145686) (lf 1572928) (lf 2617368583)) (node (lf 10478164998020038606860) (lf 137455464243378) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466419) (lf 3391773) (lf 1466419) (lf 1466419)) (node (lf 68723839311925) (lf 3359091) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 122887) (lf 122610379350171) (lf 138552827412566) (lf 122887)) (node (lf 1417385) (lf 2023607) (lf 1417385) (lf 1417385)) (node (lf 4094074901) (lf 3326259) (lf 4094074901) (lf 4094074901)) (node (lf 9298023808193998979228) (lf 3391869) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 1237015) (lf 1827031) (lf 1237015) (lf 1237015)) (node (lf 12550774955) (lf 1711436585663037532) (lf 12550774955) (lf 12550774955)) (node (lf 1515577) (lf 3227973) (lf 1515577) (lf 1515577)) (node (lf 7047028745) (lf 100065759117336) (lf 7047028745) (lf 7047028745))) (node (node (lf 119307817394325) (lf 16779149482) (lf 119307817394325) (lf 119307817394325)) (node (lf 401423) (lf 3350935) (lf 401423) (lf 401423)) (node (lf 106115288703129) (lf 3391835) (lf 106115288703129) (lf 106115288703129)) (node (lf 50033618231379) (lf 136349911810076) (lf 50033618231379) (lf 50033618231379)))) (node (node (node (lf 13745036271623) (lf 66526963769431) (lf 136352327729216) (lf 13745036271623)) (node (lf 121508719763613) (lf 68727597867061) (lf 121508719763613) (lf 121508719763613)) (node (lf 11289920815357093109778) (lf 3440927) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 68723570745373) (lf 3539315) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 10035389090457605750792) (lf 53332555817037) (lf 133055940280416) (lf 10035389090457605750792)) (node (lf 12282306727) (lf 1693419987324829752) (lf 12282306727) (lf 12282306727)) (node (lf 16443154611) (lf 3522871) (lf 16443154611) (lf 16443154611)) (node (lf 175926222979120) (lf 83572547584016) (lf 175926222979120) (lf 175926222979120))) (node (node (lf 5838675991) (lf 193520556769360) (lf 5838675991) (lf 5838675991)) (node (lf 7315267629) (lf 1139548161054703804) (lf 7315267629) (lf 7315267629)) (node (lf 66524816023607) (lf 3162439) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315529805) (lf 119856968712216) (lf 7315529805) (lf 7315529805))) (node (node (lf 6107144219) (lf 2072813) (lf 6107144219) (lf 6107144219)) (node (lf 1450033) (lf 3383707) (lf 1450033) (lf 1450033)) (node (lf 136901614182553) (lf 3375457) (lf 136901614182553) (lf 136901614182553)) (node (lf 6241820755) (lf 1490998) (lf 6241820755) (lf 6241820755)))) (node (node (node (lf 1812062219) (lf 66526963769417) (lf 1835104) (lf 1812062219)) (node (lf 19193315342) (lf 136355885498548) (lf 19193315342) (lf 19193315342)) (node (lf 133603213631667) (lf 3178789) (lf 133603213631667) (lf 133603213631667)) (node (lf 139101174472891) (lf 3375481) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 1812111379) (lf 68725987057749) (lf 138554706460786) (lf 1812111379)) (node (lf 3825606697) (lf 2072827) (lf 3825606697) (lf 3825606697)) (node (lf 9002857885867424759956) (lf 3375425) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 106115221553312) (lf 105562780467216) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 118209782161559) (lf 1908841) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879686315) (lf 2023647) (lf 11879686315) (lf 11879686315)) (node (lf 66524279021593) (lf 3277139) (lf 66524279021593) (lf 66524279021593)) (node (lf 1704078) (lf 100066027552796) (lf 1704078) (lf 1704078))) (node (node (lf 6107127819) (lf 15570960560) (lf 6107127819) (lf 6107127819)) (node (lf 35737416605713) (lf 3277077) (lf 35737416605713) (lf 35737416605713)) (node (lf 1126003273486450858) (lf 3514795) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7852433429) (lf 136351656640566) (lf 7852433429) (lf 7852433429))))) (node (node (node (node (lf 2617319431) (lf 1540279456911376406) (lf 123157785346106) (lf 2617319431)) (node (lf 1286173) (lf 137455464251635) (lf 1286173) (lf 1286173)) (node (lf 12953460905) (lf 3522841) (lf 12953460905) (lf 12953460905)) (node (lf 68723839311931) (lf 3309933) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 1140973579) (lf 1558296054712647706) (lf 123159664394326) (lf 1140973579)) (node (lf 1008894837687255184) (lf 2023667) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 3825639475) (lf 3162419) (lf 3825639475) (lf 3825639475)) (node (lf 106115557138589) (lf 3187075) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 5570256915) (lf 138553499295900) (lf 5570256915) (lf 5570256915)) (node (lf 11879653543) (lf 2056411) (lf 11879653543) (lf 11879653543)) (node (lf 1107986675685277862) (lf 3547567) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 7047094345) (lf 136349106503696) (lf 7047094345) (lf 7047094345))) (node (node (lf 10330573028832560988168) (lf 16712016041) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 15906349229) (lf 3260675) (lf 15906349229) (lf 15906349229)) (node (lf 136902151184567) (lf 3490135) (lf 136902151184567) (lf 136902151184567)) (node (lf 53331750363153) (lf 119857237147676) (lf 53331750363153) (lf 53331750363153)))) (node (node (node (lf 4764852231) (lf 1777753) (lf 119859653066816) (lf 4764852231)) (node (lf 88521223397525) (lf 2007157) (lf 88521223397525) (lf 88521223397525)) (node (lf 63225878470707) (lf 3522845) (lf 63225878470707) (lf 63225878470707)) (node (lf 68723839311917) (lf 3391859) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 1179791) (lf 137453853442267) (lf 123159932829786) (lf 1179791)) (node (lf 1482921) (lf 2039929) (lf 1482921) (lf 1482921)) (node (lf 7852236853) (lf 3359031) (lf 7852236853) (lf 7852236853)) (node (lf 1581121) (lf 3416479) (lf 1581121) (lf 1581121))) (node (node (lf 1677910035) (lf 1843297) (lf 1677910035) (lf 1677910035)) (node (lf 12483657899) (lf 1711436585663037500) (lf 12483657899) (lf 12483657899)) (node (lf 35737953558581) (lf 3260741) (lf 35737953558581) (lf 35737953558581)) (node (lf 181424519471114) (lf 102264782405656) (lf 181424519471114) (lf 181424519471114))) (node (node (lf 1269787) (lf 2048170) (lf 1269787) (lf 1269787)) (node (lf 352271) (lf 3449251) (lf 352271) (lf 352271)) (node (lf 136901614280857) (lf 3440987) (lf 136901614280857) (lf 136901614280857)) (node (lf 63228026216531) (lf 138548935098396) (lf 63228026216531) (lf 63228026216531)))) (node (node (node (lf 22541666230281) (lf 53332287348761) (lf 138551351017536) (lf 22541666230281)) (node (lf 8117414155484147122316) (lf 13724918087124272185396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 102816619602099) (lf 3473695) (lf 102816619602099) (lf 102816619602099)) (node (lf 106115557187765) (lf 3309941) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 97317584773263) (lf 68725987057755) (lf 136354475212896) (lf 97317584773263)) (node (lf 1384489) (lf 1121531563521933496) (lf 1384489) (lf 1384489)) (node (lf 12685090997) (lf 3391803) (lf 12685090997) (lf 12685090997)) (node (lf 106115490054320) (lf 85771570872336) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 47832447000599) (lf 2900067) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009357) (lf 1139548161054572732) (lf 4094009357) (lf 4094009357)) (node (lf 66524279136281) (lf 3211591) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241755149) (lf 123155503644696) (lf 6241755149) (lf 6241755149))) (node (node (lf 50031738724379) (lf 1941677) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362477613) (lf 3244301) (lf 4362477613) (lf 4362477613)) (node (lf 1531963) (lf 3408225) (lf 1531963) (lf 1531963)) (node (lf 5704933397) (lf 117659958689846) (lf 5704933397) (lf 5704933397)))) (node (node (node (lf 5033385995) (lf 66526963769369) (lf 1982578) (lf 5033385995)) (node (lf 88521223381137) (lf 138554908754100) (lf 88521223381137) (lf 88521223381137)) (node (lf 102266796671155) (lf 3227941) (lf 102266796671155) (lf 102266796671155)) (node (lf 103916399665309) (lf 3424633) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 3422724115) (lf 68725987057741) (lf 138555109113976) (lf 3422724115)) (node (lf 3288670217) (lf 16980599003) (lf 3288670217) (lf 3288670217)) (node (lf 1499191) (lf 3408193) (lf 1499191) (lf 1499191)) (node (lf 630857) (lf 1179664) (lf 630857) (lf 630857))) (node (node (lf 14362542231) (lf 197919140020264) (lf 14362542231) (lf 14362542231)) (node (lf 12684992683) (lf 16779231454) (lf 12684992683) (lf 12684992683)) (node (lf 106115288719541) (lf 3342675) (lf 106115288719541) (lf 106115288719541)) (node (lf 14899871886) (lf 102265050841116) (lf 14899871886) (lf 14899871886))) (node (node (lf 6107389979) (lf 1990771) (lf 6107389979) (lf 6107389979)) (node (lf 35737416572945) (lf 3326229) (lf 35737416572945) (lf 35737416572945)) (node (lf 1126003273486450842) (lf 3539297) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1761367) (lf 138550679928886) (lf 1761367) (lf 1761367))))))
set_option maxRecDepth 65536 in
private def p2094442 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf4188c3b30621 0x110e03f80988883 0xd12222c4310812 0xbc41a1434585e6) (w 0x5fa223c319036a 0xe841cf444980de 0xde2226c3410897 0xe7e1cf844f8742)) (q (w 0xdd2228c31106e9 0xe7c15944538766 0xc6e179831a88ab 0xc9a22bc07f0135) (w 0x4e41504327874e 0x11260c284488273 0x9a222cc0530139 0x110404e445b84ea))) (q (q (w 0x5b4058445d8366 0x694160817e88bf 0xdee1be837a88c3 0xbbc19844638686) (w 0xcc6228825285df 0xcfe1d683af067d 0xdd41b5c3b306d5 0x119e041841a88cb)) (q (w 0x100219bc3af066d 0xbb41a9446988ce 0x117a235c3230382 0xecc197445f82e2) (w 0x11be22682b288db 0xcca238c46d0679 0xe841b2447385e2 0xd8223bc31508eb)))) (q (q (q (w 0x11e61ce83618766 0xc9223dc2ef0629 0x8541fe432585e6 0xdd223ec3fb07ee) (w 0xebc1d6447f86c2 0xbc61788318875b 0x70218cc0c90161 0xbb419144818692)) (q (w 0x3740be42ed8156 0x6ca0bec199036e 0xebc1b6432388c6 0x12160f782268907) (w 0x10ba223c4470139 0xfa61f484390476 0x9b606f80e704d9 0xe321c8c3a10721))) (q (q (w 0x4dc0d5438d8766 0x4c409b817e8767 0x4de1d382e08263 0x121e0558003063a) (w 0xaca149c2930565 0xebc1c74489843e 0xb8c1708002871f 0xbd4197814085c3)) (q (w 0x54c0aa83d885c7 0xbce179833882a7 0x122217ac27105a5 0x5540da433982ae) (w 0x122e1cf82b48913 0x1236147818505ad 0x123e20681550841 0xaca248c163036d))))) (q (q (q (q (w 0x7a40ed44938432 0x125e1648268892b 0x70400181370691 0xd260cc8180826f) (w 0x942235c46b0155 0xa41dc43238646 0x126e22882508933 0x15404c449d8132)) (q (w 0x12860c4817a893f 0xb14251c11d0519 0x12961d78312858b 0x5e00b815d00cd) (w 0x5760a0847b0139 0x6c2253c1910361 0x92424a446f88de 0x12a605081b8892b))) (q (q (w 0xada1b6c4a506d9 0x97413e44a58546 0x12ae0da82b501ea 0x114412a44ad82b6) (w 0x12c60398098895f 0x942114c2370451 0xd6a232c22708ca 0xc0e782eb0676)) (q (w 0xd6e2398366839f 0x942239c47b0281 0x2721b2c365089e 0x262227c20508ee) (w 0x98c12d44af895e 0x66c254425b816a 0xd4e1a981c08967 0x5041288453065d)))) (q (q (q (w 0xcfe19f82d2865f 0x129a1b3c37d06cd 0xcd2229c37f068a 0x6240bc4335868e) (w 0x12d602d809882f3 0x46614d81190511 0x7021a6c34d0381 0x4d4150435186a2)) (q (w 0x502150c287051a 0x114c12844b780b6 0x12e60b382b888a7 0xb1225dc24d03b5) (w 0xb0c13542c58552 0x8be125822e84d7 0xa174c2e90005 0xb9400142eb85d6))) (q (q (w 0xe173800285cb 0x2aa173c31d0155 0xc84055431d863e 0xc7e1a581c08157) (w 0xc320e0c34f0381 0xe84181430d875e 0xbe61c582f88607 0xc1a182c37d0609)) (q (w 0xd1c1874307868e 0xc861d38380861f 0xc7a1a3c3a706a9 0xe6c172431f8752) (w 0xc761cd831c85cb 0xa1a5c39b0699 0xe240e040038712 0xba61b982e88383)))))) (q (q (q (q (q (w 0xbfa1a6c37306a1 0xcec18542ff8676 0xcb619d832c8617 0x8ba175c33b05d5) (w 0x1dc0bc422f858e 0xcae174832a82f3 0xcee15984790409 0xbaa1a7c0750969)) (q (w 0x63c176435180b2 0xcfe19f81b286ab 0x9740da844d0569 0xdce13d827901ea) (w 0xcfa1bec075093d 0x9e413e827101ea 0x67416c427184c2 0x9e602d8446833b))) (q (q (w 0x89a19dc0570675 0xcfe16881790502 0xb5a13bc27704f5 0x55c19d42d7834a) (w 0x6c424682b28677 0xda41b08345073a 0xe2615682de8703 0xe1e139834d070d)) (q (w 0xcf425640d981b2 0xe2e18a83110896 0xe6e08181990375 0xae21d0c06f0131) (w 0x1dc19f43a7851e 0x8ec11340778476 0xe14139423b80ea 0xcfe08481ba84e7)))) (q (q (q (w 0xac415a812b0531 0x81c02181f28257 0xa9c12c40438406 0xb3c06a81b28533) (w 0x118c12842a7831e 0xa3c14443858362 0xebe19880988753 0x664226c0cd0301)) (q (w 0x123608481bc88c7 0xb440a6828f0949 0xddc1a283ad0362 0x9c40f1825306fe) (w 0x59c0db427184c2 0x12fe10782b8897b 0xa7a260c2a305bd 0x5cc15d44c3826a))) (q (q (w 0x13160c381b082e7 0x131e0cf811702fd 0xb7a031c04900c5 0x78c13e44c98592) (w 0xa6c08d828a8997 0x13360cc81b68537 0x70a03bc18900ed 0xbac0e78359037e)) (q (w 0x89c008801f0082 0x7e1028203044a 0x5fa020c0e3019d 0x440e140cf8276) (w 0x6fe10282030023 0xb4200fc1ef003d 0xe7c12841cf8522 0x89602d809c8407))))) (q (q (q (q (w 0xa5a175c1670371 0x7e41acc34d072e 0x4be16982cd025e 0xdd41b0836b003d) (w 0x98412c401f84a2 0xe5a12cc2dd03f3 0xa3c1424397869a 0x9940ba82ba873f)) (q (w 0x7bc10242658546 0x1346148846e899f 0x113e02a81ef089d 0x572269c0550139) (w 0xa7c15b44d580a6 0xb0e16182de89af 0x114a15dc2a50575 0x90419144538482))) (q (q (w 0x56c1fe44d98322 0x87c0ad838489b7 0x1e403e82e8870b 0x3dc07c80aa89bb) (w 0x4ae1cb812a89bf 0x41608281710379 0x69c0b6c16d0371 0x13861ba8250872f)) (q (w 0xb7a271c0750135 0x4d408f44e5858e 0x9a208fc28d050e 0xb7a020c26f0082) (w 0xbdc0104269857a 0x63c235402185ca 0xa1e02d820484df 0x6720aec05b02b9)))) (q (q (q (w 0x7bc232419d8582 0x4e609c828885ef 0xfba101c2030565 0x10ca273c2370472) (w 0x139e27383e70482 0x13a61e482910789 0x104a1b2c365099d 0x139c1f444eb8516)) (q (w 0xcee10c833a87d3 0x133216cc23105b1 0x59c15d44e782ce 0x85410c83d689db) (w 0xf6410b843689df 0x87c1e944ef89de 0x13be277842b084e 0x118a091c123028d))) (q (q (w 0x2841cb42c98592 0x4160528104872f 0x82a08cc2a50231 0xa8c0fc420b849a) (w 0xa8e12584e483f3 0x82a231c2a50971 0x4d40a4420b8556 0x109a152c2a5056e)) (q (w 0xaae21a842f099e 0x10a621482910859 0x7a60f581e9014d 0x67221ac10309cd) (w 0x41c248419d84ea 0x4e608e81388923 0xa2e08e82a90515 0x133a25cc1170161))))))) (q (q (q (q (q (q (w 0x68425c44e580aa 0xb52273c1830302 0x133a14ec29d0582 0x45c14f42d58432) (w 0x2d425c44f1823a 0x13ce15681490296 0x5021d4c3a905a1 0x84423544f5821e)) (q (w 0x35c06181cb08d7 0x6d412a825303ae 0xdd401980350366 0xc5c18882f9067a) (w 0x115c03983e68067 0x14c1e940358136 0x8e420d40c380b6 0x100a06bc3e3083a))) (q (q (w 0xfda0e5c3cf00aa 0x30e06183cd00aa 0x50a0ebc1eb04f9 0xac17442f980b6) (w 0xa5c196839885d3 0x12fa089c1290226 0xc5e1688251051e 0x26a0ddc1010375)) (q (w 0xfde03f832d8052 0xd5225fc23d0699 0x8f41a94355831a 0x8fc25f44f7847e) (w 0x129613084a4897f 0xf92139c31d04e5 0xeb41d4431d80e6 0x13e60d480b08753)))) (q (q (q (w 0x8dc1d741a7834e 0x4240eb44fb80fe 0x9de081827683af 0x95e173832104ad) (w 0x2ac173c02d05d1 0x96e156825a85d3 0xc8611b849b07ed 0x76400d80db0041)) (q (w 0x5ec169804f00a2 0xbcc1d684b1011a 0xdfc1bb831b061e 0xfba00dc0730312) (w 0x452010c3eb0522 0x8dc21840518656 0x92c218408d887e 0xdd4128823701b7))) (q (q (w 0x10fc1fe82250622 0x89411b849a82f7 0x54407e80aa83b3 0x3f60d881b3029e) (w 0x63417680ff0065 0x13dc25f80fd031e 0xc441ba833d04a6 0xc441124033844a)) (q (w 0x3ec24440fd867a 0xc3c0ec840e861f 0x92c01483f501fa 0x554014827881fb) (w 0x3f420b83ff01f6 0x3f4014817a81fb 0x53c0a8826e81fb 0xcc223845d03ca))))) (q (q (q (q (w 0x10fc07d802900b6 0x84c108847d082a 0xce0ff80fd042a 0xfe20ecc1ef0509) (w 0x2cc079426f8496 0x1340c0814b0196 0x26c04e818500de 0xd14192831b0366)) (q (w 0x1172059c2dd05b6 0xa4416580430022 0x9741ae83570562 0x79c13e81c1063e) (w 0x8fc11e823703c6 0xdfc1d2825104aa 0xa407d80b306d2 0x7c08e84128023))) (q (q (w 0xb7404e804d0292 0x8dc128837f0636 0x10e1258029081e 0x3ec05940118022) (w 0x8dc128837f0052 0x4420a824b0862 0xd1c0f781be8023 0x10cc11984810256)) (q (w 0x74c13e824b04ba 0x94412a81e303ce 0x2cc1b4837f074a 0x105c21f802901f6) (w 0x8dc20d40118022 0x42c06e84e68197 0x92c06540f385b6 0xa4059837f04a2)))) (q (q (q (w 0x46211801101ea 0x460088043082d 0x44021c2150841 0xb2c12840b38066) (w 0xdd4085c2b30362 0xc54188844b067a 0xcf41ce810a837f 0x42e199846d06f6)) (q (w 0x134423782950229 0x5fc00181850652 0x74006810d008a 0x12d417c814100de) (w 0x6fc085805b044a 0xb6c0bb83b902aa 0xe10a83bd0792 0x8dc00f84a30789))) (q (q (w 0x9e616e82db0786 0x85400182958496 0x2ce05983c9078e 0xcc001c003078d) (w 0x78c079827c8067 0xad412a806f04ba 0xc44225837b0136 0x6d419e83410686)) (q (w 0x53410a80fb0052 0x38404b40f38152 0x3cc210427d89ce 0x68416d827c8597) (w 0x5a4165840c84fb 0xce1df80b30066 0x12d412880890361 0x11b4178837b067a)))))) (q (q (q (q (q (w 0x37c0d640898666 0x2ce16d817f0306 0x78c225833d0955 0x26425783150622) (w 0xd3c125840e81bf 0x904128837f0636 0x10541f083f3042a 0xbd413d4183882e)) (q (w 0x3d41bb83ad03d6 0x9040c884d904a2 0x202165c21507ba 0x272172c2e50612) (w 0x6fc08582f901e2 0x854165815500b6 0x1d412584328217 0xfbc0aa805b01be))) (q (q (w 0x6fe10a810b07fe 0x89425a807105cd 0x53c1bf84df0636 0x90426c845304a2) (w 0x36e1a780da8597 0x137c1a681d505a5 0x6cc12984a7029e 0xc441d6833d06ea)) (q (w 0x84c10880db0626 0xff412081910596 0x60c0df843f07da 0xe8206dc033013e) (w 0x92c1f441bf809a 0xb403884868597 0x13404e80990056 0x107a015c2dd0292)))) (q (q (q (w 0xeb40e7802b023a 0x5641bf83770636 0x114c12880f901ee 0xf8c120819109b2) (w 0xb6c150402b842a 0x38c0c0407185ba 0x1084015842281ef 0x73c275402b813e)) (q (w 0x2cc0bf813b030a 0x3e620b82dd05b6 0x6540c980c504ad 0x73c15982830562) (w 0x43408e84130522 0xddc1d68375071a 0x90412883790896 0x5240df80f8818b))) (q (q (w 0xdfc18d82dd018a 0x8541288377075a 0x105420b83e10482 0xcc04f80db0056) (w 0xacc09c8020818b 0xb7416d83790896 0xb2c1284021829a 0x114c085802101b7)) (q (w 0x104a010c215029a 0xacc14782910516 0x90412883790896 0xb6c01083e10306) (w 0x2ca010c215029a 0x1bc08680f98262 0x16c04480df0282 0x105c10a814d05b6))))) (q (q (q (q (w 0x614226408987de 0xb6c1bf83450362 0xba2085c41701b6 0x26c15a818b0182) (w 0xc6c22581b1036a 0x3441bf8379068a 0x1bc06f805901b6 0x5a40b080b10216)) (q (w 0x105c1f7808907fe 0x10840a682150042 0x1074019809f018a 0xce07682248043) (w 0xae410783f50646 0xcc1fa405985ba 0xb441d883450366 0xd7a019c059051e))) (q (q (w 0x11c0f980810616 0x12041a381c280b3 0xa1c1048213001e 0x89425a801d00b2) (w 0x8f411b83f500b6 0x1661b08033047e 0xc4044c24b0785 0xc612a826f044a)) (q (w 0x53c060c4bf0155 0xb3c062c0d507ea 0x83c10982b9051e 0x2f401982370062) (w 0xcf41ba83ab0366 0xc5a02cc2dd00b2 0xdd418983ad05ba 0x35406040d18622)))) (q (q (q (w 0x7141ac80c1859e 0x8f411f8255040e 0xa3c06040d580b6 0x36e10782130572) (w 0x3441fa814f01aa 0xcf41ba81b3017a 0xc5418883ad08ea 0xabc16e80590626)) (q (w 0x3c0f882e480b3 0x12d41438207003a 0xd841fa805b044a 0xdd401881b281ab) (w 0xa12018c0d5067a 0xc2404081f1008a 0x89425a801d0696 0x312040c38d07ea))) (q (q (w 0xeac0d982cf017a 0xae41478081067a 0x8dc018820f0426 0xb74019823f047a) (w 0x4c0e1403180b2 0xa042408145068e 0xa1c10381c50182 0x16c11e823f04aa)) (q (w 0xfd405e814f01b6 0x11d419e83750366 0xc4406883ad05de 0x1640188313062a) (w 0x114172401385ba 0xbe40a0801d001a 0xfd402d8225096a 0xc442368033046e)))))))) (q (q (q (q (q (q (q (w 0x4e00981b1067a 0x222018c04500a1 0x3ec22e40458052 0x21c0bb801280a3) (w 0x8c04b4013813e 0x82025c04b0047 0x83c27040138026 0x16611282650622)) (q (w 0x2c4132806d0045 0x27c0258021013e 0x6140c080cd030a 0xd4a009c2db0026) (w 0x94c109821103ca 0x9540f384f68047 0xa3420f404b84a2 0x119c11b822703de))) (q (q (w 0x120c03782dd05b6 0x20603784b50626 0xd4c12981d50599 0x2f6109821109ee) (w 0xe640258211052e 0x11aa060c3c305da 0x94412981d10426 0x63c06082370452)) (q (w 0x2ec0a780eb0366 0x4840a2814104fe 0x20c1578081021a 0xbbc18983ad0906) (w 0xc541888375067a 0x20602d806f096a 0x83c128823708d1 0xb740bb81350572)))) (q (q (q (w 0x1bc25a831106ea 0x54407f81b48177 0xbb405e804a8183 0xe1a060c3c30182) (w 0xb340e882130422 0x8dc114825104a6 0x4f414782a70182 0x23c041809f0176)) (q (w 0xc4c1d684830122 0x12d41888375067a 0x27c040812500de 0xb340f683868103) (w 0x79c24183ad044e 0x2641d7831303ca 0x63c068408f846e 0x23e11b8099011e))) (q (q (w 0x84009808107e9 0x16c23984b48027 0xbe407581b48103 0xc5418882ef067a) (w 0x24603783f5096a 0xfd419e805b05c5 0x2c205dc1850362 0x2ec0c0809701c2)) (q (w 0xbe204bc2db021a 0xc44236822501e2 0x6140d883f5067a 0xb6c048809702fe) (w 0x5340b7817500d6 0x142009c0210026 0x4c21140518052 0x7941ac808e8027))))) (q (q (q (q (w 0x7b40f782010426 0x634113825104a6 0xc44068848306ea 0x1ae11b82af0626) (w 0x106a047c06f0659 0x23c037816b00d6 0x1ae04f8083077e 0x52c064827d0971)) (q (w 0xae415b806900da 0x1b627882dd02d6 0x68403483190575 0x5fc0a48147033e) (w 0x5ac16d806b00da 0x108c00982dd0042 0x1ae12580848027 0x344019406d8026))) (q (q (w 0x264100823a8067 0x129c19e831106d6 0x20e1ee83f908a6 0xbe409780b904e5) (w 0x634109822903a2 0x6c412883e7031e 0xcf41ba84a7036a 0xc4424183ad05de)) (q (w 0x12d41d78313062a 0x2461f4808300b6 0xcf4253848507cd 0x12d418983110906) (w 0x20e1f480830122 0x3440c782ed0179 0xae41478313075a 0xc441ba8251041e)))) (q (q (q (w 0x5440a7809185ba 0xfa415784b50106 0x6b4073826a8107 0xba204bc2db0302) (w 0x2dc02c818f031a 0x25c06680b10066 0xb6c14d40978236 0x1e404b40b985ba)) (q (w 0x1e605c80b307ce 0x1e404bc1910065 0xd5203cc08307d2 0x50416880bd02a2) (w 0xe3419a837b0756 0x20e14283950726 0x20c08680cf0165 0xd9410782b9051e))) (q (q (w 0xb6c1f583e703de 0x1e402d809705ba 0x4c036824b07d2 0x2c203cc3f50042) (w 0xcf40d88185089a 0xb6c02d814108da 0x5d405983f5021a 0x8403c814d02de)) (q (w 0x992036c06d0026 0x126c1124079841e 0x1b60368422812f 0xdbc15c8391073d) (w 0x7bc2328227041e 0x12e403c801e8173 0xf9c08e83eb019a 0x6140c8818102fe)))))) (q (q (q (q (q (w 0x1e6125827105b6 0x52409d80690571 0xb7416d80b302fe 0xfa403c40bb82d6) (w 0x1ae211806b0496 0x1e616e80750171 0x84009806b00d9 0x83c26182b88027)) (q (w 0x4c206402186ca 0x85404b4013883a 0x942035c431008a 0x1b618883750086) (w 0xd3c1128029076d 0x1ae1f4806b00da 0xfe4128845109c5 0x1ac23e83dd0932))) (q (q (w 0x29405083e903fe 0x8541e3406b84b2 0x1ae125806a80db 0x10ec09780d90751) (w 0xf1c11d81e503de 0x854109821107da 0xeb41ba825304a2 0xb6c18983110906)) (q (w 0x99c25c40b985ba 0xf1205ec173086a 0x2f203cc3b700f2 0x2f616e8251041e) (w 0xd22060c4f108c5 0x12e4062c4cd01ba 0xa7c0a582b70192 0xc6c04780c100d2)))) (q (q (q (w 0x106c03c80bd06fe 0xb6c086811d022e 0xb740b280a50142 0x5fc0cb80b080f3) (w 0x1a40b980c9010a 0xb6c0a4814702fa 0x1e416e81650142 0x1e603580a107d2)) (q (w 0x1e2042c2db0189 0xd4203cc0130496 0x26c04c800b004e 0x7bc11d83710636) (w 0x10ec218835300ea 0x79c10a821107da 0x2e129825103ca 0x134037808509e5))) (q (q (w 0xc6c014809d0136 0x2e08e800b06fe 0x854013c07505ed 0xf1c1db83c3078a) (w 0x4741f4800b010b 0x9c219400b8496 0x92c21e83ef07d2 0x474005843f042a)) (q (w 0x1d405c80988017 0x9e10a83ed0862 0x27403880290109 0x9c128837f0636) (w 0xfa416e8149009a 0x1d424e40278016 0x10fc2198215011f 0x92c1f4802707de))))) (q (q (q (q (w 0x1e40058149009a 0xb740b280a50142 0x2e20e801300d6 0x4e014805907e9) (w 0xfd2013c11b0162 0x4d415c820f012e 0xb7401480130162 0x1372009c231019a)) (q (w 0x24425a8045005a 0x1640c7818d0156 0x46c0588033016e 0x20a016c3b9019a) (w 0xd940f7820f074e 0xb41e2808905ba 0x8c41dc805b021a 0x33401340138026))) (q (q (w 0xb74010843c804f 0x92c21980270462 0x4c1ff83c900b6 0x24c0c08231081a) (w 0xb6c00580a9012a 0x103a010c0710027 0x104c10a824b06ca 0xd540114027882a)) (q (w 0x5540a8837502f6 0x144112815d0622 0x8c402d80270052 0x11f407e40238016) (w 0x7fc0108023004f 0xcba010c013021a 0x10fc02d821502aa 0x4c010841707fe)))) (q (q (q (w 0xc0058231021a 0x92c12240038026 0xc010c09f0027 0x24c0bf40038016) (w 0x4c011c2db012a 0x9ea001c00b0006 0x78c07a80b101c6 0xdec19e8253036a)) (q (w 0x16c0a0833308da 0x24c0c083f5021a 0xb6c054840d012a 0x5bc0a6800b0462) (w 0x2c010800302ea 0x2cc11682448043 0x2c0b780210046 0xa403640218006))) (q (q (w 0x504199837b04a2 0xee2016c05b02ba 0x7fc04f802d004e 0x4340a6800b0462) (w 0x2c00980030042 0x91411680f88043 0x84013c2db0046 0x12e2001c00b0006)) (q (w 0x1a40a580c9019a 0xb740b582b9056e 0x2540c0800309e2 0x8616d800b0126) (w 0xa52016c2150021 0x10c04f80030022 0xf24016843e8023 0x4604f80030022))))))) (q (q (q (q (q (q (w 0x3cc12884e908a9 0x27c1188421042a 0x440b4814d0016 0x10340018021023a) (w 0x1032008c00b048e 0x2a411680bb0056 0x440118027048a 0x4a001c0030016)) (q (w 0x107400580030142 0x54c26d83cc8007 0x46125841a8017 0xb62009c24d0831) (w 0x8e4047402184ea 0xb6c0d180f68047 0x5fc058811d053a 0x8dc1e1402785b6))) (q (q (w 0xb6c22d402b8792 0xce05a8122805b 0x10e16e82db0945 0xb3416881d501b1) (w 0x3ac17782f880a3 0x16c1128447062a 0x1ae23882f880b3 0x6d2036c275092d)) (q (w 0x3b4078848f00d6 0x1ac247805880d7 0x16620c825907ea 0x7a035c2370845) (w 0x7e210841f042a 0xb6c263406b80d6 0x10c035801080e3 0x8400f406b8832)))) (q (q (q (w 0x6940bb82db08d2 0x96c01340218086 0x694009802100e2 0x7c20d402180d6) (w 0x92c009804301ae 0x7e02c82590042 0x7c010c2db0081 0x7e206841d049a)) (q (w 0x138a013c1990161 0x2c2020c2390662 0x65c0b640438206 0x1ae052848c80b3) (w 0x16602c839b0161 0x10613184cb0081 0x9b2038c31d0805 0xe6c22f407985b6))) (q (q (w 0x672041c0a10966 0x7c041824b0486 0xc20c40838042 0x84126808300b2) (w 0xa40204021803e 0xc1f284250782 0x6f40db80a10356 0x5c405680af020e)) (q (w 0x84125824d020a 0x6aa020c083003e 0x6f40db80a10006 0x20c0208427020e) (w 0x8405780ad02e2 0x12a2001c24d003e 0x44a00fc39709f2 0x1dc168803f03ee))))) (q (q (q (q (w 0xeb404581790476 0xc4c18683370906 0x860c4802909c6 0xf02020c0a30375) (w 0x1de126805987ee 0x94411b824d0859 0x1de03b831106ea 0x1dc041c24d0805)) (q (w 0x106058804100ef 0x22603f849f07a1 0x9540f182770161 0xeea045c31106ea) (w 0x1002047c09d0052 0xc020808b0112 0x9342774041849e 0x93c00180410113))) (q (q (w 0x6a020c16702be 0xf4c21683e507ee 0xfa4001824d0106 0xdfc18d8221049e) (w 0x88412783e904a2 0x93c00180888037 0xf2c25083da8123 0x1fc22b849f01de)) (q (w 0xf3c1be83de8127 0xdfc18d82f30126 0xfa404882510036 0x93c00182210082) (w 0xed2008c01102ce 0x6e03f83f7093e 0x7fc00d81cb011d 0x5c1c1825e8037)))) (q (q (q (w 0x15418f82d50256 0xac1ed843f03ce 0x9440e98233046e 0xc0c23a837504aa) (w 0x6c18a83110896 0x884127800300ee 0x5e12780030112 0x93400d80590105)) (q (w 0x93c001837f0636 0x16613084ec8083 0xf041908077841e 0x2c2041c083085a) (w 0x113c21e81030232 0x8dc01583db0052 0x20c03b822104a2 0xb6c00b8041049a))) (q (q (w 0x134a00bc24f0006 0x9341ea8425008a 0xc6c12780030496 0x54031402b86fe) (w 0x70c10340018002 0x2c41a381250002 0x40c240830308ea 0x74c0f3823d062a)) (q (w 0x954128809d05fe 0x11410b80550096 0x10cc1ea83c3084a 0x5c015824b049a) (w 0x93c00180870146 0x600881b70372 0x29c01b803903b9 0x440dc81b70002)))))) (q (q (q (q (q (w 0x17a000c24f0006 0x6dc063814b049a 0xc16e800102c6 0x1642774001849e) (w 0x108c11b8251041e 0x92c126841b049e 0x522008c24f0006 0xb7408b801580be)) (q (w 0xae19683c0802f 0x93c00180170085 0xb2200bc1b7049a 0xf0201bc09b00de) (w 0x93c27783c904f2 0x9ec074803a8073 0xe408081eb0032 0x2c401b80250052))) (q (q (w 0x57c0b3824b049a 0x441bf831b002e 0x1244000824f0006 0xb7409980148003) (w 0x934000824f0006 0x6f40f4827a8023 0x2c40d480e501ce 0x44000824f0006)) (q (w 0x69c03c83b28023 0x4008815f004e 0x98c14c81228023 0x66c05782dd016a) (w 0x600881630002 0x75c064805f0295 0x58c08381bd014e 0xc16e8001049a)))) (q (q (q (w 0xb42068011049e 0x8dc24d84428003 0x56051848c8023 0x8ba00bc1e303b5) (w 0x940f040198462 0xdfc18d8055013a 0xcfa00cc01904a2 0x6406540278146)) (q (w 0x6bc00082c2805b 0x6c1e140378552 0x9401481df03d6 0x6e1bf831b013a) (w 0x10cc1e48029089d 0xfa40168015087a 0x184127801b04a2 0x85c00c803700aa))) (q (q (w 0x110a00ac1af0002 0xb420584330116 0x6c00a825102be 0x1840d780010032) (w 0xe2200ac055042e 0x6615f81af0002 0x952012c2bd08b5 0x6bc000801b002e)) (q (w 0x6402a821700c2 0xab42644015802a 0x6e0d780010033 0x10ca00ac25b002a) (w 0xeea016c40b00fe 0x26401483c300fe 0x5c27d4039813a 0x5e2168403084a))))) (q (q (q (q (w 0x106c27d81e30975 0x5c01dc4010846 0x6bc00084c1058e 0x109200bc04d002a) (w 0x100c27782a30022 0xea008c24f085a 0x6bc00082df058e 0x5402680170022)) (q (w 0xa9426b401180c2 0x83420c401782ce 0x4400a81af0002 0xab40194011855a) (w 0x6c0084015815e 0x6bc00082688023 0xf52008c2ad0022 0xed41e783db0642))) (q (q (w 0x12f4175810900d2 0x13b426b80170276 0x5e1568261094a 0x5a00dc0710055) (w 0x416f82c70022 0x5e1568037035e 0xd41ef80750809 0x6c04280290136)) (q (w 0xc6c01c804d041a 0x7c1f4825106fe 0xf4400b8015049e 0x6bc00082df058e) (w 0x1ac0088037055a 0x83200bc01107a2 0x144129401b80ba 0xc4c18883ad06ea)))) (q (q (q (w 0x13ba014c23707ee 0xae107824f0416 0xfb421880730041 0x8621f8409078e) (w 0x109420184290051 0x85400d83c1085a 0xfa4010821b043a 0xb1c015806b003e)) (q (w 0xe24156824f027e 0x83c02c81af0002 0x5601b8015002e 0x4400a816507a1) (w 0x6bc0008019004a 0x110a008c495083a 0xf6c205843300aa 0x5e01781e0802b))) (q (q (w 0x4da00cc23906c9 0x4da00dc1f5008e 0x26200fc1fb007a 0x860278065007a) (w 0xb5414884790925 0x600084108053 0x8aa015c2910925 0x154102402f86da)) (q (w 0x112424f40338432 0xb6c1a2831b0362 0xde11b8250806b 0xe619e839d0959) (w 0x85c12a847f099d 0x34c09684868077 0x8403280bf000a 0x6c404e8067036a))))))))) (q (q (q (q (q (q (w 0x81c1ad84f4807b 0x109426983d48083 0x81a021c24b049a 0x892022c21700ae) (w 0x812023c2e5003a 0x122c01b404b8702 0x13e0938030809b 0xca01cc03907b5)) (q (w 0x72400f403388ee 0x10c427283d880a3 0x13202cc42b0876 0x66c013404d843e) (w 0x11e0238098804f 0x1761eb80570555 0x107a02fc289083d 0xa6420f4061858a))) (q (q (w 0x1a608f841e80c7 0x17202cc27f00b1 0x7bc019405d84fe 0x1b41ff4033893e) (w 0x1c6148833a80d7 0xd9c1bd825100b9 0x1ce046843680bb 0xfc4221807f005d)) (q (w 0xa3c02f402f87f2 0x194028806680bf 0x1b421c405183a6 0x26422081b080eb) (w 0xbe400e804e80ef 0xcd425a8225028a 0xb6c034404f8636 0x85c12a406985ba)))) (q (q (q (w 0x50423d809880f3 0x600880008107 0x172042c2c105ad 0x44409b405d83fe) (w 0x11a043c1410526 0x19c01082070012 0xccc18282f106ce 0xb92004c053096e)) (q (w 0x740338021000a 0x1411a801e8043 0x19412882550392 0xccc182837b00ce) (w 0x13540a08083003a 0x1f4028401f80a6 0x11641288255000a 0xbc41bd80670132))) (q (q (w 0x1192002c053060a 0x45403e82350502 0xbf419382e10382 0xfc0fe804905f6) (w 0x19c03281cd000e 0x21c01840078252 0x1f40068235038e 0x26422c825104aa)) (q (w 0xc04183831106fe 0xad40a18129000e 0x141d183330672 0x1610f8053003e) (w 0x6a003c23706c9 0xa1c12a81c5001e 0x57400e805b0082 0xccc1bd83670102))))) (q (q (q (q (w 0x1062006c10f096e 0x10741e8824d042e 0xa3c0ec401b8492 0xfb42308085021a) (w 0x1114037823100e6 0x127c1c783650032 0xda41b180550636 0x93421b843100b2)) (q (w 0x12a00ec01b0026 0xb6c0f783650462 0xc6c183803c803f 0xdfc03d8031868a) (w 0xdca01ec079095e 0x101401e81e304ea 0x7e000815b003e 0xa41b081e30071))) (q (q (w 0x56c00d84cf0076 0x10cc0c384d08073 0x6c0ad8039080a 0x15400d801f0002) (w 0x127a00fc013003a 0xc6c18380430042 0x10cc0158453074a 0xe600d815b0072)) (q (w 0xe42078007082d 0x6c0098011004a 0x15400f8177003a 0xc41b440078026) (w 0xcc0ad820500fa 0x10bc20881ef00aa 0x4c008801d000e 0x1022003c24b0036)))) (q (q (q (w 0xc6c039844300da 0x16402b836906ca 0x106400d843107fa 0xfc2008c24d000e) (w 0xd9403f823700d6 0x10640ab83f90066 0x1401740138186 0x64019822300fe)) (q (w 0x3200ec1ef06ca 0xdec02e807903a6 0xfe420284f50666 0x141ff400d803a) (w 0x89200cc0190052 0xc1c12084b50042 0xa441d282030636 0x641fc84330056))) (q (q (w 0x4c006817700da 0x1c20c801b0186 0x101a006c011049a 0xcc038807f00ea) (w 0x10bc21b83fb03de 0x9340038419001a 0x78c25740078496 0x974031400d8716)) (q (w 0x52008c15b009a 0x154008802d001a 0x3612684190036 0x32009c0550831) (w 0x1c2108001004a 0x81c0078050801b 0xd84181807b0086 0xd041c280770716)))))) (q (q (q (w 0x13140c381e3067a 0x342028433007a 0x40ad80250026 0x6c210824d0832) (w 0x1074125800700c2 0x400380688003 0x9400883fe801b 0x8c002401187f2)) (q (w 0xce2009c177000b 0x43401a83a500be 0x9421984530012 0x30c21080110026) (w 0x1c00d82dd05b6 0x340bb824d0832 0x13a004c0010016 0x894022800f01e2))) (q (q (w 0xdfc1ba831b06c2 0x15c036843f006e 0x5dc126841907fa 0x27401384988017) (w 0xdfc011831b07ba 0xfcc03580370186 0x3412680010036 0x6c00240098012)) (q (w 0x93420c805702ee 0x6c005800902ae 0x106c0068001000e 0xf44124824b083a) (w 0x6124800303f2 0x40ed81eb002d 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2094442 : (runProg 5 (evenMask 217) (s2094442,get4 s2094442 0) p2094442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h23 h55 h59 h61 h67 h69 h73 h79 h95 h97 h99 h101 h103 h105 h106 h113 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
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
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R u97 (R Z3968 u79 79) 97)
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u56 := (R u63 (R u55 (R u23 Z2815 23) 55) 63)
  have u53 := (R u63 (R u55 (R u23 Z2821 23) 55) 63)
  have u51 := (R u63 (R u55 (R u23 Z2824 23) 55) 63)
  have u115 := (R u97 (R Z4092 u51 51) 97)
  have u117 := (R u97 (R Z4094 u53 53) 97)
  have u120 := (R u97 (R Z4096 u56 56) 97)
  have good : Claims4 f s2094442 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z2174,(R u97 Z4052 97),(R u1 Z9 1)⟩,⟨Z643,Z2922,Z643,Z643⟩,⟨Z1222,Z3432,Z1222,Z1222⟩,⟨(R Z1497 u95 95),Z3765,(R Z1497 u95 95),(R Z1497 u95 95)⟩⟩,⟨⟨(R Z270 u2 2),Z2276,(R u97 Z4100 97),(R Z270 u2 2)⟩,⟨Z815,(R (R Z3017 u106 106) u114 114),Z815,Z815⟩,⟨(R (R Z1285 u73 73) u81 81),Z3495,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨Z1534,Z3861,Z1534,Z1534⟩⟩,⟨⟨(R u1 Z417 1),Z2345,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u18 Z983 18),(R u127 Z3154 127),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3616,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3907,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z565,(R u120 (R u115 Z2678 115) 120),Z565,Z565⟩,⟨(R u82 Z1108 82),Z3317,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1423,Z3716,Z1423,Z1423⟩,⟨(R (R u103 (R (R Z2010 u99 99) u101 101) 103) u119 119),Z3946,(R (R u103 (R (R Z2010 u99 99) u101 101) 103) u119 119),(R (R u103 (R (R Z2010 u99 99) u101 101) 103) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z2196 u47 47) u59 59),Z4063,(R u1 Z92 1)⟩,⟨Z681,(R Z2960 u113 113),Z681,Z681⟩,⟨(R u120 Z1228 120),Z3445,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1510,Z3823,Z1510,Z1510⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),(R (R Z2300 u47 47) u61 61),Z4121,(R u23 (R u15 Z308 15) 23)⟩,⟨(R Z827 u79 79),(R u127 Z3057 127),(R Z827 u79 79),(R Z827 u79 79)⟩,⟨(R u18 Z1297 18),Z3559,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1540,Z3868,Z1540,Z1540⟩⟩,⟨⟨(R Z484 u2 2),(R u127 (R u103 Z2416 103) 127),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u82 Z1000 82),(R u127 (R u117 Z3165 117) 127),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1390 u95 95),Z3632,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u34 Z1812 34),Z3917,(R u34 Z1812 34),(R u34 Z1812 34)⟩⟩,⟨⟨Z598,(R (R u117 (R (R Z2747 u101 101) u113 113) 117) u119 119),Z598,Z598⟩,⟨(R u82 Z1121 82),Z3325,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1428,Z3724,Z1428,Z1428⟩,⟨(R u120 (R u103 Z2045 103) 120),Z3952,(R u120 (R u103 Z2045 103) 120),(R u120 (R u103 Z2045 103) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2224,Z4070,(R u1 Z103 1)⟩,⟨Z700,Z2966,Z700,Z700⟩,⟨Z1251,Z3460,Z1251,Z1251⟩,⟨Z1516,Z3837,Z1516,Z1516⟩⟩,⟨⟨Z363,Z2329,Z4131,Z363⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z3092 u59 59) u64 64),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1316 82),Z3575,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z3879,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z2458 u16 16) u47 47) u64 64),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1076,(R (R Z3200 u61 61) u64 64),Z1076,Z1076⟩,⟨Z1399,Z3639,Z1399,Z1399⟩,⟨(R u34 Z1906 34),(R u97 Z3927 97),(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩,⟨⟨(R u15 Z619 15),Z2753,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u55 (R u23 Z1148 23) 55),Z3337,(R u55 (R u23 Z1148 23) 55),(R u55 (R u23 Z1148 23) 55)⟩,⟨Z1437,Z3741,Z1437,Z1437⟩,⟨Z2080,Z4034,Z2080,Z2080⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z2233,(R u97 Z4082 97),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R Z2990 u50 50),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1265,Z3465,Z1265,Z1265⟩,⟨Z1528,Z3849,Z1528,Z1528⟩⟩,⟨⟨Z399,Z2333,Z4140,Z399⟩,⟨(R u18 Z971 18),(R Z3120 u128 128),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u82 Z1329 82),Z3596,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3901,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨(R u15 Z525 15),(R (R u115 (R (R Z2641 u99 99) u113 113) 115) u119 119),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u18 Z1094 18),(R Z3227 u128 128),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1407,Z3651,Z1407,Z1407⟩,⟨(R u34 Z1924 34),Z3938,(R u34 Z1924 34),(R u34 Z1924 34)⟩⟩,⟨⟨(R u15 Z631 15),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u23 Z1187 23),Z3395,(R u23 Z1187 23),(R u23 Z1187 23)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3760,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u34 Z2131 34),Z4040,(R u34 Z2131 34),(R u34 Z2131 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z2191 u47 47) u59 59),Z4054,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z654,(R (R Z2934 u59 59) u61 61),Z654,Z654⟩,⟨(R u120 Z1223 120),Z3434,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z1499 u95 95),Z3794,(R Z1499 u95 95),(R Z1499 u95 95)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z2285,(R u97 Z4102 97),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,⟨Z817,(R u127 (R u115 Z3049 115) 127),Z817,Z817⟩,⟨(R (R Z1286 u73 73) u81 81),Z3496,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨Z1535,Z3863,Z1535,Z1535⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z2377 u102 102) u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u18 Z984 18),(R u127 (R u117 Z3161 117) 127),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3618,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R (R (R Z1769 u33 33) u39 39) u51 51),Z3908,(R (R (R Z1769 u33 33) u39 39) u51 51),(R (R (R Z1769 u33 33) u39 39) u51 51)⟩⟩,⟨⟨(R Z587 u16 16),(R u120 (R u115 Z2680 115) 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u82 Z1109 82),Z3318,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1425,Z3718,Z1425,Z1425⟩,⟨Z2011,(R u97 Z3948 97),Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z2217 u99 99) u105 105),Z4064,(R u1 Z99 1)⟩,⟨(R Z694 u16 16),(R Z2961 u105 105),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1229 u87 87),Z3449,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z1512,Z3830,Z1512,Z1512⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),(R (R Z2302 u47 47) u61 61),Z4122,(R u23 (R u15 Z314 15) 23)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u127 (R u115 Z3061 115) 127),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1303 18),Z3560,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1551,Z3873,Z1551,Z1551⟩⟩,⟨⟨Z497,(R u127 (R u103 Z2422 103) 127),Z497,Z497⟩,⟨Z1023,Z3196,Z1023,Z1023⟩,⟨(R Z1392 u95 95),Z3633,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u34 Z1814 34),Z3918,(R u34 Z1814 34),(R u34 Z1814 34)⟩⟩,⟨⟨Z603,(R (R u117 (R Z2748 u113 113) 117) u119 119),Z603,Z603⟩,⟨(R u55 (R u23 Z1136 23) 55),Z3327,(R u55 (R u23 Z1136 23) 55),(R u55 (R u23 Z1136 23) 55)⟩,⟨Z1430,Z3733,Z1430,Z1430⟩,⟨(R u120 (R u103 Z2047 103) 120),Z3958,(R u120 (R u103 Z2047 103) 120),(R u120 (R u103 Z2047 103) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2228,Z4076,(R u1 Z104 1)⟩,⟨Z701,Z2968,Z701,Z701⟩,⟨(R Z1259 u17 17),Z3462,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z1519,Z3840,Z1519,Z1519⟩⟩,⟨⟨(R Z377 u16 16),Z2330,Z4132,(R Z377 u16 16)⟩,⟨Z917,(R (R Z3094 u59 59) u64 64),Z917,Z917⟩,⟨(R u82 Z1319 82),Z3578,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),Z3881,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z2459 u16 16) u47 47) u64 64),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u18 Z1087 18),(R (R Z3201 u61 61) u64 64),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1400,Z3641,Z1400,Z1400⟩,⟨(R u34 Z1916 34),Z3929,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z2776 u50 50) u53 53) u56 56),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u23 Z1150 23) u31 31),Z3339,(R (R u23 Z1150 23) u31 31),(R (R u23 Z1150 23) u31 31)⟩,⟨Z1439,Z3756,Z1439,Z1439⟩,⟨(R Z2089 u33 33),Z4035,(R Z2089 u33 33),(R Z2089 u33 33)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z2235,(R u97 Z4084 97),(R u1 Z200 1)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z2995,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1268,Z3467,Z1268,Z1268⟩,⟨Z1529,Z3854,Z1529,Z1529⟩⟩,⟨⟨Z402,Z2339,Z4165,Z402⟩,⟨(R u18 Z972 18),(R Z3122 u128 128),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u82 Z1332 82),Z3613,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3902,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u15 Z531 15),(R (R u115 (R Z2642 u113 113) 115) u119 119),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u18 Z1095 18),(R u127 Z3255 127),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z1413,Z3670,Z1413,Z1413⟩,⟨(R (R u103 (R (R Z2005 u99 99) u101 101) 103) u119 119),Z3939,(R (R u103 (R (R Z2005 u99 99) u101 101) 103) u119 119),(R (R u103 (R (R Z2005 u99 99) u101 101) 103) u119 119)⟩⟩,⟨⟨(R u15 Z632 15),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u23 Z1190 23),Z3412,(R u23 Z1190 23),(R u23 Z1190 23)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3762,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u34 Z2135 34),Z4041,(R u34 Z2135 34),(R u34 Z2135 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z2193 u47 47) u59 59),Z4055,(R u1 Z89 1)⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R (R Z2935 u59 59) u61 61),(R (R (R Z666 u69 69) u73 73) u79 79),(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨Z1225,Z3437,Z1225,Z1225⟩,⟨Z1500,Z3813,Z1500,Z1500⟩⟩,⟨⟨Z300,(R (R Z2297 u47 47) u61 61),Z4114,Z300⟩,⟨Z820,(R u127 Z3051 127),Z820,Z820⟩,⟨Z1288,Z3543,Z1288,Z1288⟩,⟨Z1536,Z3864,Z1536,Z1536⟩⟩,⟨⟨(R u1 Z423 1),(R Z2378 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u18 Z985 18),(R u127 Z3163 127),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3619,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u34 Z1800 34),Z3915,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩,⟨⟨(R Z588 u16 16),(R u115 Z2682 115),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u82 Z1113 82),Z3321,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1426,Z3719,Z1426,Z1426⟩,⟨Z2026,Z3950,Z2026,Z2026⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z2222 u99 99) u105 105),(R u97 Z4066 97),(R u1 Z100 1)⟩,⟨(R Z695 u16 16),(R (R Z2964 u105 105) u113 113),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1235,Z3452,Z1235,Z1235⟩,⟨Z1513,Z3833,Z1513,Z1513⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),Z2306,Z4123,(R u23 (R u15 Z317 15) 23)⟩,⟨(R u82 Z906 82),(R u127 (R u115 Z3062 115) 127),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u18 Z1305 18),Z3561,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z1552,Z3874,Z1552,Z1552⟩⟩,⟨⟨Z512,(R u127 (R u103 Z2425 103) 127),Z512,Z512⟩,⟨(R u117 Z1058 117),(R (R Z3198 u61 61) u64 64),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1394,Z3635,Z1394,Z1394⟩,⟨(R u34 Z1815 34),Z3923,(R u34 Z1815 34),(R u34 Z1815 34)⟩⟩,⟨⟨Z604,(R (R u117 (R Z2750 u101 101) 117) u119 119),Z604,Z604⟩,⟨(R u55 (R u23 Z1139 23) 55),Z3328,(R u55 (R u23 Z1139 23) 55),(R u55 (R u23 Z1139 23) 55)⟩,⟨Z1432,Z3735,Z1432,Z1432⟩,⟨Z2065,Z3959,Z2065,Z2065⟩⟩⟩,⟨⟨⟨Z146,Z2229,Z4077,Z146⟩,⟨Z713,Z2978,Z713,Z713⟩,⟨(R Z1260 u17 17),Z3463,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z1520,Z3841,Z1520,Z1520⟩⟩,⟨⟨(R Z378 u16 16),Z2331,Z4138,(R Z378 u16 16)⟩,⟨(R u115 Z952 115),(R (R Z3096 u59 59) u64 64),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨(R u82 Z1323 82),Z3579,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z3895,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z2460 u16 16) u47 47) u64 64),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u18 Z1089 18),(R Z3225 u128 128),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1401,Z3642,Z1401,Z1401⟩,⟨(R u34 Z1917 34),Z3930,(R u34 Z1917 34),(R u34 Z1917 34)⟩⟩,⟨⟨(R u15 Z622 15),(R u120 (R u117 Z2781 117) 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1182,Z3341,Z1182,Z1182⟩,⟨Z1440,Z3758,Z1440,Z1440⟩,⟨(R u34 Z2122 34),(R u97 Z4037 97),(R u34 Z2122 34),(R u34 Z2122 34)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z2240,(R u97 Z4086 97),(R u1 Z205 1)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R Z3015 u106 106) u114 114),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1274,Z3488,Z1274,Z1274⟩,⟨Z1530,Z3858,Z1530,Z1530⟩⟩,⟨⟨(R u1 Z411 1),Z2341,Z4166,(R u1 Z411 1)⟩,⟨(R u18 Z981 18),(R u127 (R u117 Z3152 117) 127),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1337,Z3614,Z1337,Z1337⟩,⟨(R (R Z1657 u95 95) u128 128),Z3903,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨Z548,Z2647,Z548,Z548⟩,⟨(R u82 Z1103 82),(R u127 Z3258 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1414,Z3703,Z1414,Z1414⟩,⟨(R (R u103 (R (R Z2007 u99 99) u101 101) 103) u119 119),Z3944,(R (R u103 (R (R Z2007 u99 99) u101 101) 103) u119 119),(R (R u103 (R (R Z2007 u99 99) u101 101) 103) u119 119)⟩⟩,⟨⟨(R u15 Z633 15),(R (R u120 (R Z2910 u119 119) 120) u128 128),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1196,Z3417,Z1196,Z1196⟩,⟨(R Z1495 u95 95),Z3763,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u34 Z2137 34),Z4048,(R u34 Z2137 34),(R u34 Z2137 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z2195 u47 47) u59 59),Z4056,(R u1 Z91 1)⟩,⟨Z671,(R (R Z2959 u105 105) u113 113),Z671,Z671⟩,⟨(R u120 Z1226 120),Z3439,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1504,Z3816,Z1504,Z1504⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z2299 u47 47) u61 61),Z4115,(R u15 Z302 15)⟩,⟨(R Z825 u79 79),(R u127 (R u115 Z3055 115) 127),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R u18 Z1290 18),Z3553,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z1538,Z3866,Z1538,Z1538⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z2381 u102 102) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u82 Z997 82),(R u127 (R u117 Z3164 117) 127),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R Z1389 u95 95),Z3620,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u34 Z1811 34),Z3916,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨(R Z590 u16 16),(R u120 Z2691 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u82 Z1120 82),Z3323,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1427,Z3722,Z1427,Z1427⟩,⟨Z2029,Z3951,Z2029,Z2029⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2223,Z4069,(R u1 Z101 1)⟩,⟨Z698,Z2965,Z698,Z698⟩,⟨Z1248,Z3458,Z1248,Z1248⟩,⟨Z1515,Z3835,Z1515,Z1515⟩⟩,⟨⟨(R (R (R (R Z347 u67 67) u69 69) u79 79) u87 87),(R (R Z2323 u101 101) u105 105),Z4124,(R (R (R (R Z347 u67 67) u69 69) u79 79) u87 87)⟩,⟨(R u82 Z907 82),Z3071,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u18 Z1306 18),Z3572,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z1606,Z3875,Z1606,Z1606⟩⟩,⟨⟨(R u15 Z513 15),Z2435,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u87 87),(R (R Z3199 u61 61) u64 64),(R (R (R Z1070 u69 69) u81 81) u87 87),(R (R (R Z1070 u69 69) u81 81) u87 87)⟩,⟨Z1395,Z3637,Z1395,Z1395⟩,⟨(R (R (R Z1875 u33 33) u39 39) u53 53),Z3924,(R (R (R Z1875 u33 33) u39 39) u53 53),(R (R (R Z1875 u33 33) u39 39) u53 53)⟩⟩,⟨⟨Z618,(R (R u117 (R (R Z2752 u101 101) u113 113) 117) u119 119),Z618,Z618⟩,⟨(R u55 (R u23 Z1145 23) 55),Z3333,(R u55 (R u23 Z1145 23) 55),(R u55 (R u23 Z1145 23) 55)⟩,⟨Z1436,Z3737,Z1436,Z1436⟩,⟨Z2076,Z3960,Z2076,Z2076⟩⟩⟩,⟨⟨⟨Z158,Z2230,Z4078,Z158⟩,⟨Z722,(R Z2989 u50 50),Z722,Z722⟩,⟨Z1262,Z3464,Z1262,Z1262⟩,⟨Z1527,Z3848,Z1527,Z1527⟩⟩,⟨⟨Z387,Z2332,Z4139,Z387⟩,⟨Z970,(R Z3119 u128 128),Z970,Z970⟩,⟨(R u82 Z1325 82),Z3591,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3896,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z522,(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),Z522,Z522⟩,⟨(R u18 Z1093 18),(R Z3226 u128 128),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z1404,Z3644,Z1404,Z1404⟩,⟨(R u34 Z1923 34),Z3931,(R u34 Z1923 34),(R u34 Z1923 34)⟩⟩,⟨⟨Z628,(R u120 (R u117 Z2783 117) 120),Z628,Z628⟩,⟨(R u23 Z1184 23),Z3375,(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨Z1447,Z3759,Z1447,Z1447⟩,⟨(R u34 Z2126 34),Z4039,(R u34 Z2126 34),(R u34 Z2126 34)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z2242,(R u97 Z4098 97),(R u1 Z212 1)⟩,⟨Z814,(R (R Z3016 u106 106) u114 114),Z814,Z814⟩,⟨(R (R Z1282 u73 73) u81 81),Z3491,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z1532,Z3860,Z1532,Z1532⟩⟩,⟨⟨(R u1 Z414 1),Z2343,Z4167,(R u1 Z414 1)⟩,⟨(R u18 Z982 18),(R u127 Z3153 127),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z1341,Z3615,Z1341,Z1341⟩,⟨(R u34 Z1719 34),(R u97 Z3905 97),(R u34 Z1719 34),(R u34 Z1719 34)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R (R (R Z2670 u50 50) u51 51) u56 56),(R (R (R Z560 u67 67) u73 73) u79 79),(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R u82 Z1107 82),(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1421,Z3706,Z1421,Z1421⟩,⟨(R (R u103 (R Z2009 u99 99) 103) u119 119),Z3945,(R (R u103 (R Z2009 u99 99) 103) u119 119),(R (R u103 (R Z2009 u99 99) 103) u119 119)⟩⟩,⟨⟨(R u15 Z634 15),Z2912,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1199,Z3420,Z1199,Z1199⟩,⟨(R Z1496 u95 95),Z3764,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2170,Z4049,Z2170,Z2170⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2094442 ok2094442)
