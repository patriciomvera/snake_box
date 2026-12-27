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
private def s2577384 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 62127843385361) (lf 2056431) (lf 141838208024582)) (node (lf 1417385) (lf 138553297944732) (lf 3244363) (lf 1417385)) (node (lf 132504104607889) (lf 62129722712109) (lf 126453501706256) (lf 132504104607889)) (node (lf 1531963) (lf 136905641320629) (lf 133055269191766) (lf 1531963))) (node (node (lf 3422773267) (lf 1761367) (lf 3187075) (lf 3422773267)) (node (lf 12416524455) (lf 106390194929471084095537232) (lf 3514795) (lf 12416524455)) (node (lf 133053390700723) (lf 7449960551) (lf 133051108442136) (lf 133053390700723)) (node (lf 35738222026781) (lf 9150697582724241866934) (lf 131956831289446) (lf 35738222026781))) (node (node (lf 6107144219) (lf 66526426882121) (lf 3178789) (lf 6107144219)) (node (lf 7315234859) (lf 135255904026855) (lf 3441009) (lf 7315234859)) (node (lf 1396146674501730326) (lf 111225898279995991998988336) (lf 102266795671606) (lf 1396146674501730326)) (node (lf 139101174472877) (lf 1121531563521802424) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 1288081172219478030) (lf 137453853442267) (lf 3359035) (lf 1288081172219478030)) (node (lf 1360147563826987046) (lf 131957033582760) (lf 3441021) (lf 1360147563826987046)) (node (lf 66524279021593) (lf 1666395641519685682) (lf 119859653066816) (lf 66524279021593)) (node (lf 5436416071) (lf 14020102025498824900668) (lf 5436416071) (lf 5436416071)))) (node (node (node (lf 11275534473) (lf 15101206673) (lf 1958111) (lf 11275534473)) (node (lf 1368103) (lf 6376087639) (lf 3359063) (lf 1368103)) (node (lf 63225878454323) (lf 68727060930605) (lf 136349106503696) (lf 63225878454323)) (node (lf 1414163272303001626) (lf 138554908754100) (lf 126458467762266) (lf 1414163272303001626))) (node (node (lf 3691192343) (lf 12617996332616565440534) (lf 3293443) (lf 3691192343)) (node (lf 15637815465) (lf 1013431976714764496) (lf 3408231) (lf 15637815465)) (node (lf 7852204085) (lf 16175194343) (lf 102265050841116) (lf 7852204085)) (node (lf 68723570860061) (lf 13872528070710125199448) (lf 131957099724906) (lf 68723570860061))) (node (node (lf 6107389979) (lf 66526426767385) (lf 3359023) (lf 6107389979)) (node (lf 12684992683) (lf 135255904018598) (lf 3424627) (lf 12684992683)) (node (lf 1107986675685277862) (lf 132507057660081) (lf 138550679928886) (lf 1107986675685277862)) (node (lf 4362543153) (lf 16980599019) (lf 4362543153) (lf 4362543153))) (node (node (lf 794653) (lf 137453853434010) (lf 3309885) (lf 794653)) (node (lf 7583703085) (lf 13355938164705535475754) (lf 3441023) (lf 7583703085)) (node (lf 106115288719529) (lf 1126035163149394098) (lf 1835104) (lf 106115288719529)) (node (lf 1486237360156401674) (lf 139104664395965) (lf 1486237360156401674) (lf 1486237360156401674)))) (node (node (node (lf 5033517067) (lf 63227757764691) (lf 8658067553) (lf 5033517067)) (node (lf 10847144912192706764806) (lf 15101321431) (lf 3490135) (lf 10847144912192706764806)) (node (lf 11289920813158069854226) (lf 139104396091565) (lf 102264782405656) (lf 11289920813158069854226)) (node (lf 138001394393267) (lf 16712130775) (lf 138553095848026) (lf 138001394393267))) (node (node (lf 5838659591) (lf 1108007568621101206) (lf 3482023) (lf 5838659591)) (node (lf 58827831877675) (lf 123709823844560) (lf 3391851) (lf 58827831877675)) (node (lf 12685090997) (lf 1958119) (lf 119857237147676) (lf 12685090997)) (node (lf 106115557187741) (lf 136905775554745) (lf 133057014022256) (lf 106115557187741))) (node (node (lf 14631256219) (lf 136904298930329) (lf 3522863) (lf 14631256219)) (node (lf 15906250925) (lf 66527500754985) (lf 3375481) (lf 15906250925)) (node (lf 1515577) (lf 1085498367919390896) (lf 119859250413626) (lf 1515577)) (node (lf 12953551032) (lf 16846315739) (lf 12953551032) (lf 12953551032))) (node (node (lf 532497) (lf 68725718605909) (lf 3547567) (lf 532497)) (node (lf 7583703057) (lf 138004616011947) (lf 83572547584016) (lf 7583703057)) (node (lf 136901614297241) (lf 137455464243378) (lf 1982578) (lf 136901614297241)) (node (lf 7315497035) (lf 1139548161054572732) (lf 7315497035) (lf 7315497035)))) (node (node (node (lf 122887) (lf 12470512453668838203410) (lf 8657969249) (lf 122887)) (node (lf 3288670247) (lf 1827031) (lf 3490139) (lf 3288670247)) (node (lf 133603213631667) (lf 1957999) (lf 123155503644696) (lf 133603213631667)) (node (lf 1126003273486450842) (lf 16577880247) (lf 133055940280416) (lf 1126003273486450842))) (node (node (lf 14362542231) (lf 66526426882133) (lf 3408159) (lf 14362542231)) (node (lf 15704883371) (lf 1892455) (lf 3342701) (lf 15704883371)) (node (lf 9002857885867424759956) (lf 62129722695729) (lf 131951865233436) (lf 9002857885867424759956)) (node (lf 139100906021037) (lf 136905641107641) (lf 138554706460786) (lf 139100906021037))) (node (node (lf 221207) (lf 12765570287955625001034) (lf 3424567) (lf 221207)) (node (lf 2886000655) (lf 136905372803303) (lf 3219847) (lf 2886000655)) (node (lf 66524816023607) (lf 64329148555315) (lf 131953878499386) (lf 66524816023607)) (node (lf 630857) (lf 16846119099) (lf 630857) (lf 630857))) (node (node (lf 6509797393) (lf 139103322218715) (lf 3293509) (lf 6509797393)) (node (lf 132504104607917) (lf 137454793089194) (lf 1179664) (lf 132504104607917)) (node (lf 136902151184553) (lf 68727597867061) (lf 123159664394326) (lf 136902151184553)) (node (lf 15973613710) (lf 1056863) (lf 15973613710) (lf 15973613710))))) (node (node (node (node (lf 2617368583) (lf 62128917192721) (lf 2056415) (lf 2617368583)) (node (lf 1482921) (lf 1826911) (lf 3342667) (lf 1482921)) (node (lf 1080961228892078224) (lf 68726792478797) (lf 128652524994576) (lf 1080961228892078224)) (node (lf 33539064422427) (lf 139104933028021) (lf 136353804124246) (lf 33539064422427))) (node (node (lf 99516339658901) (lf 47834326425623) (lf 3195139) (lf 99516339658901)) (node (lf 15637749927) (lf 123710025212121) (lf 3162467) (lf 15637749927)) (node (lf 3825639475) (lf 909419) (lf 136349643374616) (lf 3825639475)) (node (lf 68723839311931) (lf 2039929) (lf 133056342933606) (lf 68723839311931))) (node (node (lf 50031738724379) (lf 66526426882073) (lf 3309861) (lf 50031738724379)) (node (lf 7315267629) (lf 1108016365787996326) (lf 3457393) (lf 7315267629)) (node (lf 1396146124410372118) (lf 111225898279995991730552880) (lf 1490998) (lf 1396146124410372118)) (node (lf 139101174472861) (lf 1121531562716496056) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 237593) (lf 122060556427418) (lf 3391803) (lf 237593)) (node (lf 1360147563826987022) (lf 136355080093864) (lf 3359103) (lf 1360147563826987022)) (node (lf 106115288719541) (lf 1666395090623021106) (lf 131954281152576) (lf 106115288719541)) (node (lf 5973286983) (lf 14020102025498824769596) (lf 5973286983) (lf 5973286983)))) (node (node (node (lf 5033287691) (lf 16174948497) (lf 137455464202462) (lf 5033287691)) (node (lf 3691323431) (lf 778331) (lf 3408215) (lf 3691323431)) (node (lf 63225475784723) (lf 13429788193594314162220) (lf 138548129792016) (lf 63225475784723)) (node (lf 1414163272302936090) (lf 138555110105268) (lf 128657491050586) (lf 1414163272302936090))) (node (node (lf 5838675991) (lf 122610110881943) (lf 3326211) (lf 5838675991)) (node (lf 15637881001) (lf 123709958095064) (lf 3424615) (lf 15637881001)) (node (lf 12416622771) (lf 1974511) (lf 105563585773596) (lf 12416622771)) (node (lf 95509714830349899516968988) (lf 13872528070710125199416) (lf 133056611369066) (lf 95509714830349899516968988))) (node (node (lf 120409073885339) (lf 136904298930391) (lf 3408175) (lf 120409073885339)) (node (lf 11611234445) (lf 1908841) (lf 3309941) (lf 11611234445)) (node (lf 1107986675685277846) (lf 132506789224625) (lf 105565599039546) (lf 1107986675685277846)) (node (lf 11806492703664571351088) (lf 16980599003) (lf 11806492703664571351088) (lf 11806492703664571351088))) (node (node (lf 204817) (lf 1810525) (lf 3350935) (lf 204817)) (node (lf 7583703081) (lf 13355938164705535279146) (lf 3473791) (lf 7583703081)) (node (lf 106115288719513) (lf 1126035163149394098) (lf 1884262) (lf 106115288719513)) (node (lf 1486246156249423882) (lf 139104127525053) (lf 1486246156249423882) (lf 1486246156249423882)))) (node (node (node (lf 1171471) (lf 63227623530515) (lf 8658067521) (lf 1171471)) (node (lf 127005875314855) (lf 1843423) (lf 3539287) (lf 127005875314855)) (node (lf 102816619602099) (lf 131957302050988) (lf 1245208) (lf 102816619602099)) (node (lf 103916399583387) (lf 16712130743) (lf 126458870415456) (lf 103916399583387))) (node (node (lf 5838921751) (lf 135254830145686) (lf 3514795) (lf 5838921751)) (node (lf 7181131819) (lf 63229100089443) (lf 3457387) (lf 7181131819)) (node (lf 16443187381) (lf 1974385) (lf 123155772080156) (lf 16443187381)) (node (lf 139101174472891) (lf 136905775456473) (lf 136355548954736) (lf 139101174472891))) (node (node (lf 121506572230805) (lf 123159866687640) (lf 3162419) (lf 121506572230805)) (node (lf 12684992653) (lf 66528037642313) (lf 3424633) (lf 12684992653)) (node (lf 35737953558581) (lf 1085498367650955440) (lf 123157785346106) (lf 35737953558581)) (node (lf 12953551024) (lf 16846315707) (lf 12953551024) (lf 12953551024))) (node (node (lf 794641) (lf 68725718605901) (lf 3178821) (lf 794641)) (node (lf 62126769446957) (lf 137454927315179) (lf 85771570872336) (lf 62126769446957)) (node (lf 106115288703129) (lf 2007157) (lf 2031736) (lf 106115288703129)) (node (lf 6241787981) (lf 1139548160517701820) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 1179791) (lf 5973385299) (lf 8657969217) (lf 1179791)) (node (lf 3825541159) (lf 1843297) (lf 3539291) (lf 3825541159)) (node (lf 102266796671155) (lf 7584211051) (lf 126454038577176) (lf 102266796671155)) (node (lf 1126003273486385306) (lf 16577781975) (lf 136354475212896) (lf 1126003273486385306))) (node (node (lf 972878684850651272) (lf 53332287348809) (lf 3440927) (lf 972878684850651272)) (node (lf 128655344107691) (lf 57731273482279) (lf 3285391) (lf 128655344107691)) (node (lf 1499191) (lf 70926084153393) (lf 133051376877596) (lf 1499191)) (node (lf 106115557138589) (lf 136904835801273) (lf 138555109113976) (lf 106115557138589))) (node (node (lf 221199) (lf 12765570287955625000986) (lf 3473719) (lf 221199)) (node (lf 7449436199) (lf 132506789404841) (lf 3375485) (lf 7449436199)) (node (lf 66524279136281) (lf 64329148424243) (lf 136351925076026) (lf 66524279136281)) (node (lf 178126521466952) (lf 2072701) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 6510092313) (lf 123709890977949) (lf 3342661) (lf 6510092313)) (node (lf 106114751733905) (lf 137454927306922) (lf 117657408552976) (lf 106114751733905)) (node (lf 136902151184537) (lf 13724918087124272185396) (lf 126458199326806) (lf 136902151184537)) (node (lf 15973728398) (lf 909407) (lf 15973728398) (lf 15973728398))))) (node (node (node (node (lf 4764852231) (lf 12396644407632368042000) (lf 2023663) (lf 4764852231)) (node (lf 1482925) (lf 6510338139) (lf 3244369) (lf 1482925)) (node (lf 1466419) (lf 68726792478765) (lf 131951059927056) (lf 1466419)) (node (lf 32439015923739) (lf 138555110105330) (lf 138552827412566) (lf 32439015923739))) (node (node (lf 12080873621) (lf 12617996333166656897046) (lf 3227907) (lf 12080873621)) (node (lf 12416589993) (lf 123710025179345) (lf 3309923) (lf 12416589993)) (node (lf 7852171315) (lf 909415) (lf 138548666662936) (lf 7852171315)) (node (lf 68723570860085) (lf 66528306077753) (lf 136354877866086) (lf 68723570860085))) (node (node (lf 3959644179) (lf 66526426865689) (lf 3326245) (lf 3959644179)) (node (lf 7315365933) (lf 130857454854310) (lf 3482023) (lf 7315365933)) (node (lf 101717107957911) (lf 132507192107185) (lf 123157516910646) (lf 101717107957911)) (node (lf 9298010295745849426076) (lf 1121530463204868280) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 237585) (lf 1126021967399051418) (lf 3506491) (lf 237585)) (node (lf 1360147563424301070) (lf 136355549880488) (lf 3383707) (lf 1360147563424301070)) (node (lf 101717107974297) (lf 138005152948403) (lf 1753174) (lf 101717107974297)) (node (lf 7047028807) (lf 14020102025498287898684) (lf 7047028807) (lf 7047028807)))) (node (node (node (lf 2885902347) (lf 132506252353681) (lf 8658067577) (lf 2885902347)) (node (lf 3691307015) (lf 778327) (lf 3424599) (lf 3691307015)) (node (lf 32439284424723) (lf 139104396091627) (lf 85772107743256) (lf 32439284424723)) (node (lf 1414162721943142426) (lf 16712130803) (lf 131956025983066) (lf 1414162721943142426))) (node (node (lf 47832447000599) (lf 135254830153943) (lf 3350935) (lf 47832447000599)) (node (lf 1400875) (lf 123709958095056) (lf 3457383) (lf 1400875)) (node (lf 12685058227) (lf 16040943847) (lf 1277980) (lf 12685058227)) (node (lf 106115557187765) (lf 13872528070710125068344) (lf 136355146301546) (lf 106115557187765))) (node (node (lf 12483526811) (lf 123709622509721) (lf 3440943) (lf 12483526811)) (node (lf 15906218155) (lf 66528037642343) (lf 3342709) (lf 15906218155)) (node (lf 1107986675685179542) (lf 1085498367919587536) (lf 1523770) (lf 1107986675685179542)) (node (lf 106115557171377) (lf 16980598971) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 532505) (lf 68725987057755) (lf 3375425) (lf 532505)) (node (lf 4362477585) (lf 13355938164155175485482) (lf 3506559) (lf 4362477585)) (node (lf 136902151184567) (lf 135256306770098) (lf 1917034) (lf 136902151184567)) (node (lf 5436448843) (lf 1139548161054703836) (lf 5436448843) (lf 5436448843)))) (node (node (node (lf 139279) (lf 63228026216531) (lf 8658034801) (lf 139279)) (node (lf 12215189671) (lf 14967070935) (lf 3391835) (lf 12215189671)) (node (lf 133602945179827) (lf 138554371817644) (lf 117657945423896) (lf 133602945179827)) (node (lf 846779546229620890) (lf 16577880295) (lf 128657893703776) (lf 846779546229620890))) (node (node (lf 118209782161559) (lf 1777753) (lf 3547567) (lf 118209782161559)) (node (lf 129205167038635) (lf 194620672491619) (lf 3178861) (lf 129205167038635)) (node (lf 12685058197) (lf 70926084186217) (lf 126454307012636) (lf 12685058197)) (node (lf 103916399665309) (lf 136905775456441) (lf 138554572243056) (lf 103916399665309))) (node (node (lf 121508719730837) (lf 136354006220952) (lf 3359031) (lf 121508719730837)) (node (lf 15906349229) (lf 66528037642281) (lf 3449251) (lf 15906349229)) (node (lf 35737953558569) (lf 1085497268139327664) (lf 126456320278586) (lf 35737953558569)) (node (lf 12953518256) (lf 16846250203) (lf 12953518256) (lf 12953518256))) (node (node (lf 794689) (lf 68725718605853) (lf 3195205) (lf 794689)) (node (lf 62126769446953) (lf 1126030764565946538) (lf 100065222246416) (lf 62126769446953)) (node (lf 136902151184565) (lf 68727597867123) (lf 2064508) (lf 136902151184565)) (node (lf 15973728464) (lf 1139544861982818492) (lf 15973728464) (lf 15973728464)))) (node (node (node (lf 114910844559497) (lf 7852433491) (lf 8657838145) (lf 114910844559497)) (node (lf 7046832169) (lf 53332555800657) (lf 3318163) (lf 7046832169)) (node (lf 133053122248883) (lf 7584211047) (lf 128653061865496) (lf 133053122248883)) (node (lf 1126002723126591642) (lf 16577781943) (lf 138553498501216) (lf 1126002723126591642))) (node (node (lf 1269787) (lf 66526963769431) (lf 3490079) (lf 1269787)) (node (lf 15704998059) (lf 13208364209916567371814) (lf 3375473) (lf 15704998059)) (node (lf 1396146674501828646) (lf 111225898279995991999184976) (lf 136349911810076) (lf 1396146674501828646)) (node (lf 139101174472885) (lf 1121531563521933528) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 188431) (lf 12765570287405265141786) (lf 3506487) (lf 188431)) (node (lf 7449436175) (lf 136904835915945) (lf 3391869) (lf 7449436175)) (node (lf 66524816023605) (lf 1666395641519816786) (lf 138550948364346) (lf 66524816023605)) (node (lf 56630687899719) (lf 68727329366109) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 368681) (lf 139103053766813) (lf 3211591) (lf 368681)) (node (lf 132504104607913) (lf 1941613) (lf 119856431841296) (lf 132504104607913)) (node (lf 7084382990303170461848) (lf 13724936101522781667380) (lf 128657222615126) (lf 7084382990303170461848)) (node (lf 1712209) (lf 210015311741022) (lf 1712209) (lf 1712209))))) (node (node (node (node (lf 11275468937) (lf 16175079633) (lf 2023647) (lf 11275468937)) (node (lf 12081004712) (lf 794719) (lf 3277139) (lf 12081004712)) (node (lf 32439284441139) (lf 68727060930637) (lf 133050571571216) (lf 32439284441139)) (node (lf 1414163272303001642) (lf 136355885498548) (lf 123159932829786) (lf 1414163272303001642))) (node (node (lf 1237015) (lf 12617996333166656798742) (lf 3260675) (lf 1237015)) (node (lf 11879653513) (lf 123709890961617) (lf 3342691) (lf 11879653513)) (node (lf 4094107701) (lf 16175194347) (lf 100066027552796) (lf 4094107701)) (node (lf 68723570860077) (lf 66528305946681) (lf 138553901154406) (lf 68723570860077))) (node (node (lf 3959644171) (lf 66526963769369) (lf 3326247) (lf 3959644171)) (node (lf 11879686315) (lf 135255501365414) (lf 3391859) (lf 11879686315)) (node (lf 100617327796375) (lf 132507057856689) (lf 131953610063926) (lf 100617327796375)) (node (lf 1581121) (lf 16980599027) (lf 1581121) (lf 1581121))) (node (node (lf 532509) (lf 1126021967399051418) (lf 3522875) (lf 532509)) (node (lf 1450033) (lf 1925227) (lf 3408255) (lf 1450033)) (node (lf 136901614297269) (lf 137455464251635) (lf 1785946) (lf 136901614297269)) (node (lf 7047094345) (lf 139105067180253) (lf 7047094345) (lf 7047094345)))) (node (node (node (lf 5033385995) (lf 50033618231379) (lf 8658067569) (lf 5033385995)) (node (lf 6912663591) (lf 15101321435) (lf 3473751) (lf 6912663591)) (node (lf 63225878470707) (lf 139104127639725) (lf 100065759117336) (lf 63225878470707)) (node (lf 103916399648939) (lf 16712130791) (lf 136354072559706) (lf 103916399648939))) (node (node (lf 5838659603) (lf 1108007568621101206) (lf 3449251) (lf 5838659603)) (node (lf 3959791659) (lf 123709958062288) (lf 3309929) (lf 3959791659)) (node (lf 16443154611) (lf 1958123) (lf 117658213859356) (lf 16443154611)) (node (lf 106115557187757) (lf 13872528070709319761976) (lf 138554169589866) (lf 106115557187757))) (node (node (lf 14631010459) (lf 136903762043033) (lf 3457327) (lf 14631010459)) (node (lf 12685025453) (lf 66527500755017) (lf 3252619) (lf 12685025453)) (node (lf 1107986125593821334) (lf 1085498367919587504) (lf 117660227125306) (lf 1107986125593821334)) (node (lf 106115490054320) (lf 16846315755) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 794649) (lf 53332555816989) (lf 3522881) (lf 794649)) (node (lf 7583834161) (lf 131407546245291) (lf 3539327) (lf 7583834161)) (node (lf 136901614297257) (lf 137455330025650) (lf 1966192) (lf 136901614297257)) (node (lf 6241755211) (lf 1139548161054703804) (lf 6241755211) (lf 6241755211)))) (node (node (node (lf 122891) (lf 50033618214931) (lf 8658034785) (lf 122891)) (node (lf 15436415143) (lf 1827035) (lf 3440987) (lf 15436415143)) (node (lf 133603213615283) (lf 138554573168812) (lf 119856968712216) (lf 133603213615283)) (node (lf 1126003273486450858) (lf 16577880279) (lf 131956428636256) (lf 1126003273486450858))) (node (node (lf 12215058583) (lf 53332287348821) (lf 3383707) (lf 12215058583)) (node (lf 12483657899) (lf 194621209362531) (lf 3244397) (lf 12483657899)) (node (lf 16443220149) (lf 62129722695761) (lf 128653330300956) (lf 16443220149)) (node (lf 139100906021045) (lf 136905641238745) (lf 136355683172466) (lf 139100906021045))) (node (node (lf 990895282651873420) (lf 1794139) (lf 3408183) (lf 990895282651873420)) (node (lf 3288686631) (lf 13282196226605859799080) (lf 3187075) (lf 3288686631)) (node (lf 35737953558553) (lf 1990771) (lf 128655343566906) (lf 35737953558553)) (node (lf 106115490054320) (lf 16846250171) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 4362313753) (lf 68725987057693) (lf 3227973) (lf 4362313753)) (node (lf 106114751766673) (lf 1126030764565946538) (lf 102264245534736) (lf 106114751766673)) (node (lf 106115288604825) (lf 68727597867093) (lf 119861129461846) (lf 106115288604825)) (node (lf 14899871886) (lf 1056879) (lf 14899871886) (lf 14899871886)))) (node (node (node (lf 936845489248239752) (lf 7852499029) (lf 3162371) (lf 936845489248239752)) (node (lf 11879653543) (lf 6510321753) (lf 3490145) (lf 11879653543)) (node (lf 133053390684339) (lf 925807) (lf 131951596797976) (lf 133053390684339)) (node (lf 1548349) (lf 16577650871) (lf 128658296356966) (lf 1548349))) (node (node (lf 3959660571) (lf 53332287348761) (lf 3522847) (lf 3959660571)) (node (lf 1417261) (lf 13208364209366475784230) (lf 3408241) (lf 1417261)) (node (lf 1396146674501828630) (lf 111225898279995991999184944) (lf 138548935098396) (lf 1396146674501828630)) (node (lf 106115557073053) (lf 1121531563521933496) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 1812127759) (lf 122610379350171) (lf 3522871) (lf 1812127759)) (node (lf 7449403407) (lf 136905372803241) (lf 3416479) (lf 7449403407)) (node (lf 66524816023593) (lf 1666395641519816754) (lf 1572928) (lf 66524816023593)) (node (lf 1468229558448218118) (lf 14020102025498824900700) (lf 1468229558448218118) (lf 1468229558448218118))) (node (node (lf 160532187676712) (lf 139103322218653) (lf 3162443) (lf 160532187676712)) (node (lf 132503030800529) (lf 68727060930667) (lf 123154966773776) (lf 132503030800529)) (node (lf 9150418326558640242840) (lf 139104933028083) (lf 131955757547606) (lf 9150418326558640242840)) (node (lf 62127843418129) (lf 2056439) (lf 62127843418129) (lf 62127843418129))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f6192831f0b41 0x12ac2dfc4d50899 0x11be21a846e8b83 0x13022e1c4d509a5) (w 0x154a260c4d309aa 0x139422444d38092 0x171616683a88893 0x171e2c480490aa9)) (q (w 0x10de21b84e307f9 0x138a2e4c4e509a1 0x139423045cb89ca 0x12b621884ac88c3) (w 0x172c26845cd857e 0x11522e7c3fd0b97 0x28c17245c98b92 0x138c27284bc8ba3))) (q (q (w 0x10fe21a843e89c7 0x12f22e9c08f01c1 0x13b41fe44498892 0xc6c19085a08bab) (w 0x176605980e28baf 0x44422084d708a5 0x68c0e5411180fe 0x176e099838a88a7)) (q (w 0x10341bc81a507c1 0x3ac16a833e8bbb 0xebc260833e8bbf 0xc8420682ff059a) (w 0x1786095811a8983 0x178e06480cd07dd 0xdaa2f2c4cf08ed 0xc3417945e786fe)))) (q (q (q (w 0x17ae0b980868bd3 0x127a2f6c207055d 0x3f40ea449f8942 0x10be21784588bdf) (w 0x118a232c43308c9 0x10e621c85f189be 0x11ea232c4650931 0x11140ed847b885a)) (q (w 0x13a627483fc8be7 0x7041f980d103a5 0x17ae0bb85ea8beb 0x113a2fbc3970459) (w 0x139422a45f98862 0x17ee1cf814a88ab 0x12322fec1050311 0x1394244448d89aa))) (q (q (w 0x10ea272c4d10913 0x1314275443b885e 0x1142227c3fd089e 0x137c26e4451886a) (w 0x10ce219843c8bff 0x111221ec47303b5 0x102a216c07f085a 0xa4c20544458732)) (q (w 0x180626f849488e7 0x10342cd46038916 0x10642cd46058822 0x12b42474607882a) (w 0x11662df8458891f 0xf0c09b80a9010d 0x74a2dfc0cf0782 0x182e0e0860981f2))))) (q (q (q (q (w 0x75412883930b7d 0x922dfc16b03a2 0x159202ac13500aa 0xe7c1194135851a) (w 0x14cc02085868c1b 0xc8418e85a88c1f 0x4bc1b2811e8c23 0x13b625084ec86cb)) (q (w 0x181c2cb84170b65 0x6b408981968c0f 0x10c621884c28c27 0x130e18f83230b51) (w 0x161a30ac3230b29 0x185e299859d04ea 0x186606480d505ed 0x186e0d480b30315))) (q (q (w 0x65a264c4d50991 0xc541a7461d8172 0xa1e14385688c3f 0x131c310c4df08ad) (w 0x189609881c48c47 0x662313c4d1075d 0x392314c12b0262 0x135c20f445988b2)) (q (w 0x18ae03f80010882 0x4fa316c4df098d 0x2cc07246238c46 0x108420f80008c5f) (w 0x10862f884a8883f 0x112a254c5ff097d 0x118e23184bf89be 0x156a318c1c5039d)))) (q (q (q (w 0x10d423346338166 0x118623084da886b 0x119e2af81590ae5 0xffc04283870bc5) (w 0x12fe25f84c68c6b 0x12ca263c6350171 0x137c25844b3898a 0x73a262c4570963)) (q (w 0xd24189463582d2 0x18de21a81868693 0x11fa224c44901c5 0x81c154447f89ae) (w 0x18e616582c48553 0xf9231dc1b307e1 0xf44134463d85fe 0x190617f83408c7f))) (q (q (w 0x7d2255c4d50955 0x188424a44d58662 0xf0c0998388892b 0x90c1d64621877a) (w 0x1916082819c8c87 0xef41e080ab05c1 0xaee15d833e8c8f 0xcac324c20703e9)) (q (w 0x19361eb82f28c97 0x74a327c4050459 0x742328c1d50262 0x178408d8653825a) (w 0x41c086862a8cab 0x6cc0d882808c57 0x744052817e8caf 0x25c0a4417f83a6)))))) (q (q (q (q (q (w 0x196e0d7819a8cb3 0x7422f9c5f300fd 0xfc232ec1d5019e 0x4641b8465f84f2) (w 0xeb2331c3d30cc3 0xdd42e5c3fd0b96 0x199e30084e68ccb 0x104413683fd04b2)) (q (w 0x125409f4259850a 0xa1610a810f04b6 0x192a24ac24b045d 0x179424246698526) (w 0xefa102c20503b6 0x34418a4485871e 0x14322f2c353069a 0x7a335c4f100ca))) (q (q (w 0xa6411940098012 0x10ac2358482803f 0x752241c00103d6 0x13b4248466d81f6) (w 0xff2276c22707fa 0x6c40e8466f89ce 0x137426f84e68ce3 0xf7c26fc3fd09bb)) (q (w 0x19ce0e181d089cf 0x124233ac4db07c1 0x13741f244918942 0xcc27644dd87fa) (w 0x19de21a84ee89db 0x117a33cc3fd031a 0x4fc277845f88e2 0x117c0a1447187fa)))) (q (q (q (w 0x19f611a822c8cf7 0x19fe0a48083012d 0x522271c4e307f9 0x11dc0ed468182d2) (w 0xcf425483de88ef 0xb042e882c88953 0x1a0e024818c8ba3 0x76a342c0a305c1)) (q (w 0x4bc1c5447988f2 0x111a343c36706e2 0x1262223c1db08f6 0x19dc1fe447b8942) (w 0x1286019813e8933 0x96a33bc4990311 0x2da333c3fd0cce 0xaa20c7c18f0192))) (q (q (w 0xb641a642a98526 0xa5614a863e8d13 0x198a26ac29909a9 0x10542e2463f8732) (w 0x197e1e5865e8b8b 0x7d22efc4150bbd 0x10a400046638526 0x10ae21580008853)) (q (w 0x2211c4230001 0x109c0004425884a 0x109e220807e8003 0x76a03fc44300fd) (w 0x13bc1fe41db88ea 0xff627583fc8883 0x108a221c4d70945 0x13640ed442389b2))))) (q (q (q (q (w 0x1096267842483b7 0x223ac4cf08ed 0x127421440018976 0x11de24e84788853) (w 0x177a215c46b0855 0x104c229446b863e 0x11e6148823288a7 0xa1224ec28d09d9)) (q (w 0xb442f942858512 0x13c0cc42cf859e 0x128e271834085a3 0x12ee1d684e50449) (w 0xdaa267c1bf03a5 0x2c42f9436b820a 0x135e17f84dc8163 0x522251c2ff0945))) (q (q (w 0x81c15644d9813e 0x96c301822489bb 0x13ae10a82430056 0x12ea276c4db07c5) (w 0x5440e844bb805a 0xbec066831689df 0x56c25d45df85e6 0x12be23b84ae8977)) (q (w 0x1a2e194839d0815 0xc1e18483070be5 0x7540e880cf0205 0x3e40d781d28613) (w 0x1a3e1a581d48d1b 0x102a348c4e30679 0x96a349c293065e 0x74234ac04104ea)))) (q (q (q (w 0x10b425c469782d6 0xf7e17f83de8973 0xbca34cc10103a5 0x4a41be469b865a) (w 0x8c21bec3a9075e 0xdd41ef469d806a 0x1a861b983688d3f 0x114a351c105027d)) (q (w 0x2e2352c0f502be 0x3d40e546a7818e 0xde41bb830702be 0xc5a0afc3e507c6) (w 0x1aa617d864d016a 0x1560e880550075 0x752012c0250075 0x5b40e7403b8202))) (q (q (w 0x534095811e8d57 0xcb4205414f829e 0x1abe193840a8d5b 0xfca358c17b03a9) (w 0xfc2359c30f0372 0x65a0dbc383036e 0x13241ae46b5823a 0x4dc1c4435d89d2)) (q (w 0xb8404183888d6f 0x1aee1eb840a8d73 0xfba35ec0d507e1 0x6bc0e746bf8622) (w 0x1b0e08c86588d83 0x77a362c3310581 0x33405b41d983b2 0x10f423f81ea8d8f))))))) (q (q (q (q (q (q (w 0xb7c16c809683d7 0x11fe18783ee887b 0x11f2364c37507c5 0x3d421641db83b6) (w 0x5b40e840f381e6 0x11dc265837a81eb 0x1b36096811a8d97 0x892362c2d90d89)) (q (w 0x11940c546cf842a 0x177e1ea85de88cb 0xa12368c1050291 0x62a142c02d0086) (w 0x3441f746d3886a 0x1b5e1c483be8dab 0x1b6619783cf0815 0xf3c19683950815))) (q (q (w 0x1b7605482e48db7 0xc1a36fc3930785 0x1902370c2d305aa 0x8408846418636) (w 0x114023842a8043 0x1b9610482ac8dc7 0x1b9e07d817703a9 0x6ec374c17303a1)) (q (w 0x133e07b84ce8dd7 0x186a376c1bb03a1 0x118431e46ef8086 0x191a230c1a90c36) (w 0x472310c6210d72 0x12f41a14647825e 0x190405984488d73 0x1bc61ea840a8893)))) (q (q (q (w 0xdc41b3812f0235 0xb2405180948237 0x2cc2ca46f38582 0x118c0c346f58aa6) (w 0xbec36382f28def 0x1be61e8811a8d8f 0x20c050811f0295 0x102a050c14f012e)) (q (w 0x43c1b0414f8792 0x50c05686448df7 0xcbc35d464581c2 0x1bc619786f08dfb) (w 0x38237fc62d06c1 0xcbc0a7470188a2 0x1c0e19386c6829f 0x3921f4c3e90d6d))) (q (q (w 0x22436846b78dee 0x114421a80e1030e 0x1bde195840a8da3 0x1c1608381a5030d) (w 0xd9a383c2ff07c1 0x1c2e1c6870986fe 0x14e2386c0330449 0xd9a387c559007e)) (q (w 0x18dc2204711871a 0x472389c1a30c6f 0x6560cd819507a6 0xda238ac38707dd) (w 0x4c40cb45db8bb6 0xc3c1e487148e2f 0x6e435a47198372 0x10042f180b88e37))))) (q (q (q (q (w 0x1c7618782f48bc7 0x14fa38bc12b0e2d 0xada137c26d04de 0x10b6216871f894e) (w 0x9bc29882770b21 0x16ae1ba85aa84df 0x1c8628583750a0d 0xfba391c2810555)) (q (w 0x8d4157472586fe 0x9be13786168e4f 0xfba30bc17903a9 0x8d415547298626) (w 0xdc117472b84d6 0xe2434283be845f 0x1cb618f83428d0b 0xd3a397c2cd067d))) (q (q (w 0xb8a398c2d90652 0xb8e1a883550652 0x1a420b7c16f0dbd 0xba2348c40f05fe) (w 0x90c25d47338166 0x1cd6198840a8977 0x7de0fb840903f1 0x18142ce84170b75)) (q (w 0x179e1e385e683f3 0x1816195833105c1 0x173615985cd07f9 0x1cde2ad82430a21) (w 0x143e287839f0a29 0x1ce628982430ae5 0x146239dc16d0dbd 0x166a39ec23d0486)))) (q (q (q (w 0x8fe39e8523047e 0x91e2bc82470a29 0x160a39fc16903a9 0x159211fc23f048e) (w 0x47c0a4460d8c1a 0x1d040c881488e83 0xe5c1b8419187fe 0x1d160bd81d08e87)) (q (w 0x19c2392c3c70e49 0xc742e7474782f6 0xc8c2ec45cf8b8a 0xd2606883488bb3) (w 0x6da34dc3cf0d35 0xca434441b7879a 0x1d260b585428d13 0x179a123c73d048d))) (q (q (w 0xf443a145e7871a 0x1d0e1e6840a8e7b 0x1aca3a5c2990459 0xe3c36246b38792) (w 0x190620786408d8b 0x1bc2385c3c70e15 0x103436446f1852e 0x18f6207863c8d93)) (q (w 0x1b3a146c28d0e19 0xa6432746cf8512 0x1a5614586948c9f 0x1be2361c3990d85) (w 0x21438c46f9872e 0x13ae14484ea8e1b 0x1aa2230c40f08c1 0xcc437946a987ae)))))) (q (q (q (q (q (w 0x173e20a85ce8e33 0x12a2332c40d0cc9 0xe3c16044a9881e 0x177e19785de8e9b) (w 0x1732348c31b0d21 0xc8c22445cd8642 0x1d2e1cd874a8893 0x1a7a399c3230e65)) (q (w 0x104c389469f882a 0x112620784488e27 0x1d3e2ce80690a7d 0xaf21c5c38b06d1) (w 0x4b408f47518566 0x25c1ce814a8ea7 0xb0a3aac083025a 0xb342dd42c385ca))) (q (q (w 0x27c3a047578b4e 0x1d6e09b83be8eb3 0x16da3aec31705e9 0x15e23afc5a3059a) (w 0x1d862cc85870d9e 0x16062c083750b09 0x184e04280b90c25 0x17ea31ac0fd0c69)) (q (w 0xe640a445fb806a 0x4642ed47638232 0x1afe1c386be8bb7 0x1d8a100c201060d) (w 0x15c2183c6c3013e 0x1d962b9857506ea 0x16c23b3c113010d 0x9a23b4c5b506ea)))) (q (q (q (w 0xf341f7476b852e 0x1db23b7c3870edb 0xe2189c3870626 0x44c1c4477184a2) (w 0x3443b741138232 0x34417a43898626 0x1b223aec75d05eb 0xf8a26fc40d09be)) (q (w 0x10dc26d86a18d42 0x1dd616f86d68ee7 0x152276c43709d9 0x1560ea82ab014e) (w 0x4fa053c33108e5 0xf3c2224473821e 0x1de60b6838a8eef 0x7d23bdc0fd039d))) (q (q (w 0xd1c1df877d880e 0x7d21a3c30d0692 0xffc1df877f8696 0xd1e1a383ef0806) (w 0x1e0619283230b3d 0x73a3c1c03f0a61 0xf340cb4347868e 0xd7c25f80e08f0b)) (q (w 0xd1c1c18086897f 0xcac0e780f90ef6 0x1dee0e08086868f 0xd1e1a38787837a) (w 0x185a3c1c0490f05 0xd1e1a3878981fa 0x23c39984c50279 0x1e12262c10f0566))))) (q (q (q (q (w 0x87425747858366 0x79404e82d703e2 0xafc176836306be 0x2cc26280e1057a) (w 0x12b42fc83250566 0x115c316845b0966 0x4f6047810f027a 0x8760ba8179010d)) (q (w 0x13e216bc60b068e 0x15a403cc52d00f2 0x1ac03784fe868f 0x12be0b1808688b7) (w 0x1532262c1bd03a1 0xc8c2b6478b8166 0x1c0638084408f1b 0x5023c7c40f07f9))) (q (q (w 0xe6434047918066 0x1e4e0a881d68d03 0x1de238ec0b50e39 0x4a403f477982c6) (w 0x5b40a4409b8136 0x1e5600b84288253 0x1bea3b0c4910ec1 0xbfc39946fb842a)) (q (w 0x1e6607b81d28f2f 0xe2a3cdc0890585 0x454043467f8cfe 0x1e7e25282b68f3b) (w 0x38407180030121 0x24625982e88007 0x107a070c31b0945 0xb6424244a3808e)))) (q (q (q (w 0x1e8612883c0890b 0xc6c17f80910f1d 0x1b4e36984408f47 0x1e961498209055d) (w 0x21a350c5ff0d41 0x4dc0e247a7837e 0x1eae0dd87a68f53 0x10e60c5843900c1)) (q (w 0xfc41fa83c90691 0xf3c17d43f1855a 0x39402f81428f5b 0x128e02284a280bf) (w 0x69c046808b084e 0x19e40c3870500be 0x110421a845f08a2 0x22e14985ec80bf))) (q (q (w 0x21c2f6c17503a1 0xc8c05986368f5f 0x1e5600c87948c6f 0x1a823d8c3b90555) (w 0x17f602485fd04da 0x61a17ac0c705e9 0xacc3d146a18166 0x4cc09883ee8f47)) (q (w 0x12e625c830a8f67 0xacc33784b105d9 0x4b409881488f6b 0x11161e384448f6f) (w 0x2cc2ec84630315 0x5b416c865888c7 0xdd429f47b98726 0x18442cf47bb8a76)))))))) (q (q (q (q (q (q (q (w 0xdc42b845d78bae 0x76e0ed81de8c23 0x1cc606a80cf0e61 0x1a523dec1ad010d) (w 0x103c2cb4695842a 0x13b613684ec8f7f 0x82c16f80ff06a5 0x1024201871c81ff)) (q (w 0x1c76027819a86a7 0x10762b4841d0abd 0x165a3e0c31f0add 0x185630a831f061a) (w 0x13f230ec4030c39 0x3923e1c50b04da 0x41433b47c58112 0x1f2604987408f8f))) (q (q (w 0x13e23e5c0b30da5 0xcc2b247cd802a 0x1f46186864c8f9f 0x1b2a319c6330b59) (w 0x1b8439646cb83ce 0x116622c81428dc3 0x15a23e9c10f0ced 0x100c1b347d580ea)) (q (w 0xdcc27347d7880e 0x3c0f583c103e2 0x96c11a823b046e 0x101c10a86cf04b2) (w 0x9b42ea847b0922 0xa84136837c801f 0x11f40ef81e103ca 0x5c3ca84230996)))) (q (q (q (w 0x89410b820f0032 0x1274248849f09a2 0x8f401985d5086e 0x7863ea855e83bf) (w 0x12a20f5c0b30d05 0x3541a7420f85fe 0x1b3c02c825a846f 0x31c043423b842a)) (q (w 0xdf6047875084b3 0x21a254c0fd010d 0xb5c2d644cb835e 0x172a341c5af0b52) (w 0x1f6e1b987d9847a 0x102420380950585 0x1f7e07c80868fbb 0x4dc1b447e181fa))) (q (q (w 0xda62038403025a 0x16ec29e86ef0b1d 0x186a377c55b0b5a 0x16ec29e861b807e) (w 0x10442da47e38ab6 0x2cc2d447e58832 0x6b437447e78ab2 0x1fae2f586708fd3)) (q (w 0x7840b9836903a1 0x20c042810286d3 0x1ade05986b68fdb 0x100c3e987730b31) (w 0x1f4c2dc47ef880e 0xbdc17e83e50a92 0x100c02486d3015a 0xbde21b84db0812))))) (q (q (q (q (w 0x110433784350bf9 0x21a2dcc4070806 0x74a2fec7e90d1a 0xfc36947f18362) (w 0x1fd606a80868fe7 0x1024105865106a2 0x1fe60ea81e08fef 0x1fe40b987a700f1)) (q (w 0x10e23fcc1e10fee 0xcc05980150092 0x15142a984ff0b0e 0x1fdc3fc87fb8b2a) (w 0xa6414b819f0aca 0x1bac04347f783c2 0x40406780790ff3 0x4043fd81e10fee))) (q (q (w 0xa642b281e10fee 0x14b23fbc19f052e 0x1ff62b487fb80d2 0x1bac3d347ff8386) (w 0x200e03485389003 0xebc3a7833707c9 0x136c377823d0542 0x10dc24f843509a2)) (q (w 0x1ac40a885d50882 0x2004137880303aa 0x15943ff87e5033e 0x1a426b85368ddf) (w 0x200c14b826f0e9e 0x1f9437780cf0ff2 0xa5c14c87ff033e 0x12420786d289af)))) (q (q (q (w 0x165c2c3859d0166 0x1ffc26b85950aa6 0x7840cf87f70986 0xacc39944d7852e) (w 0x1bac3ef81d28ddf 0x74c08080788fef 0x14da3fbc7f7100b 0x15a2403c32300d2)) (q (w 0x1fde26b81e10fee 0x100c39487db0ae5 0x1f6403985088fb7 0x3dc1f783731013) (w 0x5ec30387db01a2 0x100c33981d302a2 0x7440f0480b8aca 0x203e07b8078901b))) (q (q (w 0x20340a8817b0fb6 0x1f6e26181e103a6 0x202c3ed84191005 0x135c14c856503c2) (w 0x202e2b487f70986 0x1a7c2ec872f03bd 0x13d427e850905fe 0x14143e1850309ee)) (q (w 0x10c422084510a16 0x1f9421b84db07fa 0x39c04380f700e6 0x1bac0e881d302f6) (w 0x1f0e07b808683bf 0x74c0e8807902e6 0xa5c14c856503be 0xda40bd838a83bf)))))) (q (q (q (q (q (w 0x414087859903a2 0x1674059840f00be 0x16542a285530b2e 0x1fdc261880b03be) (w 0x784203840309ae 0xda6201870283bf 0x77a26bc7c70fdd 0x1ffc0f0436986d2)) (q (w 0xdbc3af85a08f8f 0x23c1d783730586 0x1f6423981050112 0xcc2388791047a) (w 0x100c2a1854d0ae6 0x110422f8409080e 0x13f23c8c43709a2 0x1e442b447ef80e6))) (q (q (w 0x1e4630382990aca 0x5ec3c887dd0b79 0xda40f0867302a2 0x5440bd87908fef) (w 0x7841b487c703a2 0x1f1e40185688f23 0x1fdc3c887ff863e 0x1cc27b479186d2)) (q (w 0x100c17a80868fef 0x1e9c0e982f58812 0x202e0ef81e10dd6 0x100c17b87730e9d) (w 0x1a429442f7880e 0x1a429842f785ee 0x4b430c81c48ee7 0x100c3f2877305ee)))) (q (q (q (w 0x9bc1b481df0812 0x67c14b87911016 0x183c20784d685ef 0x15142a985970b3a) (w 0x202c137836905ee 0x1ffc0cf82970f22 0xbd217bc80b06d2 0xbdc0e981d102e6)) (q (w 0x17aa0b9c1e103be 0x20120efc6710d1a 0x7840b981df0366 0xda6034852e85ef) (w 0x13ea17bc2f70ad1 0xa6440484d780e6 0x34407b876d06e6 0x1fc430381510bd6))) (q (q (w 0x183e0d987470ce2 0xda230cc1b30e89 0x181c14c81b30fb6 0x5cc261860f0c32) (w 0x74217bc2f703c2 0x6cc1a9860f8bd6 0xd4c17b856886a7 0x132a17bc17303c2)) (q (w 0x77c0f04353835a 0xd4c3a241df82e6 0x18660f081730997 0x544351c0330d45) (w 0x1a340e885430c3a 0xda40f0817306a6 0xa640ef84e9085e 0x201c17b861903f2))))) (q (q (q (q (w 0x1cc27a41df83be 0x65c08284d70942 0x1fac21780c701ee 0x19c43f8815109d2) (w 0xa640b983530806 0x130c17b87e503c2 0x1a8c3a4461983be 0x74c40781510c3a)) (q (w 0x18640e884e9085e 0xbdc3f2817306a6 0xda40ef84c303c2 0x1d920efc2990c32) (w 0x1f64238837306d6 0xdae2b984070806 0x17f60f085fd02e5 0x77a1b5c03306d5))) (q (q (w 0x5cc3f886eb05ea 0x33c04341df83c2 0x150c0a8836a85eb 0x1f9403c87c303aa) (w 0xbdc2fe84cb0fd2 0xbde0f0817303be 0xda21b5c1af0f31 0x77e14c81df05ee)) (q (w 0x16f440187470fb9 0x7842fe81df063e 0x1e20b9c56902e6 0x5cc37381770ce6) (w 0x19429941df83c2 0x5dc33981df09fe 0x77e0f081730dce 0x142a17bc1770bdd)))) (q (q (q (w 0x1cc27e836989da 0x67c05483bf06e6 0xa5c20381d10c2e 0xbdc3f286e702ee) (w 0x185e03985048bfb 0x14241b485b90e41 0x1fdc3f780730a16 0x1f9433881d1033e)) (q (w 0xa5c17b85fd00f2 0x7840b986e702ee 0xbdc30b436983be 0x5cc3738369063e) (w 0x6c426942f783c2 0x10cc0e8853300c2 0x103c18f85d500ca 0x540ea80fd0b2e))) (q (q (w 0x161c2ce84ff0066 0x77c17b85450af2 0x7840b981770dce 0x7420b9c2970532) (w 0x7840b9816b0f0e 0x77c373807883bf 0x7840b9816b0ce6 0x1e9c0e841df8ad2)) (q (w 0x5ac1b4c6eb05ef 0x5ac01d807889a7 0x17f60f0817309a6 0x9c29d87cb001d) (w 0x1edc09b87550fae 0x67c024831f010e 0x14c4297853901ee 0x1e40ea81d10a52))))))) (q (q (q (q (q (q (w 0xa64269874f00d2 0x7840b9816b0bfa 0x132c0ef8297080e 0x16e43dd400f83c2) (w 0x14e40cf831f09da 0x74429485310a7a 0x134c0b5874f00d2 0xa5c0ef81e102e6)) (q (w 0xc22007c00f0bfa 0x3c0ea87e90f86 0x7840b9816b0bfa 0x13dc18f85b8801f) (w 0x1fbc03985050a16 0x67c07e809f0e82 0x101c33881d103aa 0x1b9c041816b052e))) (q (q (w 0x5cc00786e700f2 0x15d2007c1df03c2 0x15a40ef800f0822 0x3dc07d84ae801f) (w 0x144a0b9c1d303a2 0xa6c00781df80de 0x1bc034850c8997 0x13b60b4808689a7)) (q (w 0x16e63d680cd0d35 0x15ba2fec2990071 0xe40a546178202 0x2a43b186d68c33) (w 0x18760b48083013e 0x1494339c0630a7d 0x1cc03784f08d37 0x17be0b485ee8d47)))) (q (q (q (w 0xf8a390c7b70e81 0xf8e2c285830b02 0x7d22c0c0f703ad 0xe7437847498656) (w 0xea2378c5bd0986 0x13a42e184e7066e 0x1a2c2ed86c2866f 0x1a1a361c39907a6)) (q (w 0x184c1c5475587a6 0xe7419686ba8717 0x1cd61ce87348ec7 0x5410180f10891) (w 0x1dce1e786ae8893 0x73a2c0c1bf0b01 0x1e4620080f9046e 0x1e9e2ae80490b21))) (q (q (w 0x21a3d6c20b09a9 0x1f2e2c081d10376 0x1b623bcc3990ef1 0xfc23047d78732) (w 0x15b4296846184ee 0x1f662a685750ade 0x16c23edc7e30b59 0x16ca3eec5b50cca)) (q (w 0x16ec28485ad0892 0x171429a47e38ab6 0x2cc2d745358f76 0x1e8c2d947bb8aba) (w 0x16dc2d285ad0c66 0xe743e445b78b76 0xbfc37747a38106 0x1414283850b09ee))))) (q (q (q (q (w 0x1f742d946ef8a06 0x24c0c8868a8f93 0x5a407e81cf0106 0x5a40418774839f) (w 0x189e21b86268d17 0x1c2236ac6d50e51 0x70423f4709878e 0x1dd6166862688ff)) (q (w 0x11fa356c3c90d59 0x187a23fc3c9070e 0xb6e04080fd05b6 0x175424f83370541) (w 0x1f7603984f8866f 0x1edc05980890e01 0x1fa60e285370a52 0x140c27b81050c6d))) (q (q (w 0xda404980fb0292 0x39c06785130fd2 0x1cc0e881d5033e 0x1b6c1ce806f00d2) (w 0xec28147e98996 0x1fa419184c300e6 0x40a3f4c4cb0db6 0x118429e47eb81a2)) (q (w 0x1c023f7c5b30b5a 0x14b23cdc0b30f36 0x77c03480f51002 0x15423fbc7e90f46) (w 0x1f72294c5290082 0x9b419b45518076 0x148428b831f06ea 0xcde29285230a3e)))) (q (q (q (w 0x14e429d831f09bd 0x1fe43a7826f0a7a 0x7440ea819f019e 0x1fdc2a8833700d2) (w 0xa6c196840b07aa 0x1e8c1ce806f0996 0x2cc38043378fd2 0x15b407380890646)) (q (w 0x1bac0ea87410a9a 0x1d3e05987f28aa3 0x144c01d855100f1 0xcdc3f4839d00de) (w 0x144c1b487d88fe7 0x1e8c03783370fe6 0xd411943378fd2 0x1b8637083408fb3))) (q (q (w 0x1cea3c5c78b0ad9 0x1eb4278473b85b2 0x1fa614d823f00e6 0x1fa401d836900f1) (w 0xe74037877305b6 0x8d439d84cb0652 0x1d2c11f47e9866e 0x14f23f9c2350536)) (q (w 0x135a3ffc50900ca 0xda43ff823d0fb2 0x132c1ce87f30076 0x1e8c19b82350e76) (w 0xc8c24c44d78fd2 0x1b8224cc5ad0fb6 0x1e8c1b446e1863e 0x1ea236dc4cb0db6)))))) (q (q (q (q (q (w 0xf0435880f5019e 0x77c36d8235073a 0x1a429e473b866e 0x1cec34e8565047a) (w 0xe7426581df0db6 0x153a36dc337046a 0x13c239dc5850892 0x149428f851d0892)) (q (w 0x1cec2bf44f18a22 0x13c434e857d09f6 0x8d41ce87e3047a 0x75407d808689e3) (w 0x156a2c0c5810dd6 0x153a39dc5bb0fde 0x15fc297858508c2 0x1a7439d823d0afa))) (q (q (w 0x132c27881df0b02 0xcdc11a839d00de 0xcde3fb86db09ae 0x1a2c32c875301e9) (w 0x1b62230c3930ee6 0x1d0226bc4cb0726 0xc22278c3930d0a 0x118426b84f10106)) (q (w 0x1962230c3370996 0x135e0e284cb825a 0x3d407d80f71002 0xe4c23085130d62) (w 0x1cb2230c33700de 0x3c6166820301e2 0x1e40ea80fd06d1 0xf3c34342038d46)))) (q (q (q (w 0x1d640ea436988c2 0x1a8c03c86eb0612 0x1c0a101c3690406 0x2dc3ae446187fe) (w 0x7440ea81bf09e3 0x101423080790d0b 0x1962101c20307fe 0x3ec31844618f3a)) (q (w 0x1962318c0830102 0x1bac336811f823e 0x1964329811e8cdb 0xda433686538c62) (w 0xda6101833703be 0xec0ea80f709e1 0x80c1b483ff080a 0x167c22485008407))) (q (q (w 0xda62d085550b4e 0x140c28282ff0e5d 0x45417b44498a16 0x18dc28142f78cb2) (w 0x524082807309ee 0x7440ea819f013e 0x80c19b858105ee 0x13c603c82f783be)) (q (w 0x7440ea80cf08c1 0xcdc17b84f10c62 0x118617f85aa85ef 0x168c2cf83750e0d) (w 0x1542278c5a10b4e 0x140617b81df0406 0xbdc280865300f2 0x84416742f7866e))))) (q (q (q (q (w 0xea409181f1060a 0x1ed4399835d06be 0x2cc15983750cca 0x143c11f85210a46) (w 0x1444292851d0a36 0x18b4258843709a2 0x38a091c7810cde 0x112400a80f10fce)) (q (w 0x1eac07e85b706d2 0x11042288437097a 0x21a078c0e70f02 0x6fc07883698dce) (w 0x3c637581d103aa 0xa6c037812300f2 0xcdc1cf83990276 0x1e610182f70726))) (q (q (w 0x134403485350a71 0x1612224c781086e 0x8f429783e304ee 0xec0e8819f0892) (w 0x48c078849900f2 0xe641c9843709b6 0x80c3c082f7073e 0x1bc14d813b066e)) (q (w 0x1e40b5851280f3 0x1a5c289407980de 0x1e603780790386 0x21a078c32f0d8d) (w 0x1e43fd4123813e 0x80e17f84e680f3 0x9de1cc83d30bb5 0xe741e981190715)))) (q (q (q (w 0x5ac338429b8ec6 0x1e40ef80690a5a 0xbde1ba85ce80f3 0x8de07c823703a5) (w 0x15ac2b987750add 0xe2e0df8608866f 0x4a2007c283001d 0xcb42dc41298726)) (q (w 0x112614986e487c7 0x11fa07fc32b01fd 0x5dc02a447f810a 0x5de16f87b880ab) (w 0x1afa273c4150e5d 0xc8c35b4501810a 0x14d60b686d68a1f 0x8ea2a8c39f0d39))) (q (q (w 0x1034370423b8512 0x57e20d815e8513 0x382273c31d09cd 0xe4c30e40e1881e) (w 0x168e1cd85d08b03 0x16cc2bf87690c85 0x33404345ab8a3e 0x176e159856a8b73)) (q (w 0x1cfa304c39d0d59 0x58c262461d81f6 0x19dc0218536898b 0xbfc2ca45378c6e) (w 0xddc0b082008c63 0xebc19f834306f2 0x42416741618752 0xd7c18183050422))))))))) (q (q (q (q (q (q (q (q (w 0xdd4159873306ba 0x13a426483fd0966 0x80603c85688213 0x13a108c27904c1) (w 0x1824261404f84f2 0x138c27342cf8b7a 0xaba181c31f05fe 0xc0c2be430584aa)) (q (w 0x138e2c2857b0afe 0xc22304c72b0cc9 0x9d426f46538f46 0x10c4144466d8352) (w 0x81c182468b8f1e 0x182630484de8d3b 0xc7c01587610ba9 0x15e42cb823f0a32))) (q (q (w 0x189c33287568057 0x142403585228af3 0x1ade03585248d5b 0x144c35fc06b09f1) (w 0x5a40e987c30daf 0x130a36dc1d102c6 0x145a370c5bd0ec6 0x14ea27ec4fd00d6)) (q (w 0x13ca372c52100c6 0x9d428684f380d6 0x1ab427e86e509be 0x187404344fd8d36) (w 0x6c40d684fd0dcb 0x1b8436d819f035e 0x167413784de8db7 0x1642137c59b0b32)))) (q (q (q (w 0x14b211dc6c90476 0x8ec2b386e784ea 0x12343378601046a 0x8ee21b84db09d2) (w 0x1c1e28580650a7d 0x8ec2bb82750a5d 0x14ea11dc70709be 0x163a2bbc50700ca)) (q (w 0x8ec2c1853d0d2a 0xc2402a87070aee 0x9bc337860102d6 0x1a5c0cf81b10dc2) (w 0x6bc37280790db6 0x8ee36d8697035a 0xabc137c1fd0511 0x8d439b8239034a))) (q (q (w 0x142a29ec6650c12 0x1a5e29e86958d6e 0x13ee28a806b09f5 0x141e290806b0a0d) (w 0x3dc35684fb0d2e 0x58c07385ab010e 0x7440e9815102d2 0x12f403c802b0476)) (q (w 0x156234bc43709a2 0x17141d485a90212 0xdd413582ab046a 0x1bbc35b810989be) (w 0x64420282f309e2 0x754184809f0e82 0x10dc26d84d10ca6 0x141c0cf866f0962))))) (q (q (q (q (w 0x6ec0df831709da 0x8ec35684fb09fa 0x1a5c0cf80790056 0x13ec104830489f7) (w 0x141227dc0790056 0x13ac135844900d6 0x147c2c685590092 0xc7c2d9857f0b62)) (q (w 0x8ec03c802b09f6 0x5402484628057 0x4242ae85910b5e 0x16dc27184f10dde) (w 0x1d040c884050d0a 0xc243f6809f038a 0x10dc26d84d10ca6 0x15a4073866f0962))) (q (q (w 0x7440cf81d5019e 0x1e411d802b02d6 0x15d437384de8213 0x15cc3fc819f0ace) (w 0x75406781090c3a 0x15c4015816b03a2 0xc2430b81d48213 0x42418f85bd0f46)) (q (w 0xae11d802b02d6 0x199412180630a5d 0x196c025866b0ce6 0x5440b48103018e) (w 0xac1ec81d103a6 0x18c29c41098d5a 0x118e12a82aa8477 0x19ac33984df04d6)))) (q (q (q (w 0x1ab4084819f0362 0xd4c0b941098402 0x4262b881090c3a 0x9ac2ba84df0ae5) (w 0x67c1ec84e384c2 0x4242b8816b03a2 0x9ba084c6e10056 0x153c1578245034a)) (q (w 0x199429e82350a2a 0x39c2d586950c12 0x12f40e881d302a2 0x696356843709a2) (w 0x7140c8827b04c1 0xc2406787ed013e 0x8040d2802b03aa 0x6fc34d426f8212))) (q (q (w 0x5440b184ed0c12 0x1ab40d2819f04de 0x11220d2c1090402 0x9be0cf84df04d6) (w 0x149404381bb0ce5 0x1a6a137c0cf04de 0x5442768609099e 0x67c137865103aa)) (q (w 0x69430e820102e6 0x9ec23141738ae6 0x166429080630a76 0x5ce015807902e6) (w 0x1fb404f819109c5 0x754067819f0206 0x98a0c8c16b03a2 0x9ac17a81bb009a)))))) (q (q (q (q (q (w 0x15d40cf84db0d92 0x10dc01581910c3a 0x5ac0ea81d10212 0x1bc42b8857302e6) (w 0x3e4257402b8056 0x17bc084c1d103a6 0x19ac03184f282e7 0x4042f787ab0323)) (q (w 0x5ce01581730056 0xe2c182820d0321 0x5cc32881d509da 0x5ce01580790ad2) (w 0x15dc26f826b09b9 0x1e42b4803b0aea 0x5cc0b581d1033e 0x5ac0e887ab0056))) (q (q (w 0x15cc01585ef02e6 0x1e434e85688077 0xc64103866282e7 0xec03c8569034b) (w 0x1604043402b8056 0x14d201dc0cf035a 0x2a61c980830152 0x1862137c7cb0389)) (q (w 0x4b40b683930b7e 0x33c100830904de 0x75405480f50076 0xefa137c02b02da) (w 0xe4c096813702ee 0xb6408f417782da 0x2a413781770a6a 0x5b407a81d50076)))) (q (q (q (w 0xd0a015c02b0726 0x15ac0fe85cf074a 0xc1439c83370ade 0x10dc25e85650ae6) (w 0x1414035851e8153 0x13e4032852c80d7 0x7440e1861d02ef 0xac0e887870056)) (q (w 0x16e43b3878484df 0xb663b78389061e 0x1552182c27f0a59 0xebc16582cd0582) (w 0x153c2ad85590e6e 0xcde1c383f0861f 0x1c041d2c0b30ad9 0xc3c05482c30112))) (q (q (w 0xe1c36a840107fe 0x21c23f843709a2 0x5440b580e70ad2 0x5a40e982d900f2) (w 0x1e1c01584c504de 0xac1378169059e 0x182c2f7808684df 0xac262826f0587)) (q (w 0x704091874084df 0x5b407a81d50366 0xac262826f0726 0x48e0b481d08057) (w 0x9be08c83d30ef1 0x111a16cc3310f35 0x1904175800303da 0x17ca001c2ff0166))))) (q (q (q (q (w 0xddc16a82d303fe 0x190c0b080e106f2 0x156439b84f70aae 0x153c288855b0aba) (w 0x58621b84d1097a 0xb3416983770005 0x189c2e5875705aa 0x19bc2588437097a)) (q (w 0x3820f6c3fd0bf2 0x90c157852503fa 0x1e5a175c1ed046a 0x16ec2d282ff0576) (w 0x12f4059870105d6 0xaee33784b1086e 0x14742cf82430ee9 0x139a15dc2bb0b5a))) (q (q (w 0x160c2bd857d05fe 0x10dc25e82bb0b0a 0x11ac2ee842c8577 0x142a175c2ff0f2e) (w 0x136c25e82eb002a 0xae433784b1086e 0xc3e1fe85f90bb2 0x1fc14481ff08ed)) (q (w 0xde41bb82d505a6 0x147412186430c4e 0x16b42d7857d0a06 0x12f409d82bb05b2) (w 0x584035843709a2 0x2fc07b86d900d7 0x9bc2b480e7095e 0x74c0e8815102d6)))) (q (q (q (w 0x1e401583990246 0xc643bb84c282c3 0x424015816103ff 0xa6c18341098246) (w 0x58631b856c8247 0x4240e681230a99 0xe9436841238056 0x67c09182438882)) (q (w 0xe6408481cd01ce 0xac1cc86d90056 0x754137854c8247 0x7b2144c02b0246) (w 0x166c2ca8247061e 0x1302035c13b00d6 0x164c2cd8595048e 0x7f400442478576))) (q (q (w 0x190c1bc83770d16 0x12f4175857d0a3a 0x12c421b84db09a2 0x126412382b90cde) (w 0xd5c03c813b00d6 0x34c05f81510732 0x5a425781bf0d36 0x5ac015826f0512)) (q (w 0x1ae084812303aa 0x1ac3f3870f0315 0x5a40cf84af037e 0x9bc144866f0be2) (w 0xac084812303aa 0x62c2ee802080d7 0x15b417f86370166 0x19bc2f8843709b6))))))) (q (q (q (q (q (q (w 0x62c0928020817f 0x1eec29286430c6e 0x15cc05f85850b5e 0xd5c09d80eb01d2) (w 0x13440b58151033e 0x9bc33785f1086e 0x15bc015810903aa 0x1b64091828900d6)) (q (w 0xac0ff802b0732 0x17bc361854c8043 0x90a035c02b0042 0x39c0cf802b0732) (w 0xe643b9810903aa 0x1ae035802b0042 0x1ac0b581730041 0xe6401087730f1a))) (q (q (w 0x5842a640218056 0x162a035c1b3033e 0x1aa05fc6370a6e 0x75404f8681020a) (w 0x840b481d10056 0x39c18c80a880d7 0xac22281d30ad2 0x840e8816b00f2)) (q (w 0x8401583c70e6a 0x84262806b0ef6 0x1314161802b0fae 0xbdc2c940218042) (w 0xae2ce85990b2e 0x1f2431385790ebd 0x2a618e877480d7 0x4641e982770cfd)))) (q (q (q (w 0xc0c2ca41098732 0x165c2c9859b0b3a 0x7f439385ce8247 0xb34273872d08c2) (w 0x58611d851e824b 0x13c40b081250d35 0x12f40e8819f01ce 0x15cc370843709b6)) (q (w 0x49607380790246 0x193c20583d90e45 0xe7c370806b046a 0x39c03c81230042) (w 0x48e092857302a2 0x8b411a806b0ae5 0x48c0d881d102a2 0x1ae3708021073e))) (q (q (w 0x74c0ea81af09d9 0x14ca035c06b0ca2 0x1bf4035412380c6 0xe7c3aa8021073e) (w 0xb342b5406b8042 0x4962b787650756 0x15cc08c80790055 0x17ec2a88235049a)) (q (w 0xae010806b02d6 0x1ae3a0809f023d 0x74403580830995 0xac010839f03aa) (w 0x10dc268812482c3 0x5840a885d7024b 0x7520b0c02b0b6e 0xbfc273817381ce))))) (q (q (q (q (w 0x1b440cf81d083ff 0x5ce2ae87bb02e6 0xe7c0b981ff0ad9 0x175c21b84bd0882) (w 0x1b420b9c02b0042 0x39c05982eb034e 0x136c0ea8357073e 0x110421b84310966)) (q (w 0x169c2aa859f0f1e 0xac2eb802102e6 0x16720b9c56f02c2 0x8d40fe82af0c62) (w 0xb3405484e70686 0xa0ffc437097a 0xbac124824500fa 0x15542cf851b03da))) (q (q (w 0x136c25881ff0b4e 0x10dc3378451097a 0x175c09d80790882 0x5440b083570056) (w 0xe0b980e702d6 0x67c31e829d0ad1 0x8d40fe81d3055e 0x10dc054869109b6)) (q (w 0xc0b981510bae 0x15ac2ba856d059a 0x135a001c5730ade 0x75439080cf013e) (w 0xac010839f03a2 0xc010839f0db2 0x4960a8812480fb 0xe7c36c85bd00fa)))) (q (q (q (w 0x1aa03ec0030042 0x1f40e881d50376 0x494010839f0056 0x1e42ce402b8b7a) (w 0xe7c36c802a80fb 0xe2b980030042 0xc015c3310b45 0xac01040038042)) (q (w 0x15343368566824b 0x15420b0c52d0ae2 0x1ef40e84173849a 0x7b62f7868d095e) (w 0x58c37641ff8006 0x14b430d856c8477 0x90e22084350a9a 0x90c35783d502c1))) (q (q (w 0x7fc0108003073e 0x8410081730d36 0x81c14082ac82c3 0xc643c0840b07aa) (w 0x804001839f02c2 0x6ec08f41618042 0xe7c0ff84af03a2 0x17bc0b0838b0042)) (q (w 0x192208fc5730006 0x5ac0ea41618652 0xd1c03181010a32 0xc08f81610a66) (w 0x8ec043416180f2 0x73c0b081ff8716 0x161a08fc003023e 0x1b4c08280430e7a)))))) (q (q (q (q (q (w 0x16540d480b30c6e 0x1e42a9807d0a66 0x354312407d8f02 0x40410681d505c6) (w 0x1f40b981910d32 0x4241cf87730bde 0x7fc010811f0006 0xd1a03ec0030bde)) (q (w 0xb6c0ff86690f5a 0x47c3b9807d0652 0xe0018021073e 0x1e1403ec1450465) (w 0xe2404086c10b72 0xf3430983130ede 0x1d0c197839f0366 0x18fc0018021073e))) (q (q (w 0x184c19387d08213 0x18d41e68501010e 0xe64330411f8366 0xc1e68109023e) (w 0x96c1ad83aa8213 0x159c3c182cd03d6 0x15b42b585730ae2 0x7ea08fc54d0ade)) (q (w 0x9fc08f401b8036 0x15a419b826b04f2 0x13a423d84350b86 0x5440e685d50882) (w 0xc16784c500d6 0x424010839f00f2 0x47e031852c80d7 0x70c0b581618a26)))) (q (q (q (w 0xc03581d303aa 0x841cf8003029e 0x53e26c865880d7 0x84203ec39f00f9) (w 0x1d3c299416b878e 0x15320b9c5530b2a 0x5cc082816b017e 0x7540cf81c3029e)) (q (w 0x841cf807903a2 0xdc205fc0030212 0x2fc1e3839f00fa 0xc0358021059e) (w 0x841cf806b0db2 0x494010c2010c96 0x1f60e0879880d7 0xab40e9834907e5))) (q (q (w 0x21a05fc27f0386 0x11140e784c50c16 0x8403580030652 0x8601a85648007) (w 0x15aa01ac27d04c9 0x10140fa406b864a 0xd61e580348213 0x15bc2ba83df0ad9)) (q (w 0x9ec026412587f2 0xa1c141829504c2 0x5ae09a863f07a2 0x5ac0b9c28b0acd) (w 0x646141826082d7 0x6a60b9828704f2 0x13842e1867d0751 0x70616683f90506))))) (q (q (q (q (w 0x704092826b0321 0x15bc2ba839f06ea 0x15cc1258620824b 0xa1c2b8856b024a) (w 0x6a409a839f02d6 0x9e418b412582e6 0xbec17980cd04c2 0x4941438283065e)) (q (w 0xa0c0fa412582e6 0x82436b416b8802 0x494143824d02d6 0xffc141822d026a) (w 0x8b2092c135024a 0x19a4143416b8496 0x4d426a8125824a 0x64410382868323))) (q (q (w 0xac125874a8323 0x4d40928191050e 0x49620081f48057 0xa1c015803708f1) (w 0x4d4015c287049a 0xffc116419187fe 0x98409a82830322 0x8b20c8c1730506)) (q (w 0x8b20d4c24b0722 0xa0c08482830056 0x42612585728057 0xa1c15382830459) (w 0xdd4166820e8383 0x15c42b9856b0ada 0xe6c2ef85750ade 0xfec10381c10722)))) (q (q (q (w 0x644143827904d6 0xa9c2fb802b03fa 0xa1c0c882830056 0x16d2015c173026a) (w 0x16ca09ac415081a 0x96a0b9c40d081e 0x14620c8c02b0092 0x157a0e0c6a308b6)) (q (w 0x113c072406d80da 0x6420e6c02b011e 0x16ea0e7c04908ca 0x105c2b94135826a) (w 0x105c2ca41ff8ad2 0x8060c080b30c66 0x167209ac1730269 0xb42107c7e50f7e))) (q (q (w 0xac33342118366 0x18601580608477 0xa82121c02b04b5 0xac11342458056) (w 0x8a60158228844f 0x972112c02b0449 0xac33242478056 0x96e01584708493)) (q (w 0x110212ec02b086d 0xac27442658056 0x9de015866e84df 0xff2140c02b0ba9) (w 0xac25d42838056 0xa260158678850f 0x1732145c02b0e25 0xac1ae42958056)))))))) (q (q (q (q (q (q (q (w 0xa7601586768537 0x382150c02b0f1d 0xac02f40e18056 0xaee015843880bf) (w 0x1b4a161c02b0e01 0xac3e942cf8056 0x1e6015807885a3 0x80a054c02b0151)) (q (w 0xac00142038056 0x5b407c81d48007 0xac3ce836c8057 0xe340b683bf05be) (w 0x100c34782ac8057 0xac1b685e1077e 0xae38883d3071a 0xb4e2ba84130abd))) (q (q (w 0xb4a16ac08f08b1 0xb4a015c70b0056 0xb4a16cc61f0952 0x10041e782d90f22) (w 0xee41db83810e16 0xa9420542d98056 0x1c2c195838d0bca 0xa9616c802b076e)) (q (w 0xbec3f0818f03ad 0xa9419382d306e2 0xac1c083b905b2 0x15c4154838d0e16) (w 0x29418a83548057 0x1974043418f8102 0x1e241b383810772 0x15c438582d3071a)))) (q (q (q (w 0xa9c15181250116 0x9a2015c02b0116 0x98413d804d809a 0xa3c37b4125851e) (w 0xa9614782608547 0xabc1f4834b0789 0xd5c0e881d5054a 0x1c0a154c28f0056)) (q (w 0xa9c04385e5035a 0x7441528789046e 0xcac15483b305ae 0x8dc04342a98546) (w 0xaa40bc8175076a 0x8b211bc2a30656 0x1c6a151c3910522 0x93c11842a9879a))) (q (q (w 0x127c1224231801e 0x91620b823d0502 0x93e030843f04c9 0x57a004c0d30011) (w 0x99412e846f09b6 0x9da069c4130346 0x2cc144415f8bfe 0xb661ce82c885a7)) (q (w 0x107216fc2150475 0xe4c35d42e38526 0x157c20d856e85d7 0x81e103841c85ef) (w 0xc0e300803d0485 0xbda103c20705ed 0x81e17182070e92 0x892171c7170d69))))) (q (q (q (q (w 0x23c01682bd091e 0x43c25f422587ee 0x62a15ec3f7011e 0x1592060c0c50182) (w 0xc9c17940c5845a 0x15920c5c56d0792 0x782179c0c50722 0x124411442f78cd2)) (q (w 0xc3e37f8276860f 0xc4e105832b06a1 0x1d6a0cac6eb0329 0x3c12941318262) (w 0xcde2598282862f 0xbfc207825d0ce9 0x114422f86448693 0x34439282e28697))) (q (q (w 0x1ca21a8c3cd018e 0x1eba1adc0850706 0x2e21aec78906a6 0xf343d98717061a) (w 0xdb619285d286cf 0xa3423983a70df5 0x123424d845f0066 0xa3610a84970992)) (q (w 0xf920c5c30d0315 0x10143be415f82be 0x7440528258861b 0x68c0af425983a6) (w 0xdc632e820682bf 0xa6a15dc19f0575 0x81c13b429b8566 0xbb619b82ec86ef)))) (q (q (q (w 0xcde2ad81590a95 0xe062c680490ab1 0x35606a83eb0629 0xdda1c4c67b04c9) (w 0x43c14443998c5a 0xe7e17785e28513 0x5b407a803b03a9 0x8a410d82188077)) (q (w 0x87c1bd4219844e 0x136c0d1815f07c2 0xa4c007421b84ba 0x92c3d08038844f) (w 0xb2417587808453 0x7821bdc3930632 0x1dc418b43a58526 0xe641b0422b8456))) (q (q (w 0xe42b282150b7e 0x15c414782910ace 0xd8616b856e862f 0xdcc18b800f0bf9) (w 0x514082822b0782 0x1024164806b0232 0x15b2115c1470726 0x102c198832f0bb6)) (q (w 0xdcc089835f079a 0x4642b881050726 0x8a43ea41138456 0xe4c2af81130782) (w 0x5ac01c4113828a 0x15d208cc3930b7e 0x1e4208841906c2 0x44a08cc1190ad2)))))) (q (q (q (q (q (w 0x51c1bd83770c5a 0x1e2089c22b0232 0x5162b785690832 0x15a42b9841700f1) (w 0xe6007803882d7 0x534051825302dd 0x101c043800f0072 0x75201cc29902da)) (q (w 0x5b400781c101ee 0x149201cc16b0072 0x15a403c841100de 0x3e01c800f098a) (w 0x18cc10084170aa5 0x5c412886de8073 0x28e362856e80f3 0xee07a81b30075))) (q (q (w 0x5ae20383930005 0x1b520b7c1190005 0xc22100c3c706fe 0x198a04fc1d5013e) (w 0x4b417a42298412 0x5b407a81d50c3a 0x5ac0b7814b01eb 0x53404f800302da)) (q (w 0xc0b6816b02de 0x5b408c814a82df 0x10542b941198726 0x3d408c414b8ade) (w 0x27c07ac16f0296 0x1c243a0409f82d2 0xe4c0b48083013e 0x27e20785748107)))) (q (q (q (w 0x5bc04181198ade 0x5ba041c16f0296 0x5b418441698296 0x20e07a808302d2) (w 0xcac3db877f0d55 0x4a437b8365077e 0x21a07ac08302da 0x3d60b680f506e2)) (q (w 0x4a60b187b703a1 0x3d40b1c64903f1 0x75207ac0830656 0xc0b681290fbe) (w 0x28207ac08301ea 0x51c08a812f090a 0x28c0a740a182da 0x2860b683330142))) (q (q (w 0x4b409b84850cb1 0x2860b680a10d56 0x1bdc043843d0f21 0xa050c0a102da) (w 0xcac07a80a102c6 0x58c0b540a18106 0x20c19580a10726 0x7fa050c0830bde)) (q (w 0xb5c00180a385ae 0xcac32480830142 0xa4c00740038106 0x10642b740038006) (w 0xa4c0b4400f8ad2 0xee001803b028a 0x15ca041c1130299 0x7b401d40a1881a))))) (q (q (q (q (w 0x21415440038006 0xe4c04181488077 0x3d613c82a48107 0xbda08ac3cd0c75) (w 0xca416d412985ae 0x51610e8206826f 0x7320a3c237040d 0xf341084149864a)) (q (w 0x2ae055818e829b 0xd9a0a7c32106f9 0x33c1a84163810a 0x5ae207820282d3) (w 0x2a20a2c1450269 0xf5407840a9882a 0x5be19282d482db 0xd220afc41302bd))) (q (q (w 0xc6c0b5418f8636 0x7361e485e882d7 0x14620f6c6eb04b1 0xfb2091c4d30246) (w 0xcdc2a042038d7a 0x158c0ac85b28423 0x1bac1a3421d8a8e 0xc8c16941c18382)) (q (w 0xd341f385e48457 0x9443d242378802 0x6960d285bc84a7 0x155a152c7b107e9) (w 0xaaa154c5590636 0x33c06883f30806 0x159414882f285a7 0x81c001871885ab)))) (q (q (q (w 0xb6c12e86b885b7 0xc6c14982af03fa 0x1b141c7856f0ada 0xb8216dc2cb01ce) (w 0x4a604082db0252 0x31c09483c905f1 0x1c942b8412981a2 0x1bea16dc0cf01a2)) (q (w 0x149c016810f0c46 0x144a170c50d0a62 0xa162b38543050a 0xbd61de837305c2) (w 0xbd41ff83b107dd 0x9fc135815102f6 0x34409482d304f2 0x3dc1848003019e))) (q (q (w 0xbd616d808105ae 0x1434293815705c1 0x1dc28941578a56 0xf141b981570abe) (w 0x55e13c827f02fa 0x101c157801d000d 0x692003c3c3004a 0x97400ec3190582)) (q (w 0x5441d881cb08da 0x20404280e7000e 0x68409482d304fe 0xfbc1ff83bc800f) (w 0x94003855e804b 0x3440948157040e 0x21404082d3019e 0x1e169827f0a5a))))))) (q (q (q (q (q (q (w 0xb7a012c30505a5 0xe4c1358043003a 0x145c03b8560803b 0x1c03c8025003a) (w 0xb6c09482f5040e 0x582003c2d304f2 0x1e4169801d84fe 0x31c01d40258252)) (q (w 0x153406780d10e4a 0xa8c2b28007004a 0xffc1cb8714800f 0x3440428291045a) (w 0x14a2012c007019e 0x19c2af40438f06 0x2cc16740778a5a 0x31e21d806080f3))) (q (q (w 0x15c418782150acd 0xc08282070aca 0x44c1018373092a 0x6e41f980cd032e) (w 0x9841e682930726 0xd02089c3cd0526 0x44c1c3412981de 0x44e1e68203010a)) (q (w 0xc4408987350bad 0xf3414986b307e6 0x6e438e41138372 0x44c13f8279019a) (w 0x85414d4157879a 0xbcc2b685710ad6 0xaba0bec2a70ace 0x25c04141a18526)))) (q (q (q (w 0x682101c0810772 0x9e40d2837302fa 0x80c00182070226 0x2140ab876f07de) (w 0xa4c1e687350372 0xcbc175870c8227 0x44e31f82930226 0x6640cd811704b1)) (q (w 0x2cc1b6415787a6 0x66e1ff82fa82fb 0x6862b180710a09 0x157c0dcc07109f1) (w 0x85414681908407 0x91613682448323 0x7d2146c0030abd 0x1044341429b8412))) (q (q (w 0x14b2151c207082e 0xf82160c28d00ce 0x90a0e5c1cb0672 0x1e543cf42438c06) (w 0xb3e05985d906da 0x110c3ca8149056d 0x3a4075842700fe 0x1fe0598797059e)) (q (w 0x3cc1ac84cd0435 0xbfc38282e90516 0x99421a82a10966 0x3ce0d1818f0636) (w 0x41c14e8059027d 0x68c132845f02a6 0xd64365833e80b3 0x1c14174828b01e6))))) (q (q (q (q (w 0x10d415084b30862 0x68c0c7821f04ca 0xc6c17f815f03e6 0x3cc0f380b081e7) (w 0x38419f815503e6 0x11bc150843108a6 0x68c0c7821f04ca 0x3bc18d82ff02be)) (q (w 0x156c2d6833302e6 0xc6c199817300b2 0x96202cc55b0b5a 0x67c27740b18bda) (w 0x42c109836281c3 0x12d425b841f08ea 0x27419c830b0972 0x79400580050186))) (q (q (w 0x11443a880e50586 0x18b414184ad04ca 0xacc17681f104ee 0x9fc155400b8646) (w 0xeac0e48342813b 0xc8c059805e8187 0x41c086807e80bf 0x17c22884b3021e)) (q (w 0x17e19182650506 0x106429182d70a3d 0x1fe2088525082e 0x39634c831f0a3d) (w 0x1512079c127084d 0x1462085c5470832 0x96401d407f80fe 0xee04281b30006)))) (q (q (q (w 0x7440e9816902fd 0x49e04281b30006 0x55c2fa827f009d 0x13e01d81b3079a) (w 0x4fe28480730b35 0x13d41d685c90941 0x31a039c073047a 0x13fc2508033002a)) (q (w 0xdcc09f80730a8a 0x65c303876d020a 0x5440bd80d1007a 0x1a340ab836b04b2) (w 0xf342b281d103a6 0x13c01d80850366 0x47201dc1270006 0x742027c0030e16))) (q (q (w 0x13e0d9804f0256 0xf3402780b1032d 0x10642c3404f8366 0x1fb40bf40738b1a) (w 0x6cc063c00303a6 0x1d0a068c669009e 0x1ca4177836f0742 0x4cc3d987170256)) (q (w 0x34434c81d102fe 0x6cc1e680030526 0x163a068c04f0076 0x97c2c4858d0152) (w 0x15c41d082df0816 0xbbc1b7803d04d6 0x181c2de81150e52 0x1ecc38b812b0c52)))))) (q (q (q (q (q (w 0x5fc0a881630266 0xf34001856503a2 0x34411f803b0366 0xc2a140d1809e) (w 0x22417282c4827f 0x394037861482a7 0x54c0e980e70586 0x2b405280d10c0e)) (q (w 0xe7c0e98163018e 0x4cc1e687b30e2e 0x744027800302fe 0x4ac0a640c78366) (w 0x4cc32f811504fe 0x6cc0e8800302fe 0xec30780c7009e 0x106437a403b8366))) (q (q (w 0xe601c82d70fce 0x1eea027c4190545 0x81c01c85530822 0x9201cc56d0166) (w 0x21c0938025849a 0x74c1718117014a 0x6cc01d878503a2 0x81c001878b079a)) (q (w 0x2842ba40c7815a 0x346063824b0143 0x81c0d686e904a9 0x3f405581d481cb) (w 0x4d434680e5010e 0x892055c2a7040e 0x8dc2b382cb042a 0xc0c1a540e587b2)))) (q (q (q (w 0x85436784930916 0xacc07281470ace 0x144c2b5802d011e 0xfdc01585430d12) (w 0x39c13582070006 0xdc418a8119005b 0x159411a856d03aa 0x2ac12882a7040e)) (q (w 0xb2072c0c701a2 0x15b42b785e5068a 0x9441538565046a 0x34405580e50776) (w 0xb6063809f018e 0x6bc06a83550289 0x3941dd802d03a6 0x34405582a7040e))) (q (q (w 0xa4c26e402d818e 0x22c063802d0232 0x142c2078504805b 0x31c01681188117) (w 0xb62b680b30a9a 0x27e103868d06b9 0x74c38b80a5010d 0x7e41e681b303a2)) (q (w 0x27e103868d013e 0xd6c0e982010d69 0x83c30383cd0366 0xc0168039013e) (w 0xea016c0ad040e 0x15c201cc2930352 0x10442d3409f87a6 0x104427f40ab8b26))))) (q (q (q (w 0x4fc10340c78a16 0xe44118852481a3 0x8c428c40d583f2 0x7e41c880d50822) (w 0x3961a9820681ab 0x165203fc07f040d 0x17040a7404f809e 0x10442a4411586da)) (q (w 0x45e10380030a8a 0xafc1c882230ac9 0x45416583bf06c6 0x112c31683f70566) (w 0x113421781430956 0x45a093c08f06da 0x7c2b2412b8066 0x49c2b8838d0256))) (q (w 0x11342178143004e 0x2ac08b836d011e 0x21c0ba812f090a 0x3f4073810503f2) (w 0x13c051820701f2 0x7e3348207005a 0xa38232 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(1,1581239),(3,9335174021313803460781),(4,62871116281949232743776401),(5,2596455473157795774643870345019430),(7,16107962497),(13,15973728400),(14,139103322218648),(15,1085496165070676097),(16,100615582834774),(18,9335065929422571151513),(21,1121528813466951794),(22,15704530987),(26,1139532766213546138),(28,1139547610023469243),(29,139102583791803),(33,119859250954267),(38,1126021967331672220),(39,128657893892202),(42,8302034751046783672473),(44,614088988508747883508341940279),(47,4722929494952654626871),(48,157231907782670),(53,1884271),(54,1572889),(57,1080987070502019162),(59,1573020),(60,4722861937656555069466),(62,139101174341777),(63,123155503915032),(65,1121499123901980838),(69,1135039057157431312),(72,15680227917992938979370),(77,1819518574713471015),(78,1139534415682797725),(79,16845856882),(80,16913465473),(81,1135035760971751553),(83,137455464145121),(84,544997684231733304),(85,1135033564968001638),(88,136902151209131),(95,76473782516628172838543517),(96,1414190210337841178),(97,62481180045574414184449229666988458049),(98,135254830153814),(99,1135030261064409104),(104,1056822),(105,309521583996848018457052586043),(106,9298167937673712377880),(112,12952510521),(114,103916399558785),(120,16779141306),(121,1747430194349965352),(122,139104999973083),(127,136905372278929),(132,123709622509688),(133,1080987068086100022),(136,34456378341592113233592338),(137,1139534413333717165),(138,34760565385583352403591210),(139,138553498542134),(140,16913399937),(141,1126035163081818294),(143,1277977),(145,15033663640),(146,137454054760634),(147,338961782639408939906253042287962061406250),(148,111225898279995991998988353),(152,1121531562716274869),(155,9298244509318174482601),(158,297140370178357800864439533623),(162,1135039059909247105),(164,576517380843585550),(165,16644964481),(176,1278104),(181,563013732679901276),(182,15772377274),(183,3800277004654282457102),(187,1278096),(190,11142315362309506523184),(191,9150454358654328406168),(197,139104396075114),(199,563013732679901244),(200,36574249208860685067837495),(202,477901681577580705850852589721),(205,135805659865258),(208,131954281414768),(210,15436882031),(219,1139547609687875765),(220,1179713),(224,123158255804560),(229,63144820487807105766540395606845128760),(230,139104396099819),(231,3394610782212651966506),(236,1468229558783762438),(237,3763514135191721926662),(239,1245281),(240,1835200),(245,1414189112973811762),(246,869298093652418713),(251,1704078),(252,138555109933185),(255,16644833409),(256,76473745663680669208248497),(257,1573008),(258,3542153209056254820368),(259,1572993),(263,138554573062273),(264,9150449853955188408377),(268,846853145309220564801958363154),(270,9150666030035837517881),(275,1826969),(276,15973752977),(277,576519580135342106),(279,9076798002144061341848),(285,4722861929412298424346),(289,1544785255830536218),(290,37783396470472290853380176),(291,1558295504352788506),(292,4612231017211601027128),(295,576521227187961870),(297,136904298406033),(300,106115490021547),(301,4722861909618672943126),(302,27717009518),(306,28992077934),(311,28186771566),(315,27918336110),(320,28723642478),(321,28455207022),(322,4422015949713788341712424331051037),(323,38690090862199362336251929),(324,38689869474233485082574874),(326,1499200),(330,4722884455657577693222),(333,130856985018513),(338,626472924218550064532705214649),(340,1080992565912526906),(349,6973134995331714564110),(350,2616718075720597477497947719860266),(352,1499292),(353,576521228664520742),(360,38689869474234035106930714),(362,136904298922070),(363,139104932995265),(364,130857387352230),(367,38689869474251629440720922),(374,4722861937659105329194),(386,139103322218524),(387,1932092074401251350),(390,2023632),(393,132506990280849),(429,76473782584190414391574709),(436,869293695672983697),(438,1360143716006101034),(448,1080983769819512859),(452,4722861909068581486614),(453,132504104575133),(466,1827008),(497,133606435250349),(528,2941243),(529,216055242899462),(530,218254266155014),(532,222652312666118),(533,224851335921670),(535,3449143),(537,3514655),(538,3547451),(543,3547423),(548,15101296785),(552,3547439),(554,3383607),(559,3547447),(563,136352327213111),(569,11437499272096421175318),(573,3514715),(577,3911052058430999183366),(580,3383639),(582,3449175),(584,3514711),(590,4722861927213006635063),(592,1396163716999209010),(593,213858971246598),(597,3449191),(600,3416427),(609,16108044399),(611,9335169529810549293227),(612,3449203),(615,106114483200145),(626,3088727),(627,13577348635934797389872),(647,3947873480190435049486),(734,16108011631),(738,13872496542763753201752),(739,1035947773545725979),(744,1117027963626176743),(747,131957100691567),(748,1360145915297792014),(751,138554573152475),(755,139104933011634),(757,106115288629401),(760,3416379),(764,3481903),(767,3416445),(770,16040927400),(771,136355549806721),(774,122058072834134),(776,137455463710834),(789,17833685210871661313736710),(791,11142328875307411750926),(796,130857387212905),(799,16308986039),(803,134706416238771),(806,130857723322555),(807,16040788183),(810,106115355820211),(811,995415377369866427),(820,1974497),(824,106115422945437),(835,1135044561695850739),(838,132504104689837),(841,137455464177889),(847,114852565094406983399596124),(848,1414189110893436978),(850,96718677800186443045756969),(851,15704924331),(852,1135039063466533051),(856,136902151110809),(863,1179673),(866,16712081639),(867,137454927306938),(870,103916332564659),(871,12618090910408166268950),(874,76473782561672416254722225),(878,136355549880497),(881,224854087524358),(884,106115490029721),(885,106115020071065),(886,106115221594269),(889,135255904018614),(892,1094495120404201654),(894,135255702618299),(897,137455128633530),(907,1126002723596443818),(908,16510673078),(911,224308023312483),(913,9298172445126194561180),(920,1121528813870096557),(921,1630362445917470779),(929,1139545961628680379),(930,136902151209113),(931,1121502422637977753),(932,16175055056),(934,136905171468519),(936,108203104102101054196080678),(947,842273747646120104),(949,16779010202),(951,76473708765686720051503284),(960,15705358447),(962,1139516821147631786),(964,136905372475561),(966,1917039),(969,106115489988665),(970,27179237391),(978,15101264017),(979,1135026965348057115),(983,1121502422705209512),(992,1966191),(994,1360178904069128206),(995,131956428996720),(998,1179663),(999,14361747479),(1002,1835073),(1006,1179745),(1013,1080994214576455824),(1016,106115422879901),(1018,130304812941480),(1022,1835164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577384,get4 s2577384 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577384 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4ae10380030ca9 0x7440bf80250bd5 0x96103803b0006 0x1d141c8824b045d) (w 0xec36a812f004a 0x81c001812b079a 0x960518293003e 0xc1e686470da9)) (q (w 0x8040908201040e 0x81c00180250c0e 0x81a00fc0a3003e 0x7e00f802583a6) (w 0x1b32051c6690231 0x81c00181218366 0xc09081188257 0x472097c01f040e))) (q (q (w 0x81c001802b06ae 0x284097801f025a 0x7c10380030242 0x476095801e8057) (w 0x40407f87f50625 0x81c0fc8015018e 0xac00f812d023a 0x23c39880aa81ff)) (q (w 0x67c0c0850f038a 0x1572095c11703f2 0x1592097c5530822 0x9c014803301aa) (w 0x39409b80ab02de 0x7c082802d040e 0x21a06ac02b022e 0x23c0df80ab026e)))) (q (q (q (w 0x354097850f0256 0x81c07f811d022e 0x7c096819f020a 0x83a055c02b009e) (w 0x2ac10380030242 0x81a00fc01f0056 0x1044299402b8382 0xac04340ab8a7e)) (q (w 0x9407e810101f2 0x1bc2b4402b840e 0x2aa03fc07f01ab 0x21c06381bb00ca) (w 0x81c06780fd0202 0xac03f817b03aa 0xae334820703f2 0x43c3a88421030d))) (q (q (w 0x19a40ff406587ee 0xae103802b05ae 0x15c203fc39b0e85 0x1a9c3c240ab8bce) (w 0x156420c8552818f 0x14e420c8532819f 0x7ac01f8073006a 0x33c087818d007a)) (q (w 0x181c08582010ae2 0xac2048003009e 0x39c071844b0be2 0x9406383f7005a) (w 0x52a012c207003e 0x81c0e8816102f6 0x100401280bf0056 0xac08c8409040e))))) (q (q (q (q (w 0xd63158186804b 0x52a027c02b0231 0xac00740738056 0x101420080a6817f) (w 0x23c28740a7817e 0x150c2b6856b021e 0x29c2f385710a9a 0x6cc0cf801f0006)) (q (w 0x52c1038025009e 0x3ec3e640258056 0x22a027c207004a 0x13c0ea408b802a) (w 0x13e039820702f2 0x81c04381bd06b5 0x13c03984010056 0x7443028130814f))) (q (q (w 0x81c0538145010e 0x13c03984050056 0x1ac41048008809f 0x81c04580f703a6) (w 0x1f43e640098102 0xac0278009040e 0xac0078073004a 0x5441b981268013)) (q (w 0xba419a813d057a 0xacc08a844b0962 0x43c1d183f706da 0x164c20c85a0801f) (w 0x81c0018094804b 0x243a682dd0592 0x33c0078025071e 0x15c4103801f018e)))) (q (q (q (w 0xac01680e70402 0x1594142854c804b 0x9e413f824b0a5a 0x40c152800704d6) (w 0xc0a880a50fd6 0x15c40e88293040e 0x7c063802b0402 0x1e10380250e8a)) (q (w 0x1c07b80fb0f5d 0x15b410381d3040e 0x1e10380030a86 0x23c007833b00c9) (w 0x15bc2b6854d0ad6 0x6cc0cf802b005a 0x1e0688207000e 0x1c007c38f0de5))) (q (q (w 0x2ac00482070006 0x464015814b003e 0x2607880078056 0xbec04381ad0161) (w 0x81c19387890d1a 0x7c01c8118803f 0x2600382070012 0x1c00483c90145)) (q (w 0x10540c5856e8013 0x2417385730142 0x312003c0bf000e 0x261108291072e) (w 0x7e02481a30311 0xa2408780d90711 0xf442b84025800e 0xb61cb85708057)))))) (q (q (q (q (q (w 0xe1201cc3cf0ae1 0x1c1d6404f86ae 0x1ce00383aa80cb 0xf9203ec0070679) (w 0x1c19f408b800e 0x28e1ca85708143 0x131a052c0070685 0x18fc2b840a786ae)) (q (w 0x2c634385708157 0x127205fc00704b5 0x1c12e40c5800e 0x33e0038264818f) (w 0x9da068c00704dd 0x1c14040d9800e 0x3c6003828281cb 0x15c207cc007050d))) (q (q (w 0x1c14a40fd8df2 0x40e1ab876e81ff 0xb0a085c11b0ae1 0xf8c2b84115800e) (w 0x46600382d0822f 0x8ea08dc0070291 0x1c16f411d800e 0x49e00382ec8243)) (q (w 0x8aa095c007049d 0x1c03c412d800e 0x4be00381ca80f3 0x2a094c0070251) (w 0x1c061400b800e 0x1e003805e8187 0x242004c0090ae1 0xc5202fc0f10566)))) (q (q (q (w 0x2ea048c0cd05e2 0x3341788091079a 0x14602880568123 0x34202bc10f017d) (w 0x1bca05dc6cf091a 0x1f742b441318146 0x4d60ef85688267 0x48a012c0250255)) (q (w 0x9fc06a401d803a 0x153200ec513003a 0x15cc2b2803b0322 0x8241578251049a) (w 0x157c00185430ace 0xa4c13c830500ce 0x760bb801d04d6 0x35610a82430d9d))) (q (q (w 0x26e15a809b06bd 0x17a07cc37501f1 0xc1c072412385fe 0x4f610482b0826f) (w 0x15ac2b6808f01fd 0x7b40ca40ff8a86 0x1fc01d413f8362 0x51625580d080ff)) (q (w 0x144a0a3c4050335 0x67c0c3406d80da 0x3d61e580f48293 0x48a02fc32100bd) (w 0x60c0714123863a 0x5160a287508297 0x360c3800d0311 0x22e0d380c10115))))) (q (q (q (q (w 0x1bca060c28f0559 0x2f419686c707fe 0x84036414d8276 0x142010c0030c1a) (w 0x68c0e7807704d6 0x159c2ba8021042a 0x32420183d50792 0x2dc19686c70196)) (q (w 0x150c001855f017a 0x862a680ad029a 0x8405e8117016d 0x146334856e8043) (w 0x7ec16c80130f89 0xa4c09a40b78662 0x17e405b80cb844e 0x2de2b6832301e2))) (q (q (w 0x2da03dc07b0a25 0x2d601080ad016a 0x1b401181650271 0xc36281cd009e) (w 0x14c09c4023865a 0x17440db838302ce 0x6d40cc80230d52 0x24c3b380870582)) (q (w 0x2e419683d705b2 0x841ce80ab016a 0x25417282c68047 0x13e19480b90102) (w 0x12f404486390141 0xc7c07780c7022a 0x19340e682fd0ade 0x28c03f855f014e)))) (q (q (q (w 0x8405686f3080e 0xcb402740538046 0x13e0118053080a 0x8c027838f0e31) (w 0x9643748512809f 0x12c296807700c6 0x841ec82690326 0x8c3794053852e)) (q (w 0xf409f81e080c7 0x1a406a85130a5a 0x854019823d01f2 0xe3c05185650ae6) (w 0x15a413680630736 0x159c01185430042 0x1fe027857500a6 0xf4020813f0a59))) (q (q (w 0x1c8c32b81ec8083 0x10406a82350556 0x144c01984070042 0x15cc2b3821501f2) (w 0x15d41cd8565071e 0x1060118543009e 0x24e15782090371 0x8d436784e500c9)) (q (w 0x1042af84670126 0x15942b9803306ea 0x15d4203839b071e 0x1fc0298567009e) (w 0x8c37980230a86 0x8b412680368083 0x19c423340938466 0x1224268806502a2))))))) (q (q (q (q (q (q (w 0xdd415582350d9e 0xe3c2b285730066 0x14b403184070736 0x1fc020826b04ea) (w 0x14c2b3804f0aea 0x8c2a180210262 0x8cc3e740218662 0x10240478143004e)) (q (w 0xc64068842f080a 0x2ac3088543020a 0x101420080210ad6 0x101420486fc8047) (w 0x3fc005805e804f 0x4ec1ed80270ada 0x15ba005c56b011e 0x1062b681230656))) (q (q (w 0x2c2ba86fd0ad6 0x842028409015a 0x9c020400b8046 0x1ea013c56b0aea) (w 0x25c2b4808302e2 0x33406481130206 0xc2af80850102 0x8c0058543004e)) (q (w 0x2e2005c0ad0042 0x1014204800b0dfa 0x2c19780bc8017 0x8e36380bc8017) (w 0xb2c19c834f0add 0x17c0a280cd022a 0x2b42b680b90d4e 0x150c04783250016)))) (q (q (q (w 0x4d2013c0210ad6 0x7ec2038693044e 0x150c013811b0026 0x2c010856b015a) (w 0x1061d281fa804f 0x3bc2b786690fa9 0x17e4020801301c6 0x9c001855f01e2)) (q (w 0x15ac192800b015a 0xc4c27c40278042 0x157c07780ed0ade 0x38c2a180e70006) (w 0xc940fd80130236 0x100c04880f10bf2 0xc9400580ad004e 0x2f2013c0210ad6))) (q (q (w 0x46a020c039013e 0x8c0558543015a 0x15ac013800b0082 0xa6404940218042) (w 0x4c0104023805a 0x2e065800b03f6 0x16c367829f0241 0x9f4026402180ba)) (q (w 0x38405f402784c2 0xb52016c10f0232 0x10611085730212 0x56c02b831f00a1) (w 0x1042a680230052 0xc2a181350fe2 0x1c5c2a6404d8a26 0x8cc02b83ff0dda))))) (q (q (q (q (w 0xdc014815b063e 0x15bc04380230016 0x15a400182990082 0x13408080fb01ee) (w 0x77c28980030a86 0x144c35f8513023e 0x5ac1c5856e8053 0x51c02a856d010e)) (q (w 0x8c00586eb06ea 0x9fc020822d0aea 0x934155826b0006 0x8e01481770532) (w 0xdd40b581470ad9 0x8b42ba856f0016 0xaac135801d0082 0x2414c82af041a))) (q (q (w 0x26014824d0046 0x7637584cf06d1 0x2601480230012 0x243fe801d0051) (w 0x784004c0090266 0x8e02c85ba803b 0x2400e82090405 0xa6432781f4803b)) (q (w 0x9340f0401d803a 0x240368009003a 0x7609780728013 0xa6019810f0285) (w 0xde2da831b0b5d 0x1572020c0070b15 0x1362ad82110492 0x32c0fa820b0035)))) (q (q (q (w 0x76a028c329009f 0x1840f180050472 0x33c21f81370176 0x39423d824703de) (w 0x120a002c121042a 0xbc2ec80e30022 0x3bc002805d0062 0x114423d824703de)) (q (w 0xae406780e50242 0x160048565042a 0xcc4002829b0a11 0x7842b7854d0092) (w 0xc7c065805100e2 0x157c2b380510ade 0xcc405185d0800b 0x1122002c051000a))) (q (q (w 0x5b4002401184fe 0x80c10680c0805f 0x1461e580268063 0x32c01580270161) (w 0x6140a140278146 0xc413d807680a7 0x140c17f850a80ab 0x7d40fe82090252)) (q (w 0x1542b7833100e2 0x32c06384bd01ea 0xbc02a84c3051a 0x8a02cc00503c2) (w 0x4f202ec21d02b2 0xaa427b804d046a 0x11b4268801c809b 0x11541ba81a30bfe)))))) (q (q (q (q (q (w 0x15c239803708ae 0x9ec2b78023009a 0x1c4033805d0a5a 0x150c00485650066) (w 0x78407a805500b2 0x9c2af8005005e 0x32c0284005800a 0x9e02485668047)) (q (w 0xcac027402f8a9a 0x1360158124806f 0x484135844909f1 0x159c03880090aca) (w 0x1403581e1005e 0xf740e484e6805f 0x72027c5c50152 0x15aa00ec15d06f2))) (q (q (w 0x1242a64051800a 0x80c106874880ab 0x72405240578196 0xab411a81fd0152) (w 0x32c166827f013a 0x12f403b856f0aea 0x1442b98057018e 0x314088405983c2)) (q (w 0x22c00e81dd0482 0x68c352801f01a6 0x11b408e82170a9a 0x10d406384db09a2) (w 0xf74061401d819e 0x13c120820500fa 0x159400e827304e2 0x134425e807500e2)))) (q (q (q (w 0x15bc1668009018e 0x15cc02a805700b2 0x159c02881e1005e 0x15d2002c00500d6) (w 0x68c0c7401d8046 0x11240d084f70a06 0xf6c2ef857306ea 0x13403b827b003a)) (q (w 0x78403b827b0062 0x162af800500e2 0x2cc093842b0e3d 0x7e06e818c803b) (w 0x752011c5d90ad9 0x2240a882c50dba 0xcc4019802908e6 0x130c068842f0a9a))) (q (q (w 0x242b280030a86 0x9c016402f82da 0x242b280330063 0x1f042a680030a86) (w 0xcc4001800f005e 0x35c0a481d6801f 0x129c04d402f81ce 0x11437180af0852)) (q (w 0x464350800d030e 0x10d406884c9021e 0x52a006c08d019e 0xbc006802500b6) (w 0x114421a81510052 0x34406780bf085e 0x43c00485650066 0x182006c0030a86))))) (q (q (q (q (w 0x115c21985f1003e 0xaec0eb401f88ba 0xa40a880db01be 0x1c0a00fc01f08e6) (w 0x3c006878d07aa 0xcc00f40258572 0x150c08780090aca 0x3408080270006)) (q (w 0x4cc01282b9001e 0x19a4007401f8a9a 0x3cc250400f803e 0x23431580350946) (w 0x38c317809901d2 0x344217805b008e 0x1594067843508a2 0x1e9a00fc0b30012))) (q (q (w 0x9602483810082 0x75c31581510941 0x39c07580e9011a 0x94011862f0386) (w 0x10bc02d80470702 0x1594067845101a2 0x15b400185430012 0xcc400781308047)) (q (w 0x7c3e3400f8006 0xac01e826704fa 0x8c021401f8196 0x3404780288047) (w 0xc00485650a86 0x3c2eb80d1085e 0x168400385a6801b 0x96059811b000f)))) (q (q (q (w 0x23c07387930281 0x67c003802782fa 0x10bc012805b00f2 0x150c067845101a2) (w 0x7640f440078006 0x120423e801d0432 0x10942118027090e 0x5c086819f0002)) (q (w 0x4ac09680790032 0x150c0198007003e 0x33c248842f08a2 0x3f42b280e501a2) (w 0x3c2eb800304ae 0x6aa000c00d0ada 0xadc03487330602 0x129423485930b42))) (q (q (w 0x12c41ed8795004e 0x4340cf842f08a2 0x364003812b020e 0x4b403c80d1019e) (w 0x15942a180230066 0x71c00680010012 0x15b400785d70006 0x46a003c16d0003)) (q (w 0x16c2e3808f00a6 0x1c2a185650066 0xc00480d1085e 0x32c0fd4007801e) (w 0xcc0958013001b 0xc2a180090aca 0x16f40008007065e 0x62a68037001e)))))))) (q (q (q (q (w 0x1e1ea80310071 0x12400bc02d0215 0x49417d8567080a 0x15940198001000e) (w 0x153400185430012 0x400781a50016 0x14b413d8262800f 0xf4024803f0ace)) (q (w 0x101400b40198196 0x4ac00981fb0802 0x1e0400485650066 0x3c0018543000e) (w 0x32c000854d0032 0x1e065801a8003 0x12004c0090ac9 0x42af40058002))) (q (q (w 0x5e00081e0801f 0x13e2003c229000d 0x3c038806d04a6 0x60028001002e) (w 0x67400040058096 0x5e1ec8000801f 0x200cc09f0001 0x1d1c000401b8156)) (q (w 0x601d8000803b 0x7e3fe801d0269 0x32007c105001d 0x143fe40238802) (w 0x2c2002c0170ed6 0x1b3c0fe8019061a 0x15d411e8033048a 0xc00085730a86)))) (q (q (q (w 0x144c3fe81e1003a 0x1244002856700de 0x15bc18f856901ca 0x5e0048221006e) (w 0x23c01e800f0285 0x15ac20080330256 0x1c067845f0662 0xdc2b7831f002e)) (q (w 0x15ca005c00b0012 0x9442ba826b0d3e 0x1b400884490f4a 0xc00d82c10406) (w 0x3642ff800b0a86 0x5c003832f0ada 0xe01b856f063e 0x84000801f0161))) (q (w 0x14248856703c2 0x15a4004822101ca 0x7dc27c84050412 0x4c00a8023001a) (w 0xdc2b7831f0006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  intro h16 h23 h59 h61 h67 h69 h73 h79 h95 h97 h99 h101 h103 h105 h106 h113 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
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
  have u80 := (R u16 Z777 16)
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
  have good : Claims4 f s2577384 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2030,(R u127 Z3254 127),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u82 Z906 82),(R (R Z2380 u102 102) u106 106),Z3665,(R u82 Z906 82)⟩,⟨Z1228,Z2757,Z3912,Z1228⟩,⟨Z1447,Z2995,Z4121,Z1447⟩⟩,⟨⟨(R u1 Z423 1),Z2170,Z3318,(R u1 Z423 1)⟩,⟨(R u82 Z998 82),Z2456,Z3763,(R u82 Z998 82)⟩,⟨(R (R Z1287 u73 73) u81 81),(R u63 Z2817 63),Z3937,(R (R Z1287 u73 73) u81 81)⟩,⟨Z1503,Z3068,Z4154,Z1503⟩⟩,⟨⟨(R u15 Z622 15),Z2231,Z3488,(R u15 Z622 15)⟩,⟨(R u18 Z1083 18),(R (R Z2641 u99 99) u113 113),Z3828,(R u18 Z1083 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2883,Z4034,(R (R Z1366 u31 31) u59 59)⟩,⟨Z1541,(R Z3120 u128 128),Z1541,Z1541⟩⟩,⟨⟨(R (R u15 Z750 15) u31 31),(R (R Z2323 u101 101) u105 105),Z3589,(R (R u15 Z750 15) u31 31)⟩,⟨(R (R u23 Z1151 23) u31 31),(R (R Z2696 u100 100) u114 114),Z3876,(R (R u23 Z1151 23) u31 31)⟩,⟨Z1414,(R (R Z2935 u59 59) u61 61),Z4069,Z1414⟩,⟨(R u34 Z1800 34),(R Z3199 u61 61),(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R u103 Z2046 103),(R u127 Z3260 127),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z917,(R u63 Z2394 63),Z3716,Z917⟩,⟨Z1242,Z2768,Z3916,Z1242⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z3016 u106 106) u114 114),Z4127,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z518 15),(R Z2196 u59 59),Z3325,(R u15 Z518 15)⟩,⟨(R u82 Z1009 82),(R Z2482 u128 128),Z3786,(R u82 Z1009 82)⟩,⟨(R u18 Z1303 18),(R u127 Z2837 127),Z3945,(R u18 Z1303 18)⟩,⟨Z1510,(R Z3092 u59 59),Z4158,Z1510⟩⟩,⟨⟨(R u15 Z634 15),Z2243,Z3536,(R u15 Z634 15)⟩,⟨(R u82 Z1107 82),(R (R Z2646 u99 99) u113 113),Z3837,(R u82 Z1107 82)⟩,⟨(R Z1389 u95 95),Z2901,Z4049,(R Z1389 u95 95)⟩,⟨(R u16 Z1623 16),(R u127 Z3152 127),(R u16 Z1623 16),(R u16 Z1623 16)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R (R Z2328 u101 101) u105 105),Z3603,(R u16 (R u15 Z781 15) 16)⟩,⟨(R u23 Z1186 23),(R Z2722 u61 61),Z3883,(R u23 Z1186 23)⟩,⟨Z1425,(R Z2960 u113 113),(R u97 Z4086 97),Z1425⟩,⟨(R (R Z1874 u33 33) u39 39),Z3222,(R (R Z1874 u33 33) u39 39),(R (R Z1874 u33 33) u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z2067,(R u63 Z3267 63),(R u1 Z213 1)⟩,⟨(R Z941 u17 17),(R u127 Z2414 127),Z3722,(R Z941 u17 17)⟩,⟨(R Z1259 u17 17),Z2794,Z3924,(R Z1259 u17 17)⟩,⟨Z1480,(R u127 Z3050 127),Z4132,Z1480⟩⟩,⟨⟨(R u15 Z530 15),(R Z2221 u99 99),Z3335,(R u15 Z530 15)⟩,⟨Z1032,(R (R Z2487 u80 80) u128 128),Z3803,Z1032⟩,⟨(R u82 Z1325 82),(R u127 (R u103 Z2849 103) 127),Z3951,(R u82 Z1325 82)⟩,⟨Z1529,Z3101,Z4162,Z1529⟩⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z2268,Z3543,(R (R (R Z670 u69 69) u73 73) u79 79)⟩,⟨(R u82 Z1115 82),Z2656,Z3858,(R u82 Z1115 82)⟩,⟨Z1394,(R Z2909 u128 128),Z4055,Z1394⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R u127 Z3162 127),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z2335,Z3620,(R u16 (R u15 Z785 15) 16)⟩,⟨(R u23 Z1192 23),Z2735,Z3895,(R u23 Z1192 23)⟩,⟨Z1430,(R (R Z2964 u105 105) u113 113),(R u97 Z4098 97),Z1430⟩,⟨(R u34 Z1911 34),(R Z3226 u128 128),(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩⟩,⟨⟨⟨(R u23 (R u15 Z317 15) 23),(R Z2089 u33 33),(R u63 Z3272 63),(R u23 (R u15 Z317 15) 23)⟩,⟨(R u18 Z971 18),(R u127 (R u103 Z2425 103) 127),Z3739,(R u18 Z971 18)⟩,⟨Z1274,Z2806,Z3931,Z1274⟩,⟨(R Z1496 u95 95),(R u127 Z3057 127),Z4138,(R Z1496 u95 95)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z2226,Z3462,(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),Z2594,Z3817,(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,⟨Z1337,Z2872,Z3957,Z1337⟩,⟨Z1535,Z3113,Z4166,Z1535⟩⟩,⟨⟨(R u16 (R u15 Z725 15) 16),(R Z2297 u61 61),Z3575,(R u16 (R u15 Z725 15) 16)⟩,⟨(R u23 Z1141 23),Z2678,Z3868,(R u23 Z1141 23)⟩,⟨Z1401,Z2921,Z4061,Z1401⟩,⟨(R u34 Z1719 34),(R u127 Z3166 127),(R u34 Z1719 34),(R u34 Z1719 34)⟩⟩,⟨⟨(R u16 Z792 16),Z2358,Z3639,(R u16 Z792 16)⟩,⟨Z1223,(R (R Z2751 u101 101) u113 113),(R u97 Z3905 97),Z1223⟩,⟨Z1438,Z2978,Z4115,Z1438⟩,⟨(R u103 (R (R Z2007 u99 99) u101 101) 103),(R u63 Z3235 63),(R u103 (R (R Z2007 u99 99) u101 101) 103),(R u103 (R (R Z2007 u99 99) u101 101) 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z2031,(R u127 Z3255 127),(R u1 Z100 1)⟩,⟨(R u82 Z907 82),Z2382,Z3670,(R u82 Z907 82)⟩,⟨(R Z1231 u87 87),Z2761,Z3913,(R Z1231 u87 87)⟩,⟨Z1455,Z3004,Z4122,Z1455⟩⟩,⟨⟨Z497,Z2185,Z3319,Z497⟩,⟨(R u82 Z1000 82),Z2462,Z3765,(R u82 Z1000 82)⟩,⟨(R u18 Z1290 18),(R u63 (R u23 Z2821 23) 63),Z3938,(R u18 Z1290 18)⟩,⟨Z1504,Z3071,Z4155,Z1504⟩⟩,⟨⟨Z628,Z2233,Z3495,Z628⟩,⟨(R u18 Z1089 18),(R Z2642 u113 113),Z3829,(R u18 Z1089 18)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2884,(R u97 Z4037 97),(R (R Z1367 u31 31) u59 59)⟩,⟨Z1542,(R Z3122 u128 128),Z1542,Z1542⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R (R Z2324 u101 101) u105 105),Z3591,(R u16 (R u15 Z778 15) 16)⟩,⟨(R (R u23 Z1153 23) u31 31),(R (R Z2697 u100 100) u114 114),Z3880,(R (R u23 Z1153 23) u31 31)⟩,⟨Z1421,(R (R Z2938 u59 59) u61 61),Z4075,Z1421⟩,⟨(R u34 Z1801 34),(R Z3200 u61 61),(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u103 Z2047 103),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R u1 Z207 1)⟩,⟨(R u23 Z922 23),(R u63 (R u15 Z2398 15) 63),Z3718,(R u23 Z922 23)⟩,⟨Z1245,(R Z2779 u50 50),Z3917,Z1245⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z3017 u106 106) u114 114),Z4128,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z519 15),Z2203,Z3327,(R u15 Z519 15)⟩,⟨(R u82 Z1011 82),(R (R Z2484 u80 80) u128 128),Z3787,(R u82 Z1011 82)⟩,⟨(R u82 Z1316 82),(R u127 (R u103 Z2840 103) 127),Z3946,(R u82 Z1316 82)⟩,⟨Z1526,(R Z3093 u59 59),Z4159,Z1526⟩⟩,⟨⟨Z654,Z2255,Z3538,Z654⟩,⟨(R u82 Z1108 82),Z2647,Z3848,(R u82 Z1108 82)⟩,⟨(R Z1390 u95 95),Z2904,Z4050,(R Z1390 u95 95)⟩,⟨(R Z1628 u31 31),(R u127 Z3153 127),(R Z1628 u31 31),(R Z1628 u31 31)⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z2329,Z3613,(R u16 (R u15 Z782 15) 16)⟩,⟨(R u23 Z1189 23),(R Z2724 u61 61),Z3884,(R u23 Z1189 23)⟩,⟨Z1426,(R Z2961 u105 105),(R u97 Z4092 97),Z1426⟩,⟨(R (R Z1875 u33 33) u39 39),Z3223,(R (R Z1875 u33 33) u39 39),(R (R Z1875 u33 33) u39 39)⟩⟩⟩,⟨⟨⟨Z300,Z2074,(R u63 Z3268 63),Z300⟩,⟨Z952,(R u127 (R u103 Z2416 103) 127),Z3724,Z952⟩,⟨Z1262,(R (R Z2802 u102 102) u114 114),(R u97 Z3927 97),Z1262⟩,⟨Z1481,(R u127 Z3051 127),Z4135,Z1481⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z2222 u99 99) u105 105),Z3337,(R u15 Z531 15)⟩,⟨(R u23 Z1038 23),Z2499,Z3806,(R u23 Z1038 23)⟩,⟨(R u82 Z1329 82),Z2859,Z3952,(R u82 Z1329 82)⟩,⟨Z1530,Z3105,Z4163,Z1530⟩⟩,⟨⟨Z704,(R (R Z2271 u100 100) u106 106),Z3553,Z704⟩,⟨(R u82 Z1119 82),Z2664,Z3860,(R u82 Z1119 82)⟩,⟨Z1395,(R Z2910 u128 128),Z4056,Z1395⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),(R u127 Z3163 127),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z2337,Z3632,(R u16 (R u15 Z786 15) 16)⟩,⟨Z1197,(R (R Z2747 u101 101) u113 113),Z3896,Z1197⟩,⟨Z1432,Z2965,(R u97 Z4100 97),Z1432⟩,⟨(R u34 Z1916 34),(R Z3227 u128 128),(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z347 u67 67) u69 69) u79 79) u87 87),(R u34 Z2119 34),(R u63 Z3273 63),(R (R (R (R Z347 u67 67) u69 69) u79 79) u87 87)⟩,⟨(R u18 Z972 18),Z2435,Z3741,(R u18 Z972 18)⟩,⟨(R (R Z1282 u73 73) u81 81),(R u63 Z2808 63),Z3934,(R (R Z1282 u73 73) u81 81)⟩,⟨(R Z1497 u95 95),(R u127 Z3061 127),Z4139,(R Z1497 u95 95)⟩⟩,⟨⟨(R Z617 u80 80),Z2228,Z3463,(R Z617 u80 80)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2598,Z3823,(R (R Z1074 u69 69) u81 81)⟩,⟨Z1341,Z2877,Z3958,Z1341⟩,⟨Z1538,Z3117,Z4167,Z1538⟩⟩,⟨⟨(R u16 (R u15 Z726 15) 16),(R Z2299 u61 61),Z3577,(R u16 (R u15 Z726 15) 16)⟩,⟨(R u23 Z1142 23),Z2680,Z3873,(R u23 Z1142 23)⟩,⟨Z1404,Z2922,Z4063,Z1404⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3177,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u16 Z796 16),Z2359,Z3641,(R u16 Z796 16)⟩,⟨Z1225,(R (R Z2752 u101 101) u113 113),Z3907,Z1225⟩,⟨Z1439,(R Z2989 u50 50),Z4118,Z1439⟩,⟨(R u103 (R (R Z2010 u99 99) u101 101) 103),(R u63 Z3244 63),(R u103 (R (R Z2010 u99 99) u101 101) 103),(R u103 (R (R Z2010 u99 99) u101 101) 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z2033 u39 39),(R u127 Z3257 127),(R u1 Z101 1)⟩,⟨(R u82 Z910 82),(R u63 Z2385 63),Z3691,(R u82 Z910 82)⟩,⟨Z1235,Z2762,Z3914,Z1235⟩,⟨Z1464,(R (R Z3012 u106 106) u114 114),Z4123,Z1464⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),(R Z2193 u59 59),Z3321,(R (R (R Z510 u66 66) u73 73) u106 106)⟩,⟨(R u82 Z1007 82),Z2466,Z3773,(R u82 Z1007 82)⟩,⟨(R u18 Z1297 18),(R u63 (R u23 Z2824 23) 63),Z3939,(R u18 Z1297 18)⟩,⟨Z1507,Z3086,Z4156,Z1507⟩⟩,⟨⟨(R u15 Z630 15),Z2239,Z3496,(R u15 Z630 15)⟩,⟨(R u18 Z1094 18),(R (R Z2643 u99 99) u113 113),Z3830,(R u18 Z1094 18)⟩,⟨Z1370,Z2889,Z4041,Z1370⟩,⟨Z1551,(R Z3123 u128 128),Z1551,Z1551⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),(R Z2325 u105 105),Z3595,(R u16 (R u15 Z779 15) 16)⟩,⟨(R (R u23 Z1155 23) u31 31),(R (R Z2699 u100 100) u114 114),Z3881,(R (R u23 Z1155 23) u31 31)⟩,⟨Z1423,Z2945,(R u97 Z4082 97),Z1423⟩,⟨(R u34 Z1802 34),(R Z3201 u61 61),(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z2057,(R u63 Z3265 63),(R u1 Z211 1)⟩,⟨(R u23 Z934 23),(R u63 (R u15 Z2401 15) 63),Z3719,(R u23 Z934 23)⟩,⟨Z1247,Z2781,Z3918,Z1247⟩,⟨(R (R Z1473 u31 31) u61 61),(R u127 Z3045 127),Z4129,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z522,(R (R Z2217 u99 99) u105 105),Z3328,Z522⟩,⟨Z1023,(R (R Z2485 u80 80) u128 128),Z3789,Z1023⟩,⟨(R u82 Z1319 82),(R u127 Z2843 127),(R u97 Z3948 97),(R u82 Z1319 82)⟩,⟨Z1527,(R Z3094 u59 59),Z4160,Z1527⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z2256,Z3539,(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨(R u82 Z1109 82),Z2652,Z3849,(R u82 Z1109 82)⟩,⟨(R Z1392 u95 95),(R Z2906 u128 128),(R u97 Z4052 97),(R Z1392 u95 95)⟩,⟨Z1643,(R u127 Z3154 127),Z1643,Z1643⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z2332,Z3614,(R u16 (R u15 Z783 15) 16)⟩,⟨(R u23 Z1190 23),(R Z2726 u61 61),Z3885,(R u23 Z1190 23)⟩,⟨Z1427,(R (R Z2962 u105 105) u113 113),(R u97 Z4094 97),Z1427⟩,⟨(R u34 Z1906 34),(R Z3224 u128 128),(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩⟩,⟨⟨⟨(R u23 (R u15 Z308 15) 23),Z2076,(R u63 Z3269 63),(R u23 (R u15 Z308 15) 23)⟩,⟨(R (R (R Z964 u67 67) u81 81) u87 87),(R u127 Z2420 127),Z3735,(R (R (R Z964 u67 67) u81 81) u87 87)⟩,⟨Z1265,(R (R Z2804 u102 102) u114 114),Z3929,Z1265⟩,⟨(R Z1494 u95 95),(R u127 Z3055 127),Z4136,(R Z1494 u95 95)⟩⟩,⟨⟨Z548,Z2223,Z3339,Z548⟩,⟨Z1058,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3810,Z1058⟩,⟨(R u82 Z1331 82),Z2870,Z3955,(R u82 Z1331 82)⟩,⟨Z1532,Z3106,Z4164,Z1532⟩⟩,⟨⟨Z716,(R (R Z2273 u100 100) u106 106),Z3572,Z716⟩,⟨(R u82 Z1120 82),Z2665,Z3861,(R u82 Z1120 82)⟩,⟨Z1399,(R Z2911 u128 128),Z4059,Z1399⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R u127 Z3164 127),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z2339,Z3633,(R u16 (R u15 Z787 15) 16)⟩,⟨Z1200,(R Z2748 u113 113),Z3901,Z1200⟩,⟨Z1433,Z2966,(R u97 Z4102 97),Z1433⟩,⟨(R u103 (R (R Z2005 u99 99) u101 101) 103),(R Z3229 u128 128),(R u103 (R (R Z2005 u99 99) u101 101) 103),(R u103 (R (R Z2005 u99 99) u101 101) 103)⟩⟩⟩,⟨⟨⟨Z398,(R u34 Z2125 34),(R u63 Z3274 63),Z398⟩,⟨(R u18 Z983 18),Z2446,Z3756,(R u18 Z983 18)⟩,⟨(R (R Z1285 u73 73) u81 81),(R u63 Z2811 63),Z3935,(R (R Z1285 u73 73) u81 81)⟩,⟨(R Z1499 u95 95),(R u127 Z3062 127),Z4140,(R Z1499 u95 95)⟩⟩,⟨⟨Z618,Z2229,Z3465,Z618⟩,⟨(R (R (R Z1075 u69 69) u81 81) u87 87),(R Z2616 u59 59),Z3826,(R (R (R Z1075 u69 69) u81 81) u87 87)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2880,Z3959,(R (R Z1363 u31 31) u59 59)⟩,⟨Z1539,(R Z3118 u128 128),Z1539,Z1539⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z2302 u61 61),Z3578,(R u16 (R u15 Z729 15) 16)⟩,⟨(R u23 Z1145 23),Z2682,Z3874,(R u23 Z1145 23)⟩,⟨Z1407,(R (R Z2933 u59 59) u61 61),Z4064,Z1407⟩,⟨Z1754,Z3194,Z1754,Z1754⟩⟩,⟨⟨(R u18 Z890 18),Z2365,Z3644,(R u18 Z890 18)⟩,⟨Z1226,Z2753,Z3908,Z1226⟩,⟨Z1441,(R Z2990 u50 50),Z4119,Z1441⟩,⟨Z2011,(R u63 (R (R (R Z3247 u31 31) u59 59) u61 61) 63),Z2011,Z2011⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R u103 Z2045 103),(R u127 Z3258 127),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u63 (R u15 Z2392 15) 63),Z3703,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1236,Z2767,Z3915,Z1236⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z3015 u106 106) u114 114),Z4124,(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z512,(R Z2195 u59 59),Z3323,Z512⟩,⟨(R u82 Z1008 82),Z2472,Z3774,(R u82 Z1008 82)⟩,⟨(R u18 Z1299 18),(R u127 Z2834 127),Z3944,(R u18 Z1299 18)⟩,⟨Z1509,Z3087,Z4157,Z1509⟩⟩,⟨⟨(R u15 Z632 15),Z2242,Z3506,(R u15 Z632 15)⟩,⟨(R u82 Z1103 82),(R (R Z2644 u99 99) u113 113),Z3835,(R u82 Z1103 82)⟩,⟨Z1381,Z2898,Z4046,Z1381⟩,⟨Z1606,(R u127 Z3151 127),Z1606,Z1606⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R Z2326 u101 101),Z3596,(R u16 (R u15 Z780 15) 16)⟩,⟨Z1182,Z2700,Z3882,Z1182⟩,⟨Z1424,(R (R Z2959 u105 105) u113 113),(R u97 Z4084 97),Z1424⟩,⟨(R u34 Z1811 34),Z3211,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z2065,(R u63 Z3266 63),(R u1 Z212 1)⟩,⟨(R u23 Z935 23),(R u127 Z2411 127),Z3721,(R u23 Z935 23)⟩,⟨Z1248,Z2788,Z3923,Z1248⟩,⟨Z1478,(R u127 Z3049 127),Z4131,Z1478⟩⟩,⟨⟨(R u15 Z525 15),(R Z2219 u105 105),Z3333,(R u15 Z525 15)⟩,⟨(R u23 Z1025 23),(R (R Z2486 u80 80) u128 128),Z3799,(R u23 Z1025 23)⟩,⟨(R u82 Z1323 82),(R u127 (R u103 Z2846 103) 127),Z3950,(R u82 Z1323 82)⟩,⟨Z1528,(R Z3096 u59 59),Z4161,Z1528⟩⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z2259,Z3540,(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨(R u82 Z1113 82),Z2655,Z3854,(R u82 Z1113 82)⟩,⟨(R Z1393 u95 95),(R Z2907 u128 128),Z4054,(R Z1393 u95 95)⟩,⟨(R (R Z1654 u95 95) u128 128),(R u127 Z3161 127),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z2333,Z3619,(R u16 (R u15 Z784 15) 16)⟩,⟨(R u23 Z1191 23),Z2730,Z3886,(R u23 Z1191 23)⟩,⟨Z1429,(R (R Z2963 u105 105) u113 113),(R u97 Z4096 97),Z1429⟩,⟨(R u34 Z1910 34),(R Z3225 u128 128),(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩⟩,⟨⟨⟨(R u23 (R u15 Z314 15) 23),Z2077,(R u63 Z3270 63),(R u23 (R u15 Z314 15) 23)⟩,⟨(R (R (R Z966 u67 67) u81 81) u87 87),(R u127 (R u103 Z2422 103) 127),Z3737,(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨Z1268,(R (R Z2805 u102 102) u114 114),Z3930,Z1268⟩,⟨(R Z1495 u95 95),(R u127 Z3056 127),Z4137,(R Z1495 u95 95)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z2224,Z3341,(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u87 87),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3813,(R (R (R Z1070 u69 69) u81 81) u87 87)⟩,⟨(R u82 Z1332 82),Z2871,Z3956,(R u82 Z1332 82)⟩,⟨Z1533,Z3111,Z4165,Z1533⟩⟩,⟨⟨(R Z721 u80 80),Z2276,Z3574,(R Z721 u80 80)⟩,⟨(R u23 Z1130 23),(R Z2673 u50 50),Z3866,(R u23 Z1130 23)⟩,⟨Z1400,Z2912,Z4060,Z1400⟩,⟨(R (R Z1658 u80 80) u128 128),(R u127 Z3165 127),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩⟩,⟨⟨(R u16 Z789 16),Z2345,Z3635,(R u16 Z789 16)⟩,⟨Z1222,(R Z2750 u101 101),Z3902,Z1222⟩,⟨Z1437,Z2977,Z4114,Z1437⟩,⟨(R u103 (R (R Z2006 u99 99) u101 101) 103),(R u63 Z3234 63),(R u103 (R (R Z2006 u99 99) u101 101) 103),(R u103 (R (R Z2006 u99 99) u101 101) 103)⟩⟩⟩,⟨⟨⟨(R Z405 u80 80),(R u34 Z2134 34),Z3317,(R Z405 u80 80)⟩,⟨(R u82 Z997 82),(R u16 Z2448 16),Z3762,(R u82 Z997 82)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u63 (R u23 Z2815 23) 63),Z3936,(R (R Z1286 u73 73) u81 81)⟩,⟨Z1500,(R u127 Z3063 127),Z4153,Z1500⟩⟩,⟨⟨(R u15 Z621 15),Z2230,Z3467,(R u15 Z621 15)⟩,⟨Z1076,(R Z2620 u59 59),Z3827,Z1076⟩,⟨(R (R Z1364 u31 31) u59 59),Z2881,Z3960,(R (R Z1364 u31 31) u59 59)⟩,⟨Z1540,(R Z3119 u128 128),Z1540,Z1540⟩⟩,⟨⟨(R u15 Z735 15),Z2306,Z3579,(R u15 Z735 15)⟩,⟨(R u23 Z1148 23),Z2691,Z3875,(R u23 Z1148 23)⟩,⟨Z1412,(R (R Z2934 u59 59) u61 61),(R u97 Z4066 97),Z1412⟩,⟨(R (R Z1769 u33 33) u39 39),(R Z3198 u61 61),(R (R Z1769 u33 33) u39 39),(R (R Z1769 u33 33) u39 39)⟩⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2371,Z3661,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1227,Z2755,Z3909,Z1227⟩,⟨Z1444,Z2992,Z4120,Z1444⟩,⟨Z2027,(R u127 Z3253 127),Z2027,Z2027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
