import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2334977 : Store4 := (node (node (node (node (node (lf 155655) (lf 499757) (lf 1892455) (lf 83572547584016)) (node (lf 10403094675) (lf 6241787981) (lf 64329148424243) (lf 138555109113976)) (node (lf 1318945) (lf 8855446076609772716176) (lf 8658067577) (lf 1318945)) (node (lf 1368207) (lf 121510733439179) (lf 3342661) (lf 1368207))) (node (node (lf 11208417415) (lf 1441222253261226016) (lf 66528037642281) (lf 1245208)) (node (lf 188423) (lf 44535523106831) (lf 68727597867061) (lf 188423)) (node (lf 123705863938193) (lf 1089988771796639890) (lf 3326211) (lf 123705863938193)) (node (lf 7717953587) (lf 53332555702301) (lf 3440987) (lf 7717953587))) (node (node (lf 10403045515) (lf 127008023060679) (lf 1639371844329504812) (lf 1687630)) (node (lf 828750302635262088) (lf 113813011087502) (lf 1135043461982617780) (lf 828750302635262088)) (node (lf 3825541159) (lf 16443416725) (lf 3195173) (lf 3825541159)) (node (lf 16443187381) (lf 123709890863261) (lf 3424615) (lf 16443187381))) (node (node (lf 5301723143) (lf 1044949476249747592) (lf 62129722695729) (lf 126458870415456)) (node (lf 1286173) (lf 132505178595533) (lf 68727329366109) (lf 1286173)) (node (lf 4094009387) (lf 53332287348809) (lf 3522871) (lf 4094009387)) (node (lf 3825639449) (lf 778319) (lf 3375481) (lf 3825639449)))) (node (node (node (lf 1204363) (lf 8389107765) (lf 13208364209916567371846) (lf 123154966773776)) (node (lf 14161240211) (lf 14832738507) (lf 1666395090623021106) (lf 14161240211)) (node (lf 6509830173) (lf 50033618214931) (lf 8658034801) (lf 6509830173)) (node (lf 7583703085) (lf 990912328639266970) (lf 3490127) (lf 7583703085))) (node (node (lf 756688309946753158) (lf 1745101) (lf 132506789404841) (lf 113260167282716)) (node (lf 118207768879239) (lf 61028197556239) (lf 139104933028083) (lf 118207768879239)) (node (lf 160532187676712) (lf 6241820755) (lf 3514795) (lf 160532187676712)) (node (lf 12081062034) (lf 123709890978005) (lf 3342685) (lf 12081062034))) (node (node (lf 13624369291) (lf 127008023044231) (lf 132507057627309) (lf 138552290541646)) (node (lf 6107144219) (lf 53331750412361) (lf 66528305946681) (lf 6107144219)) (node (lf 11879653543) (lf 48934106587159) (lf 3162407) (lf 11879653543)) (node (lf 3422871575) (lf 9298167940976811344076) (lf 3342701) (lf 3422871575))) (node (node (lf 13892706443) (lf 1486230763086635018) (lf 111225898279995991999184944) (lf 138553498501216)) (node (lf 8117288054694580748428) (lf 114912858284177) (lf 14020102025498824769596) (lf 8117288054694580748428)) (node (lf 3288702989) (lf 48934106505241) (lf 3506491) (lf 3288702989)) (node (lf 136901614280857) (lf 106390194929471083827036192) (lf 3187075) (lf 136901614280857)))) (node (node (node (lf 4764852231) (lf 138551150149804) (lf 128108608413863) (lf 136349106503696)) (node (lf 117108525703317) (lf 15906513101) (lf 134156727763122) (lf 117108525703317)) (node (lf 270353) (lf 133605092925651) (lf 1056881) (lf 270353)) (node (lf 11216124826914660876304) (lf 53332555817037) (lf 3293523) (lf 11216124826914660876304))) (node (node (lf 1812062219) (lf 56630687899719) (lf 136905372803241) (lf 1277980)) (node (lf 117657878806662) (lf 100949364644900102929432590) (lf 139104664576181) (lf 117657878806662)) (node (lf 1368103) (lf 5973385237) (lf 3391773) (lf 1368103)) (node (lf 4094107701) (lf 139103053766869) (lf 3440993) (lf 4094107701))) (node (node (lf 95118293082253) (lf 1646665) (lf 7584211047) (lf 131955757547606)) (node (lf 6107127819) (lf 62128917192781) (lf 13872528070710125068344) (lf 6107127819)) (node (lf 15637815465) (lf 12617996332616565440534) (lf 3244331) (lf 15637815465)) (node (lf 170427658059798) (lf 6510338135) (lf 3359091) (lf 170427658059798))) (node (node (lf 114909770817677) (lf 120410416439435) (lf 132507057856689) (lf 136354877866086)) (node (lf 8117414157133615890572) (lf 132506252353741) (lf 139104127525053) (lf 8117414157133615890572)) (node (lf 12685025453) (lf 66526963769369) (lf 3408193) (lf 12685025453)) (node (lf 4094058523) (lf 15101296800) (lf 3416479) (lf 4094058523)))) (node (node (node (lf 9597689991) (lf 3825606689) (lf 127008761233574) (lf 117657945423896)) (node (lf 204823) (lf 1695823) (lf 68727597867123) (lf 204823)) (node (lf 6509830173) (lf 120410953375891) (lf 3195139) (lf 6509830173)) (node (lf 132503030833297) (lf 68725718605901) (lf 3490135) (lf 132503030833297))) (node (node (lf 5033517067) (lf 12027736546106405347334) (lf 1117024664621220008) (lf 117661569302606)) (node (lf 101715631349897) (lf 113813078204559) (lf 139104664330421) (lf 101715631349897)) (node (lf 15503532199) (lf 16443416787) (lf 3440927) (lf 15503532199)) (node (lf 12416622771) (lf 139103053766813) (lf 3162467) (lf 12416622771))) (node (node (lf 1140973579) (lf 7047094345) (lf 62129856946225) (lf 1785946)) (node (lf 85772310036618) (lf 62128917192721) (lf 136905574121656) (lf 85772310036618)) (node (lf 163830185680906) (lf 14430027926) (lf 3359031) (lf 163830185680906)) (node (lf 466969) (lf 6376087631) (lf 3277173) (lf 466969))) (node (node (lf 1543675923) (lf 1679437) (lf 132506990543024) (lf 2031736)) (node (lf 1288081172622163990) (lf 123709085524113) (lf 139104060407996) (lf 1288081172622163990)) (node (lf 15906218125) (lf 12765570287955625001034) (lf 3547567) (lf 15906218125)) (node (lf 172627352436762) (lf 23757373539) (lf 3441023) (lf 172627352436762))))) (node (node (node (node (lf 141838208024582) (lf 499741) (lf 57731273482279) (lf 85771570872336)) (node (lf 10403111059) (lf 5436448781) (lf 1666395641519816786) (lf 10403111059)) (node (lf 2214830105) (lf 1728595) (lf 8658067569) (lf 2214830105)) (node (lf 96768433111182) (lf 120960977617098) (lf 3342663) (lf 96768433111182))) (node (node (lf 13355901063) (lf 178126521466952) (lf 13282160193960348811304) (lf 131951596797976)) (node (lf 5838659591) (lf 61028331806735) (lf 13724918087124272185396) (lf 5838659591)) (node (lf 123705863905425) (lf 1089990970819895442) (lf 3350935) (lf 123705863905425)) (node (lf 417811) (lf 68725987057693) (lf 3490139) (lf 417811))) (node (node (lf 11476787339) (lf 127008023109831) (lf 1639378441399271468) (lf 131955220676686)) (node (lf 1269787) (lf 1712209) (lf 2039929) (lf 1269787)) (node (lf 7046766631) (lf 1098999269653364884) (lf 3227941) (lf 7046766631)) (node (lf 16443220149) (lf 139103322218653) (lf 3309929) (lf 16443220149))) (node (node (lf 9961593089371192508422) (lf 1663051) (lf 62129722499121) (lf 1835104)) (node (lf 85837127663781805736280084) (lf 114912858316945) (lf 68727329235005) (lf 85837127663781805736280084)) (node (lf 3020251149) (lf 66526963769431) (lf 3359035) (lf 3020251149)) (node (lf 8120639541) (lf 1843297) (lf 3424633) (lf 8120639541)))) (node (node (node (lf 9799024774) (lf 139100905971869) (lf 13208364209916567371814) (lf 126453501706256)) (node (lf 14161436819) (lf 15906480331) (lf 134706483716307) (lf 14161436819)) (node (lf 2214797329) (lf 12470404365078758055954) (lf 8658034785) (lf 2214797329)) (node (lf 3288670225) (lf 120410617757850) (lf 3539279) (lf 3288670225))) (node (node (lf 900812294115631238) (lf 14228750536) (lf 136904835915977) (lf 119857237147676)) (node (lf 83573018345606) (lf 61028197523471) (lf 136905641320661) (lf 83573018345606)) (node (lf 1417385) (lf 7852433491) (lf 3547567) (lf 1417385)) (node (lf 1482805) (lf 123709890977997) (lf 3318163) (lf 1482805))) (node (node (lf 13624500363) (lf 963883583378350214) (lf 139104127393965) (lf 119861129461846)) (node (lf 221203) (lf 62128917192783) (lf 66527500640313) (lf 221203)) (node (lf 12416524455) (lf 12617996333166656897094) (lf 3211559) (lf 12416524455)) (node (lf 170428060811302) (lf 8265136760400524181660) (lf 3285391) (lf 170428060811302))) (node (node (lf 13892706439) (lf 1486237360156401674) (lf 111225898279995991998988336) (lf 1884262)) (node (lf 8117414157133615939732) (lf 132506252353743) (lf 14020102025498287898684) (lf 8117414157133615939732)) (node (lf 7315267629) (lf 66526426882073) (lf 3522875) (lf 7315267629)) (node (lf 136901614182553) (lf 123709890896033) (lf 3219847) (lf 136901614182553)))) (node (node (node (lf 2617434119) (lf 4094107697) (lf 127558852821190) (lf 138548129792016)) (node (lf 1237015) (lf 15906611405) (lf 1099011914909499570) (lf 1237015)) (node (lf 6509830161) (lf 118211795902611) (lf 1056865) (lf 6509830161)) (node (lf 16174686381) (lf 68725987057755) (lf 3342675) (lf 16174686381))) (node (node (lf 2885804043) (lf 56629748359175) (lf 132506789159081) (lf 131951865233436)) (node (lf 84122774184073) (lf 100949364644899552838074382) (lf 139104933028053) (lf 84122774184073)) (node (lf 6912548903) (lf 7852499029) (lf 3490077) (lf 6912548903)) (node (lf 3825639445) (lf 121510733455517) (lf 3490145) (lf 3825639445))) (node (node (lf 112710479126669) (lf 5436416071) (lf 7584211023) (lf 138552827412566)) (node (lf 745499) (lf 53331750395921) (lf 13872528070709319761976) (lf 745499)) (node (lf 15637881001) (lf 118211661586583) (lf 3309867) (lf 15637881001)) (node (lf 1515577) (lf 6510338127) (lf 3391859) (lf 1515577))) (node (node (lf 97317584773257) (lf 119860593524939) (lf 132507057660081) (lf 138553901154406)) (node (lf 2214813719) (lf 123709085556881) (lf 139104597410012) (lf 2214813719)) (node (lf 15906250925) (lf 1794139) (lf 3440961) (lf 15906250925)) (node (lf 1414163271698956314) (lf 123709823778976) (lf 3359103) (lf 1414163271698956314)))) (node (node (node (lf 10134560903) (lf 1441222253529727024) (lf 1908841) (lf 119856968712216)) (node (lf 5838675991) (lf 61028331806795) (lf 66528306159701) (lf 5838675991)) (node (lf 6509830161) (lf 133605092909203) (lf 3219847) (lf 6509830161)) (node (lf 1466419) (lf 68725718605853) (lf 3539287) (lf 1466419))) (node (node (lf 9597722763) (lf 118211393167559) (lf 1941613) (lf 119860592590926)) (node (lf 828750302635278484) (lf 114363102478534) (lf 1135043461982863540) (lf 828750302635278484)) (node (lf 15503515783) (lf 14295916693) (lf 3490079) (lf 15503515783)) (node (lf 12685058227) (lf 139103322218709) (lf 3260771) (lf 12685058227))) (node (node (lf 1140973575) (lf 14027399367) (lf 62129856913489) (lf 131956025983066)) (node (lf 119857237680274) (lf 101553310987325458780586000) (lf 16712106168) (lf 119857237680274)) (node (lf 11544125578) (lf 118211594469526) (lf 3408183) (lf 11544125578)) (node (lf 991289) (lf 778331) (lf 3309941) (lf 991289))) (node (node (lf 5570224147) (lf 5436448843) (lf 132506722107568) (lf 2064508)) (node (lf 1288081172622163982) (lf 132505178546321) (lf 1139544861982818492) (lf 1288081172622163982)) (node (lf 1450151) (lf 12765570287955625000986) (lf 3178821) (lf 1450151)) (node (lf 172626681348122) (lf 23757471843) (lf 3473791) (lf 172626681348122))))) (node (node (node (node (lf 1138823) (lf 1024061) (lf 61029942616103) (lf 113259361976336)) (node (lf 12013723795) (lf 7315628109) (lf 1666395641519816754) (lf 12013723795)) (node (lf 2214830097) (lf 50033618231379) (lf 8658067553) (lf 2214830097)) (node (lf 1450033) (lf 120960977617050) (lf 3342667) (lf 1450033))) (node (node (lf 13356032135) (lf 1679561) (lf 136905372803303) (lf 136349643374616)) (node (lf 712727) (lf 61028197556295) (lf 13724936101522781667380) (lf 712727)) (node (lf 88521156264080) (lf 1744981) (lf 3449251) (lf 88521156264080)) (node (lf 942131) (lf 105180088500219139439820828) (lf 3539291) (lf 942131))) (node (node (lf 13624270987) (lf 118211393151111) (lf 139104396091597) (lf 133054732320846)) (node (lf 237595) (lf 53331750412365) (lf 66528306077785) (lf 237595)) (node (lf 3825606697) (lf 1761367) (lf 3309861) (lf 3825606697)) (node (lf 3825623079) (lf 139103053717661) (lf 3178861) (lf 3825623079))) (node (node (lf 113809185431691) (lf 50033081294923) (lf 62129454063665) (lf 131956428636256)) (node (lf 85837127663781805736280076) (lf 123709085573321) (lf 14020102025498824900700) (lf 85837127663781805736280076)) (node (lf 7315234859) (lf 53332287348761) (lf 3391803) (lf 7315234859)) (node (lf 8120639529) (lf 106390194929471084095537184) (lf 3449251) (lf 8120639529)))) (node (node (node (lf 1543626759) (lf 139100905906333) (lf 13208364209916567142438) (lf 1179664)) (node (lf 86321931657363) (lf 13758980237) (lf 134156727894226) (lf 86321931657363)) (node (lf 270361) (lf 12470512453668838203410) (lf 1056889) (lf 270361)) (node (lf 7583703081) (lf 1810525) (lf 3178833) (lf 7583703081))) (node (node (lf 1006739467) (lf 1630279) (lf 136904835915945) (lf 123155772080156)) (node (lf 117657945956498) (lf 100949364644900102929465414) (lf 136905641320629) (lf 117657945956498)) (node (lf 1482925) (lf 6241853525) (lf 3383707) (lf 1482925)) (node (lf 3825639475) (lf 139103322218715) (lf 3375457) (lf 3825639475))) (node (node (lf 7453250302387237781643) (lf 1035941177416278150) (lf 131957301805228) (lf 126458199326806)) (node (lf 6107127827) (lf 53331750412305) (lf 13872528070710125199448) (lf 6107127827)) (node (lf 15637749927) (lf 12617996333166656897046) (lf 3309863) (lf 15637749927)) (node (lf 170428060811286) (lf 9298154428528259072156) (lf 3375473) (lf 170428060811286))) (node (node (lf 44533509398543) (lf 120410416455883) (lf 111225898279995991730552880) (lf 131956831289446)) (node (lf 8117414157133615939724) (lf 123709085573265) (lf 139104664527069) (lf 8117414157133615939724)) (node (lf 7315234829) (lf 66526963769429) (lf 3350935) (lf 7315234829)) (node (lf 101716906541208) (lf 15101296848) (lf 3375485) (lf 101716906541208)))) (node (node (node (lf 4764917767) (lf 4094107681) (lf 127558852821158) (lf 85772107743256)) (node (lf 1677910035) (lf 14832738445) (lf 133605831098546) (lf 1677910035)) (node (lf 794657) (lf 133605361361107) (lf 3162371) (lf 794657)) (node (lf 16174686377) (lf 53332555816989) (lf 3359063) (lf 16174686377))) (node (node (lf 5033287691) (lf 56630687948871) (lf 1080992019110232232) (lf 136349911810076)) (node (lf 101715631349911) (lf 114912858300615) (lf 139104933028021) (lf 101715631349911)) (node (lf 6912532487) (lf 7852433429) (lf 3359007) (lf 6912532487)) (node (lf 7852204085) (lf 139103053766861) (lf 3514795) (lf 7852204085))) (node (node (lf 918828892453732493) (lf 5973286983) (lf 7449927759) (lf 123159932829786)) (node (lf 120407060603027) (lf 62128917192777) (lf 136905641238713) (lf 120407060603027)) (node (lf 15637749897) (lf 14430126278) (lf 3326251) (lf 15637749897)) (node (lf 466997) (lf 794719) (lf 3424627) (lf 466997))) (node (node (lf 7674638256168252833928) (lf 113263389532298) (lf 132506990739664) (lf 1966192)) (node (lf 2214780943) (lf 132505178579089) (lf 139104597409980) (lf 2214780943)) (node (lf 12684992653) (lf 51133398278219) (lf 3506497) (lf 12684992653)) (node (lf 172627352502314) (lf 15101198496) (lf 3383707) (lf 172627352502314)))) (node (node (node (lf 10134610055) (lf 1441222253529727008) (lf 66528037642343) (lf 123155503644696)) (node (lf 188435) (lf 44535523139599) (lf 66528306159669) (lf 188435)) (node (lf 88521223381137) (lf 133605361344659) (lf 3227907) (lf 88521223381137)) (node (lf 434227) (lf 68725987057749) (lf 3359067) (lf 434227))) (node (node (lf 10403029131) (lf 127007486189767) (lf 68727060930637) (lf 123159127523406)) (node (lf 828746454143238280) (lf 114363102478478) (lf 1117027414004367540) (lf 828746454143238280)) (node (lf 126455112851590) (lf 16443482325) (lf 3522847) (lf 126455112851590)) (node (lf 16443154611) (lf 123709890928797) (lf 3309923) (lf 16443154611))) (node (node (lf 5301739535) (lf 15638012103) (lf 62129856913457) (lf 136354072559706)) (node (lf 119857237680266) (lf 101553901283135817486237712) (lf 16712007864) (lf 119857237680266)) (node (lf 1417261) (lf 53332287348821) (lf 3424567) (lf 1417261)) (node (lf 8120639529) (lf 6376054863) (lf 3342709) (lf 8120639529))) (node (node (lf 5570256915) (lf 6241755211) (lf 1990771) (lf 136355548954736)) (node (lf 1288081172622131214) (lf 132506252353681) (lf 1056879) (lf 1288081172622131214)) (node (lf 1450127) (lf 12765570287955624935450) (lf 3227973) (lf 1450127)) (node (lf 1548349) (lf 1884387) (lf 3506559) (lf 1548349))))) (node (node (node (node (lf 1204359) (lf 8389107741) (lf 61029808365607) (lf 119856431841296)) (node (lf 14161207443) (lf 14027432139) (lf 1666395641519685682) (lf 14161207443)) (node (lf 270365) (lf 63228026216531) (lf 1056893) (lf 270365)) (node (lf 3288702993) (lf 120960977551514) (lf 3359055) (lf 3288702993))) (node (node (lf 84122371432583) (lf 1745097) (lf 132506789404873) (lf 138548666662936)) (node (lf 118207768879251) (lf 43435743043599) (lf 13724936103172250435636) (lf 118207768879251)) (node (lf 123156108116112) (lf 5973385299) (lf 3482023) (lf 123156108116112)) (node (lf 7717937171) (lf 105181121517887267174711324) (lf 3244381) (lf 7717937171))) (node (node (lf 11476885643) (lf 127007486173319) (lf 139104396091565) (lf 136353267253326)) (node (lf 6107144219) (lf 62127843434573) (lf 66528306077753) (lf 6107144219)) (node (lf 7046832169) (lf 48934106587207) (lf 3326245) (lf 7046832169)) (node (lf 3825623063) (lf 139103053652125) (lf 3244397) (lf 3825623063))) (node (node (lf 13892722831) (lf 50033081278475) (lf 111225898279995991999184976) (lf 136354475212896)) (node (lf 6936696433977169445004) (lf 132505178595529) (lf 14020102025498824900668) (lf 6936696433977169445004)) (node (lf 4094042157) (lf 66526426882121) (lf 3440955) (lf 4094042157)) (node (lf 8120639513) (lf 106390194929471084095471648) (lf 3539321) (lf 8120639513)))) (node (node (node (lf 2617368583) (lf 103915929829532) (lf 128108608643271) (lf 131951059927056)) (node (lf 99516339658901) (lf 14832771277) (lf 134156727894194) (lf 99516339658901)) (node (lf 6509830169) (lf 120410953392339) (lf 8657969249) (lf 6509830169)) (node (lf 7583703057) (lf 53332555817045) (lf 3244369) (lf 7583703057))) (node (node (lf 2885787659) (lf 47834058006599) (lf 136905372803273) (lf 126454307012636)) (node (lf 117657945956486) (lf 100949364644900102929465358) (lf 139104664576213) (lf 117657945956486)) (node (lf 12081004712) (lf 7852466261) (lf 3244303) (lf 12081004712)) (node (lf 7852171315) (lf 123709890977949) (lf 3408225) (lf 7852171315))) (node (node (lf 42333143965709) (lf 1035945575462789254) (lf 138554371571884) (lf 1753174)) (node (lf 221195) (lf 62127843434513) (lf 13872528070710125199416) (lf 221195)) (node (lf 12416589993) (lf 12617996333166656798742) (lf 3162411) (lf 12416589993)) (node (lf 170428060712982) (lf 6510338139) (lf 3457393) (lf 170428060712982))) (node (node (lf 88520417992841) (lf 120410282221707) (lf 132507057856721) (lf 133056342933606)) (node (lf 8117414155484147122316) (lf 132505178595473) (lf 139104664395965) (lf 8117414155484147122316)) (node (lf 15906218155) (lf 66526963769417) (lf 3375425) (lf 15906218155)) (node (lf 136351858458792) (lf 123709823778976) (lf 3391869) (lf 136351858458792)))) (node (node (node (lf 4765048839) (lf 4094042145) (lf 127558852591782) (lf 113259898847256)) (node (lf 1677910023) (lf 8707854109071898132620) (lf 2007157) (lf 1677910023)) (node (lf 2214830097) (lf 133605361377491) (lf 3187075) (lf 2214830097)) (node (lf 16174686353) (lf 68725718605909) (lf 3424599) (lf 16174686353))) (node (node (lf 2885902347) (lf 47834057990151) (lf 1117020816129196200) (lf 138548935098396)) (node (lf 101715094462601) (lf 114912858267791) (lf 136905641074869) (lf 101715094462601)) (node (lf 1324114368224616454) (lf 14832804051) (lf 3408159) (lf 1324114368224616454)) (node (lf 7852236853) (lf 121510733389981) (lf 3539297) (lf 7852236853))) (node (node (lf 1171471) (lf 5973352521) (lf 1974385) (lf 126458467762266)) (node (lf 120407060603019) (lf 53331750363153) (lf 16712106216) (lf 120407060603019)) (node (lf 1400875) (lf 14430126230) (lf 3211569) (lf 1400875)) (node (lf 466985) (lf 6376087639) (lf 3539315) (lf 466985))) (node (node (lf 1204243) (lf 119860459298954) (lf 132506990739632) (lf 1982578)) (node (lf 1812127759) (lf 132506252353737) (lf 139104597278908) (lf 1812127759)) (node (lf 15906349229) (lf 51133398212635) (lf 3522881) (lf 15906349229)) (node (lf 172627352502298) (lf 123709823778976) (lf 3408255) (lf 172627352502298)))) (node (node (node (lf 13355835527) (lf 1441222253529661472) (lf 66528037642313) (lf 126454038577176)) (node (lf 5838659603) (lf 61028331806791) (lf 68727597867093) (lf 5838659603)) (node (lf 123705863938201) (lf 981902380739747986) (lf 3293443) (lf 123705863938201)) (node (lf 7717953587) (lf 68725987057741) (lf 3391835) (lf 7717953587))) (node (node (lf 13624254603) (lf 113812943986823) (lf 68727060930605) (lf 126457662455886)) (node (lf 828750302635278472) (lf 114363102445710) (lf 1135041812513849524) (lf 828750302635278472)) (node (lf 3288670247) (lf 14832803989) (lf 3178789) (lf 3288670247)) (node (lf 12685090997) (lf 139103322218701) (lf 3342691) (lf 12685090997))) (node (node (lf 5301723147) (lf 15638077641) (lf 62129856716849) (lf 138553095848026)) (node (lf 119857170497674) (lf 123709085573325) (lf 2072701) (lf 119857170497674)) (node (lf 3288703019) (lf 66526426882133) (lf 3506487) (lf 3288703019)) (node (lf 8120639513) (lf 778327) (lf 3252619) (lf 8120639513))) (node (node (lf 5570453523) (lf 7315497035) (lf 64329148555315) (lf 138554572243056)) (node (lf 1288081172219478030) (lf 8265082710607389065360) (lf 210015311741022) (lf 1288081172219478030)) (node (lf 1400999) (lf 12765570287405265141786) (lf 3293509) (lf 1400999)) (node (lf 499765) (lf 1982691) (lf 3539327) (lf 499765))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb2c22983d30559 0x1144229863e8d07 0xb0412d82bc8d0b 0x14d62fa85348d0f) (w 0x1a2e07c86898ade 0x3e2346c5f50add 0xb8c15e468f81a6 0x14ac2bb469180ce)) (q (w 0x1a4e2f285e28aef 0x88426786958ae6 0x178c2f285b08d2f 0x1a6626883e90bc7) (w 0x45434dc3d507d1 0x1a7e20e84cc8d3b 0x16b2350c0d30cad 0x17cc27f46a38a6a))) (q (q (w 0x17d42f946a58a5a 0x1aa627f85ad0d4f 0x17d42b146ab87d2 0x1a9e35385e08ac7) (w 0x10e2356c25f0871 0x7415f46af829a 0xb8c174822a8d63 0xba6024800a85c7)) (q (w 0x171a359c52b0a79 0x88c221857d0bbe 0x1ad62fe84fe8887 0x14f427f852b0bfd) (w 0x454052868e8a7b 0x80c31943d187a2 0x874101862a8d6f 0x1aee06980fa8d73)))) (q (q (q (w 0x44430446bd822a 0x132c23646bf822a 0x173411083e90d83 0x72a361c56f0b5a) (w 0x81410d46c583b6 0x1b2612d83588d8f 0x15ba365c1b90351 0x177c2be46cd8ac6)) (q (w 0xe9411185a70d9f 0x145c2a78158874b 0x17bc2f885ae8a9f 0x1b4e17583f48da3) (w 0x15d436ac5b50b65 0x1b6617b83f48daf 0x15722c4c5b50b11 0x1a8c1f345258a4a))) (q (q (w 0x17bc2f885708abb 0x16762fa859c8db7 0x17c42b246dd8b5a 0x19a236fc5370acb) (w 0x144c32a46e18a0e 0x4a42a7853e8dc7 0x88c29185808a9f 0xb9411546e58a8e)) (q (w 0xfd41df83bb0dcf 0x90c15d46e987e2 0x1b9e1d586e68dd7 0x13fa376c3190015) (w 0xeec11545f98bf2 0x9b41c346ef877e 0xc5c1aa46f1876a 0x37400480da8de7))))) (q (q (q (q (w 0x37616f822a81b7 0x13422acc5f50ab1 0x15642b746f58d2a 0x1be60cd81f68def) (w 0x165a37dc5290abd 0x1bf629c85978bca 0x17d42ca46ff869e 0x1c0629285388b2b)) (q (w 0x16b2381c3b50455 0x17c42f747058b2a 0x14ee294853a8e0f 0xf9a384c1db0ccd) (w 0x88a294c5290b66 0x148c2a345b38af6 0x6cc2c085238252 0x12a426d41b38446))) (q (q (w 0x146c2a081288a8f 0x150636b821e8a37 0x161a385c4a9091d 0x167a2c3c5ad0bea) (w 0xbc41f6470d8be2 0x12cc21786ef0456 0x1c4625484d68e1f 0x199a389c44508f1)) (q (w 0x105a38ac5130a1a 0xe0a38bc1390852 0xc1c32b471984e2 0x80c31b466f8cde) (w 0x1a342f9471b840a 0x10322f9c4ff043e 0xf54331468d883a 0x18b406386548e3b)))) (q (q (q (w 0xc4e18983568e3f 0x11e423b825f086d 0x1c8e22886748e43 0x17f2392c0c50c5d) (w 0x14f407e45fd8b6a 0x149e29385ce8a7b 0x17522e7c247057d 0x1c9e2b385d58bca)) (q (w 0x1742394c28704ed 0xa4422745f58bea 0x11ea395c47b08ee 0x4b40f7472d886e) (w 0x1b6c10e41ef8256 0x1cc6187822a8e5f 0x1cce2e985f10ab5 0xafa39ac5e109a5))) (q (q (w 0x15bc10e47378586 0x1cee36681f68e73 0x145239ec14f025d 0xc29f873f8bd2) (w 0x126c26847418252 0x174e2f885d28e87 0x14b629685d10909 0xa2e8c1db0cf1)) (q (w 0x93a28ac5170a2a 0x8c15f451784b6 0x1d1e24c84868e8b 0x145e16085170579) (w 0x1d260ec81db0c49 0x15aa3a5c2e70455 0x10ec275452b8a56 0x1d360ed82208ad7)))))) (q (q (q (q (q (w 0x1d3e24b81fd09ed 0xe0c381c3b10e05 0x1d4e122800a8ea3 0x1d5627c81c309e5) (w 0x13e427981c30979 0x1d660d281f68eaf 0x11323adc3390641 0x109c23a447388e6)) (q (w 0x1d7e19e84f88ebb 0x1b9a3b0c4990c91 0xbac1f646e78752 0x1d9625984f68ec7) (w 0xe2a3b3c23d057d 0x17942e04769862e 0x179612182c08b83 0x8aa3b5c23b0455))) (q (q (w 0x8ec15d476d8756 0x11e40a884368edf 0xcdc115415188ea 0x13740e084be886f) (w 0xea43b6477189ae 0x13dc0bb844c8edb 0xd5a3bac4f30ee7 0xad41aa4777886e)) (q (w 0x1de60dc81ec856b 0x135c26d81530869 0x37617280dc886b 0x88c001873f0af5) (w 0x6740d187408e7f 0x13bc0e184c08347 0xbde17b822a8387 0x4a23a0c01d0015)))) (q (q (q (w 0x15041f246e58dca 0x1dee18b83568a83 0xe143bec33d0919 0xeb427b477f862a) (w 0x135c0a984da8f03 0x1e1635183e48f07 0x1e1e1ef809b01f1 0x13423c4c5f10a6d)) (q (w 0xf92353c4ff0d4e 0x1c342fb46a98d52 0x994133873e8f17 0x97c12d84168f1b) (w 0x1e460bb84f28f1f 0xe141c1804904e9 0x73438080fc8f27 0x143437a821c8f2b))) (q (q (w 0x1e5e149844e8deb 0x167a3ccc42508f5 0xdf4347859f8f12 0x1b3c2c7478981a6) (w 0x1cfa16dc2db0446 0x11ea2c7c309060a 0x134c367c1850836 0xbda3cdc1e70442)) (q (w 0x5cc3cb42f185e2 0xfa217bc47b08ea 0x31407c47978d46 0x180408286148f3b) (w 0xd6e121835a820b 0x161230ac39306f9 0xc13485210ada 0x1bee37d85988f3f))))) (q (q (q (q (w 0x3e23d0c7010399 0xb2c23347978f2e 0x1bfe37f80f88f47 0xb241f447a5814a) (w 0x13fc2fe85988f4f 0x13fa3d4c34f0bfb 0xe4c35447ab8bee 0x17bc2f885f68f5b)) (q (w 0x160411145ef89fe 0x17de36d84ea8b03 0x1ea22ccc5b50b31 0x14ac2ff46db814a) (w 0x1ebe27f81fb0f53 0x17fc2b0c5790ac1 0xd5a2bcc4ff039a 0xaea3d8c3550046))) (q (q (w 0xbac00fc2bd003e 0x1ec412683548f67 0xaec00f824e849b 0xf9c35180fa803f) (w 0x1b7636e83e68d47 0x15ea3dac0a501f1 0x15ee11185b90bd2 0x12942bf85ab0bb5)) (q (w 0x107420447b78446 0x10540a584dc8f73 0x15f411147bb885a 0x1054012824a8afb) (w 0x91c20c424b8826 0x104c3578418848f 0x1ef621284d68d5f 0x13a23dfc4a909e5)))) (q (q (q (w 0x34c1be47c1892e 0x88e2bf82228f87 0x123424a81bd0981 0x1f160b584428aff) (w 0x168a3e3c5e30999 0x1ea427f45a38b6a 0x1f2605281cc8f53 0x13ca1a1c0910685)) (q (w 0x1ea40fb47cb8762 0x1f361dd84f28f53 0x1e2c1bd47cf895e 0x1bbc279478b89fe) (w 0x1f4e12183548fa3 0x3ea3eac42508e9 0xcf40e147d780ba 0x1a7e284869e8387))) (q (q (w 0xc4a34ec5130d39 0xf6c3474313814e 0x18561e786148d1f 0x150235ec3d50d79) (w 0xf3c3d645418a26 0x1e5e1ea87968f5b 0xa361c50d0d85 0x1484001451f8a3e)) (q (w 0x146628c80028a43 0x4a2001c51d0005 0x150c094451d8a7e 0x4a62a281288a7f) (w 0x13fa2a1c5ff09fd 0x17c429844ff8bf6 0x14ce2da85328a63 0x15222a2c5e90b71))))))) (q (q (q (q (q (q (w 0x17ac28c45498bd2 0xe2ef80028a33 0x15f229fc5df0a7d 0x172c2dd457d8bbe) (w 0x16462d585908b6b 0x88a28fc5ab0a3d 0x15b42aa42238b56 0x14862b685208aab)) (q (w 0x1b1a239c29108e5 0xf7c3da456d8a0e 0x16e61ed87888b57 0x1b6a2ddc5050f59) (w 0xd7c11145cb87be 0x4ac39645df86ce 0x133a2f4c44f02e6 0x11a427385eb8426))) (q (q (w 0x1a9429387070bc2 0x8722f8c4ff0f56 0x17fe0f385fb8406 0x15ba363c2570dc9) (w 0x9b400f46db8d4a 0x1e2606385aa8e5b 0x1df23d6c44502a1 0x11413b477d866e)) (q (w 0x1f6615f82bb0f6b 0x11d423d8173089d 0x1dce3b987cc889f 0x1eaa3e6c4ab0f79) (w 0x17dc10f47db8e1a 0x1f7636d82208bef 0x1f7e110869509a5 0x12423f0c5210b25)))) (q (q (q (w 0x1f960cd87e38606 0x17da3f3c42505ed 0x11d423d843b030a 0x14ec07c47e9884a) (w 0x15dc10e47eb8d6a 0x1fbe2f684e88fdb 0xafa36dc6db0439 0x9dc0228005049e)) (q (w 0x1204274401f803e 0x1fce19c84f68fe3 0x1e323fac09306b1 0x1342117c237045e) (w 0x15dc2f0821d0e9e 0x1b923fbc59b0b2a 0x8e221fc43f087a 0x1dd23fcc5210b06))) (q (q (w 0x12cc27947fb8966 0x1ffe212824a8ffb 0x136a400c30306ad 0xe6c1bd4803892e) (w 0xf1c1154805818e 0x21c1914807878a 0x1102404c35906aa 0x109c20945c78b8e)) (q (w 0x904209480b8482 0x11e412f8476901b 0x134c0da84a4901f 0x12bc188848c894b) (w 0x129625284cc9023 0x204e140827d0559 0x20561128427089d 0xe9a40bc0870015))))) (q (q (q (q (w 0xc2a2bec57d0b4e 0x1fe242848300fe 0xac4156803504d5 0x11b414287c484d7) (w 0xd52185c41d08ce 0x153409b44838482 0x106412e84148b4f 0x206628f85a68f8b)) (q (w 0x88240dc55d01f1 0x224190481d8ade 0x7942b6481f870e 0x8142f9456d831a) (w 0x208e11a834a9043 0x10fc0f2818d0435 0x13ac27484a1093e 0xb1c21e8466893f))) (q (q (w 0x89c12d8808858f 0x89c1208808904b 0x20a60498800904f 0x240448275070d) (w 0x87213ac7930642 0x8aa3a7c6a70e9e 0x13621dbc3b70766 0x87427481d3092e)) (q (w 0x16dc2d785770e0e 0x16be3f482c307ce 0x16ba2a8c55102b1 0x69c24345af884a) (w 0x14a629486b48fd3 0x2032415c42f0455 0xcf43b8480d8856 0x20be21287bd105b)))) (q (q (q (w 0x20c6113842f0ee1 0x4ba40fc81f0705 0x81410e4833837e 0x35606a8384906b) (w 0x104a41bc205043d 0x12d409748398836 0xa1c14483ec9077 0x20fe106812e907b)) (q (w 0x11542fe83071045 0x1cbe39784e88bfb 0x16ba411c7030f7d 0xa2c1c145af840a) (w 0xa3c11548418526 0x15ee2bd83fa9087 0x104a422c44709e9 0x9b440f48478486))) (q (q (w 0x64428d8556903f 0x91435883588323 0x89c25984348a37 0x1ac619c822a8aaf) (w 0x8aa424c4b30455 0x8a440f47fb8ff6 0x1c0c3fe822a903f 0x212e1db83868ffb)) (q (w 0xd341a580150471 0x10e02182bc802b 0x1176269845d0441 0xf92426c49909d1) (w 0x89c1e545e38bc6 0x6240c68522909f 0x120624081cc90a3 0x128a429c0a501f9)))))) (q (q (q (q (q (w 0xdea42ac2230bb6 0xcbc42a48019002 0x2156255848c865f 0x113a3a5c2e10e95) (w 0x215e11582e7085e 0x11ea3b7c2e70edd 0x1ed415f414f829e 0x1a3a3dac2430dd6)) (q (w 0x8ec3ec4859814a 0x17a614585e890b7 0x54242ec1bb0351 0xa2421b45e98bd2) (w 0x15460018550886f 0x1cda2edc2230bb5 0xc7406a4737845a 0x224041835a81ab))) (q (q (w 0xd6e3e383e88107 0x1f1e11484450ead 0x137242fc447025d 0x10b621681eb83d6) (w 0x882430c2910455 0x15bc1f484d308ca 0x17e435286d50d26 0x8fc15f48638d6a)) (q (w 0x2196183834c847f 0xd5237ac4990de9 0x7e2433c3170476 0xeb43b148698a56) (w 0x21b6064837a90d7 0xd6240bc021102d 0xcc40d9486f848a 0x38c0a281690506)))) (q (q (q (w 0x108421f416981ca 0x33c29041b3883e 0x6d427443318196 0x8aa0dac209043a) (w 0x872104c3c1077a 0x1d920f0c1ff03c2 0xbd438943c1878a 0x108603482c0883f)) (q (w 0xe0a389c1bb09ed 0x1052438c3870112 0x176c25248738272 0x21d617683f28bb7) (w 0x206076808101e1 0x11e243bc14d0279 0xf6c07d487982e2 0x8f4115487b818e))) (q (q (w 0x21fe381838490fb 0x2a416c82d09ad 0x4f40c1488180d6 0x220e107812b02e2) (w 0x221609581930e41 0x210a443c28705fd 0x210e1c58387066e 0x125424681bd0351)) (q (w 0x1ca639482be9113 0x1252445c3170929 0x223618b848d037a 0xc5c44681a90929) (w 0x80c08b821e911b 0x22461218418911f 0xb0415e825b1085 0x224e120822a9087))))) (q (q (q (q (w 0x13dc27a82930795 0x225e0d28486912b 0x72a44cc5d3090d 0x90c1ac489b834a) (w 0x227e12e8358913b 0x216a378c6f10455 0xafa42dc2250d92 0x2286173844f04ba)) (q (w 0x89c1d887f310fd 0x228e21284148fe7 0xfc41fa83bd01b9 0x229e13b82c0914b) (w 0xffa454c23d0ddd 0x97412748ab88fa 0x22be2178474915b 0xd32458c2cf08d9))) (q (q (w 0x31431448b3814a 0x1e560528794916b 0x13423d1c50f0f45 0x1d7c25e45e38bc6) (w 0x22de22388848ebf 0x190a25dc75f0975 0x186a3afc2cd05b2 0x11ea45cc65d06e2)) (q (w 0x1d8432248bb85e2 0x22f625484f48c8b 0x163a2b5c7070ad5 0x113245fc26704ca) (w 0x113627b84f50526 0xf323f1c4970fc5 0x2aa1e6c225044e 0x8aa460c3570f62)))) (q (q (q (w 0xf2a179c2f305f2 0x201c14786ef0e06 0xa0436348c3867a 0x119c0b381450362) (w 0x140c23484e709ca 0x139611482fe8363 0x11a2363c2cb07cd 0xbc440a48c5883a)) (q (w 0x230c27c4815844e 0x109423b48c389ea 0x232602480d8918f 0x13ca465c2f107d9) (w 0xbec11548cd896a 0x234610584f6919f 0x37a469c42b0455 0x19c15e48d58092))) (q (q (w 0xa243ec48d785da 0x1b8628986e091b3 0x236e1b1836b0c39 0x236c31283650ccd) (w 0xd5412e824c91b7 0x198c1b2862091bb 0x89445043658c9e 0x89413b86869143)) (q (w 0x2386218872a91bf 0x1782471c5550b09 0x239634f84510d4a 0x302473c3af07e1) (w 0x12e411548e9811e 0x11ce0b984728973 0x20da3e5c4af0f95 0xf6c3e148378a0e)))))))) (q (q (q (q (q (q (q (w 0x1e8e22987a28f87 0x2132475c2e7115d 0xf7c459484d8a02 0xf5e1eb88649167) (w 0x1f5a402c3db1009 0x114c16347d787c2 0x1aee1ed86ba858f 0x1b1a429c3df10a5)) (q (w 0x114c45846c78a1e 0x17f61ec85fc90cb 0x2392458c12b11c1 0x89439648e18a12) (w 0x1cbe283872e8e5b 0xd6a0dac5070369 0x14042f8435b8a16 0x1fde28687f68be3))) (q (q (w 0xc2a3cdc50d0f35 0x1c057430b88a2 0x140c1634007815a 0x2be1e986c6815b) (w 0xc2a163c5071041 0x144c2d7430b8a12 0xc29780628a07 0x1b1e0cb88ba8b5f)) (q (w 0x21da410c38d0709 0x184a012c0250822 0x56a208c649059a 0x16fc1fd487782de) (w 0x192411a867291cb 0x10543e2843891db 0x1824167863c8873 0x23be19c83568f8b)))) (q (q (q (w 0x12ee22384bb1089 0x133a25fc339097d 0xc5c3d848f1883a 0x1f063e084da8f63) (w 0x1372479c8510b01 0xc0c41048f584be 0x14042f7884c9043 0xdec3f184e88bdf)) (q (w 0x1a942d185ed0fc7 0x1a943f748f78d6a 0x6cc1b384cc8fdf 0x7320d9c501087e) (w 0x162415944cd834a 0xe0415d45018d6a 0x1e4427b48f986aa 0x23ee21884dc8f23))) (q (q (w 0x23f622288c308f1 0x1aec47fc0c50c55 0x314318490181f6 0x23fe06988fe9207) (w 0x232a482c6ef07e1 0x241e26b84b309da 0x186605280990c31 0x14a2484c1c1025d)) (q (w 0xe54318490b8a16 0x243e28586aa921b 0x2446085810f0c11 0x1bca489c2ef08f5) (w 0x96c379491584ba 0x246605281ce922f 0x246e0ec810d0439 0x187a44bc307112d))))) (q (q (q (q (w 0x76c3ee491d821a 0x8d422a82b08fbb 0xe7c1ce8580923f 0x1e9e1b787a69243) (w 0x4ba123c13b048d 0x4c09b492382ba 0x11a426384e68027 0x110e142844288d3)) (q (w 0x205a263c5211241 0x9c415e492584e2 0x33c28a406580ca 0x136621284d8924f) (w 0x1caa29fc53f0b8d 0x11e20b7c8c702de 0x21a42a145c785fa 0xf5408a86da90d3))) (q (q (w 0x24a617683f48db7 0xfd41f883bd05e5 0x21960c788649257 0x1f8a496c7cd05e1) (w 0x14523f1c7070e1a 0x95c39f492f8142 0xb419a8079001a 0xf941f384e90506)) (q (w 0x39407180fb01f2 0x14cc29d86d50bda 0xe8c0fb85690ac6 0x14141ea8207018a) (w 0x34c1c9881a805b 0x201a141c50507aa 0xcd622384f9101e 0x1c0a299c2d111e5)))) (q (q (q (w 0x3741f64931901e 0x154e2a981589267 0x1472195c32b094d 0xbf41fb44a78a92) (w 0x24d621788ba87ef 0x13da49bc15f0a9d 0x158c3ac49398952 0x13b426b493b8ade)) (q (w 0x23c628488f0927b 0x1474493c0cb124d 0x24be04e892e927f 0x1d2a4a0c3fb0815) (w 0xcac24449438966 0x15142ee83f9090a 0x6a2195c51d0a46 0x12bc27b44898116))) (q (q (w 0x2516497851c8a8b 0x11ea4a3c3ad07e1 0xf0c1f8494985d6 0xe4c06987e29297) (w 0x253603083308fc7 0x1be606986f90fc5 0x11e423d84491055 0xbd617a88ce8893)) (q (w 0x6fc27a47e38892 0x203c461482b8382 0xbec23d48cf88f2 0x17ac46242fb884e) (w 0xfc22f5c50d083a 0x1c8c335494f8246 0x1a041c9865c92a3 0x87427184d092a7)))))) (q (q (q (q (q (w 0x62c11044e38bc2 0x2943d085aa92ab 0x13a61c984e88f43 0x22ca4abc1d50a39) (w 0x5c446349598b2a 0x6643f1495b82ee 0x1d7e3af860c8fc7 0x18ea4aec431025d)) (q (w 0xf941f48393059a 0x1fbe1c987ee92bf 0x19da4b0c1d90c41 0x7a426d49638952) (w 0xca42be4965896a 0x1e241ca878492cf 0x168c1a4837a8f13 0x25a635486b50fd6))) (q (q (w 0x181a4b5c1db0c21 0x196a4b6c6130726 0x17124b7c633018e 0x16ca2e2c4410a2a) (w 0x1acc43d497186da 0x25a6069896892e7 0x198a4bac0d30fd5 0x80c31849778a26)) (q (w 0x25ee0cd87a892f3 0x25f631d80c90c51 0x192a4bfc42509b9 0x7a4097464b814a) (w 0x1c3413d837c9303 0x9ee1c887ab0a52 0x136a029c05301d1 0x10bc26e49838966)))) (q (q (q (w 0x20446a49858456 0x10a423d4081852e 0x235604780ba852f 0xa5a19ac20d0669) (w 0x20407649878586 0x26260d287a88103 0x46608c811b0c05 0x262e0f484ad09b5)) (q (w 0x144c0ed836309a5 0x19041658674931b 0x26460ed8634931f 0x1caa4c9c1db0c8d) (w 0x19624cac47702ee 0x3a24cbc67b0726 0x1b2a4ccc21102ea 0x22e246848f0116))) (q (q (w 0x1e8a4cdc8870fa9 0xe2241cc22d1072 0x11143ea43898606 0x25ce4b985a4933b) (w 0x11e24cfc1090f39 0x4243c4456b8ad6 0x259e14089668f13 0x268630b83710c8d)) (q (w 0x18024d1c0d30cb9 0x2684166861106e2 0x1a024d2c3e507ce 0x10424d3c62706e2) (w 0x10461f483e50726 0x10444d28393134d 0x44c08786008823 0xe4c3c2868e821f))))) (q (q (q (q (w 0xccc2ed41138c76 0xf5c37e868e8bb7 0x26a616586aa8f0b 0x25b432f88b912bd) (w 0x44a208c9a50822 0x197a089c6491342 0xa3c1e4495f81a6 0x209c49286ea9343)) (q (w 0x211c35786ad0fa6 0x202221cc4390486 0x90e12187d30672 0x1074356c6a50e69) (w 0x12f647784bc8d5f 0x178416882d50bb5 0x1a9448786a911c2 0x1a3c31542d1883a))) (q (q (w 0xf7448f45db8f3a 0x1cd6288886487bb 0x1e9a404c3d5133d 0x142446243d387a6) (w 0x1dce1dd87728f4f 0x1e5225dc12d0975 0x89c49a479587be 0x231608e892a90cb)) (q (w 0x1e223d2c3df0f49 0x142c34c4789879e 0xf561ea881a8d33 0xb236dc5130db5) (w 0x11442f5402d8212 0x17ae28287ee8213 0x1be21ecc3d90a01 0x144424f4501879e)))) (q (q (q (w 0x1be622887b8893f 0x1e9a1e9c50b07a5 0x141427447a788a2 0x1dce257877289d3) (w 0x17aa3dcc50d0fb9 0x141428043cf879e 0x139611384e48a03 0x17ae31883950cb1)) (q (w 0x414081810b0c05 0x18bc06486568207 0x19b422a8642820b 0x1144357410b8d0a) (w 0x1a161b186628cdb 0x194e33483630ca5 0x21b2357c22d0fe9 0x158c2ce81f70fca))) (q (q (w 0x6c621f81b08fbb 0x224444e814d0871 0xc5c1c1414d908e 0x1f9606281f68873) (w 0x120c11547ef840e 0xeac40a822a8907 0xd8c33247f58752 0x193a328c67d0ca2)) (q (w 0xba41c1481b8d0a 0x8ec37842e9870a 0x211e4ba863a8de3 0x1172477c3110921) (w 0x16dc2d885770d26 0x117c22d87de88bb 0xfa6431845d07d2 0x200222dc3b90709))))))) (q (q (q (q (q (q (w 0x117604986b50b46 0x2552021c04b0085 0x1eb4115404b83ca 0x1f7e0ca812e8f5b) (w 0xaec112828b02a1 0xb843d641518fb2 0x15bc3a748018452 0x13c4498474f8d4a)) (q (w 0x6f60de871289e3 0x1c4e33584550c81 0x192425c26f1095 0x814280406585de) (w 0xf7c32748638aca 0x1e4410784f687bf 0x24961f6871c923f 0x18321f0c3e10c81))) (q (q (w 0x43430b49318222 0xf6e1ed8658926b 0xafa477c4af11dd 0x1bbc1f64045808a) (w 0x267e188835692ab 0xe0a15ac2b50705 0xeb43fa426f84de 0x9be13787929357)) (q (w 0x1f4a4d6c30f01b9 0x1c9c3ac49af8622 0x26c604c86208e4f 0x26b41f082b51249) (w 0xf7c1f0871d124a 0x1dcc06e42b587b6 0x5ec20b477385be 0x23e2492c42708f6)))) (q (q (q (w 0xea41f0822b0476 0xea638e82b50756 0xad41f086e70e39 0x1ed215ac3df0752) (w 0xf6a1d4c6eb0512 0x151c1e642b5856a 0xfb21d5c11f016a 0xc543c943db8eda)) (q (w 0x224c37943df8452 0x1e0c3bc848e87c3 0xc4412646eb89b6 0x7b426e471d8f9a) (w 0x1ef43dd8425096e 0xcdc19e8492896f 0x1de610483f08927 0xf7a3dac76d07e1))) (q (q (w 0x1cec10d48938eda 0xa24139473b8e36 0x23e6229867484e7 0x26ce08881070c05) (w 0x25d429e805d0c0d 0x211e15a8847056a 0xdee15a80d306f5 0x211a4dac68f0b3e)) (q (w 0x109c04985070e26 0x48417b8209113e 0x26d21f5c10107d6 0x197c1aa80930606) (w 0xfac104825d113e 0xbc41fa82f70202 0x199a1dec3bd071a 0x15d436a84110f72))))) (q (q (q (q (w 0x15c21f5c2b5106e 0xfac10e81850ad6 0xfae37082050e92 0x2372208c4e51341) (w 0x44c4da87e70606 0x44e15a863b071a 0x1acc30680d30fad 0xad433189a50b6e)) (q (w 0x244430e456b8cb2 0x45431e410f821e 0x268608a86629223 0x18aa4d2c11b0c19) (w 0x41c31849b7820e 0xad44bd88f69373 0x15bc24b87dc91ef 0x141c10388350e5e))) (q (q (w 0x19e408381db056a 0x23da4bdc0d30c62 0x1c7417887e70e26 0xf34102850712f6) (w 0x19ec32c80d3071a 0x246c04c868a879b 0xef41e6468b856a 0xb1e15a82c6877b)) (q (w 0xf3611282270791 0x222238ec4ad0f79 0xd541ab840f014e 0xc0c3ed837a92f7) (w 0x1f6e15a86e1071a 0xfac3ed897b0499 0x1afc20883cd071a 0x15dc41b43eb877a)))) (q (q (q (w 0xdec23c85a5030a 0xc0c149c3c90526 0x1f9c1fe824d0efa 0x1afc17b83cd07d6) (w 0xf261de8411071a 0x18ec30382cd0a51 0x1b841c683c90caa 0xf2615a83bd0d7e)) (q (w 0x24c331856b0225 0x1f9c1c6835712f6 0xa4a089c3bd0822 0xe340898303066e) (w 0x19641de841105ee 0x1afc37083c90e26 0x15c441a4113877a 0xe3406988f68527))) (q (q (w 0x19641de82050dc2 0x1f343f1872a8793 0x76c14943cd884a 0x2684331867910c6) (w 0x65c1e686590dc2 0xef408983c90e26 0xb342ae87d68227 0x74c3e04293856a)) (q (w 0x44e089867a877b 0x19021e4c20511ed 0x34c1e443cd91f2 0x141c089838d079a) (w 0xf262b285008227 0x103c24643eb8a6e 0x14061aa841189ae 0x44e33d81130cb1)))))) (q (q (q (q (q (w 0xad408a86dd0f85 0x18ec165865a8abb 0xad443686308ad7 0x1b7615a87ab0e1a) (w 0x196c303841d0e69 0x1b742e6865d0cae 0x181a370c2b50d4a 0x1b742bb862b111e)) (q (w 0x98239ac2b50a86 0xbec213824100e6 0x1df604985da80e7 0x1b1c3e0c2b5113e) (w 0x1b6408086b50a76 0x4940398713056a 0x2492039c6d905e2 0x117442341258482))) (q (q (w 0x117615a863b12fa 0x61424683030e69 0xe3423a88bb09da 0x14ec3e083c30776) (w 0x4941fe87130d6a 0x1b6408080730246 0xf0c37783bb05e2 0xd5a039c2b50226)) (q (w 0x14ec36e83030efa 0x18aa276c2b50d6a 0x13b432e861b0bfe 0xf3415a85430aee) (w 0x40c17c83f48bff 0x1f5a081c5ff0202 0x13b429d860711fe 0x117622e82b50d6a)))) (q (q (q (w 0x48e17c812307e9 0x13d217cc1110c09 0x13402a817902ea 0x205c0bf81810916) (w 0x96c12f878f0826 0xc0c17c86e10d92 0x4041fa825b06aa 0xf34081812308ba)) (q (w 0x9cc1c680db00e6 0x44c1e186ef077e 0x1562868678809b 0xad4352404d809a) (w 0x40e4d084ec80e7 0x1f720bac2030e71 0x107c2b783cb067a 0x18340ed8197043a))) (q (q (w 0x19e44d082030526 0x34c32086630c62 0x196415a8715071a 0x40a0bfc04d0226) (w 0x14a2081c715079a 0x18ec32a865b0596 0x5fc1e689a10206 0xad40268715071a)) (q (w 0x49609288068207 0xd5c44480850929 0xff41bd830302ff 0x198c29482c3024a) (w 0x1c541c687ab0e1a 0xad40898103009a 0x60402689a08303 0x24c36488068303))))) (q (q (q (q (w 0x1acc4d082b501f2 0x34c181837b0b4a 0x6043898483024a 0xf141e3804d071a) (w 0x49632c81130206 0xc0c24183fd02fd 0xf343d5870d06f6 0xf141e3838d056a)) (q (w 0x40c02687150226 0xb2c4854103824a 0x197432a865b022a 0x4941e681030c76) (w 0x13615a838d009a 0x213a081c19705f5 0x78c28e4125844a 0xfd41d586ea82ff))) (q (q (w 0x10ac12f889f07fa 0x60625484d70dde 0x1b8c149c8ff07a9 0x2d403a875f136a) (w 0x103c1ac8093016e 0x5c40f686cb0e16 0xa3c14a81bf041e 0xc6c19b83cb112a)) (q (w 0x1e0c21285010606 0x12a426b85470cc6 0x44c0268181071a 0x123c18d86ca80eb) (w 0x1d41fe824d016f 0x60409284a90a8e 0x6044d08113009a 0x237203ac113009a)))) (q (q (q (w 0x201c21583fd016e 0x12a426b854700ea 0x23a2026c113009a 0x7da03ac1a90d96) (w 0x3243ee40b781a6 0xad42f94113856a 0x6060838636824b 0x1062126c5070cf5)) (q (w 0x148209dc2490276 0x17c0308295813a 0xdee08a866685f7 0x191a1d5c2b50f15) (w 0xa6c35143c78c8a 0xf9a14dc2b50552 0x1acc2d680fb0546 0xa6c1be85a50b3a))) (q (q (w 0x4c40c1429b856a 0x3f40e7818500ae 0x15dc35985610442 0xad42f1440f856a) (w 0x3e615a80f888bb 0xd2a07ec2b501f9 0xad41f2434b856a 0x3ee15a80fa87cb)) (q (w 0xdf207fc2b501fd 0xad41bc437d856a 0xf9e15a83e686f3 0xd421a7c2b5069d) (w 0xad41a64351856a 0xdfe15a837e869b 0xaba241c2b50d85 0xad415842af856a))))))))) (q (q (q (q (q (q (q (q (w 0xab615a82ac8563 0x14f2159c2b50565 0xad43544495856a 0x140615a854089db) (w 0x15e229ec2b50f39 0xad43534541856a 0x178e15a85f08af3 0x17e22a1c2b50a85)) (q (w 0xad43d545f1856a 0x17e615a86b48be7 0x9aa27fc2b509fd 0xad43d7426b856a) (w 0x191615a87ea8bff 0x140a351c2b51025 0xad400a4503856a 0x1a9615a86aa802b))) (q (q (w 0x1a621adc2b506b5 0xad42944699856a 0x1a9e15a88e08a53 0x17ba354c2b51201) (w 0xad43d445ef856a 0x1ad615a87b88d57 0x242a361c2b5121d 0xad44b446c7856a)) (q (w 0x9ee15a827a8d93 0x2622365c2b510d1 0xad416846dd856a 0x19b615a866c85a3) (w 0x1ab22edc2b50bb5 0xad44d446ad856a 0xfa615a83e88dc3 0x25d2371c2b50dfd)))) (q (q (q (w 0xad43a746eb856a 0x1bfe2cc834e856b 0x1cf238ac71d025d 0x5cc26b84dd095a) (w 0x12b643288af085e 0x1bba37ec6fd06a1 0x12b61dd82f1095a 0x193238ec7950c71)) (q (w 0x24460464d8f2a 0xafc15e824f04ee 0x1cd602e80fc849f 0x12fa357c6af0561) (w 0x1ce63de897f0382 0x7b21ffc3ff0f75 0x1a2441a41ed8382 0x15bc41b473d8d76))) (q (q (w 0x136c21786b08e9f 0xe441f346b189ba 0x5e4077477d858a 0x1e2e06280fa82f3) (w 0xca6194807d0e7d 0x1ef23cac44710f1 0x161c1f3479d8966 0x1f540b987988b0f)) (q (w 0x1ea6359854282e7 0x17b424f47ab81fe 0x8142a180730aee 0x1c1c2f9449f8a0e) (w 0x1ca639482c08f5f 0x3fa3dcc3070755 0x3143d047c18dfa 0x6943d047d5834a))))) (q (q (q (q (w 0x1f7616182ac8fb7 0x225a288c5110ce9 0x167c1bf47278e4e 0x162c35980fa8b3f) (w 0x1f8e25984d68b17 0x53a3f3c8a90fb1 0x10bc00f414f8862 0x11e43cc847b088a)) (q (w 0x11c426a84f4803f 0x10bc49e44d5803e 0x1b7c2d547eb91d6 0x1fae3f587029027) (w 0xfc2179c2f307e5 0x7421f9c3c30242 0x1b644824847834a 0x10bc2378954909f))) (q (q (w 0x9342888977120e 0x1f8c178847490c7 0x934288897710c6 0x1c3c21787d08fc7) (w 0x14444bb88630fc6 0xaba02ac055049a 0x10bc23d424d8b16 0x111c10684f88a23)) (q (w 0x7ae21881ea8b17 0xffe218871107fd 0x11bc09784b509ad 0x34c2cf86ba88df) (w 0x1d2c0b9812e8e1f 0x1e741ff84b50c82 0x1cc40e47d18f7a 0x111c0a7883a8fc7)))) (q (q (q (w 0x53e23a84dd09ae 0x20760a7843110bd 0x11e40c9895d029d 0x5d4318481d903a) (w 0x93c02b80fd0a6a 0xd5c04980551372 0x1fac4038337003e 0x136c0df81d309ee)) (q (w 0x11141158471096a 0x53c40e8965085e 0x5d638184f6803f 0x135428d801f1055) (w 0x12d426d81bf02ea 0x7e0a7842f103a 0xd420a7c6df03f1 0x1f4400f424f860e))) (q (q (w 0x13c03c879e803f 0x38c3e1800d00b2 0x1c7c347887b01ca 0xf9c32a862d0c12) (w 0x14d42ce85310daa 0x8742b785710aea 0x1ff40fe86bf00aa 0xbac17082e70586)) (q (w 0x11ba03cc01f05de 0x20fc03c40e3888e 0x1d2a03cc01f01c6 0x7c03c81d31306) (w 0x1542fd862c80f3 0xb9c22388c281c7 0x201c3b2446f825e 0x11ba238c2e70e96)))))) (q (q (q (q (q (w 0x1e0a03cc01f00f2 0x7c03c874b0966 0x12d40df84da80f3 0xa4e161829288df) (w 0x135604983570c31 0x7a426a82930cc5 0x5d427b84db066e 0x12d43a5846f08e2)) (q (w 0x1afc173805500f2 0x1e600f82ef05d6 0xe34097844709e5 0x13dc26d81bf0f06) (w 0x7c03c838d1286 0x1e600288a6803f 0xf9a149c01f0c81 0x4343454337871a))) (q (q (w 0x92c12d841288df 0xdac04d834c8497 0x104e0c7846a8137 0x13fc3f185270d81) (w 0x9a4471815888d7 0x11c6086878684d3 0x18a226ac59906a1 0x22642f944ff820e)) (q (w 0x3fc15383508a37 0xbbc23c42a786fe 0x1a2e3f685428a4f 0xf92360c6d90ef1) (w 0x7b426e47658726 0x9b443e41ed89ae 0x135e17182bd057e 0x1bba3bcc2d907cd)))) (q (q (q (w 0x1132091c94f0246 0x422096c12d096a 0x22ea084c4970876 0x109e37783bb084e) (w 0x1a5a226c11f0d81 0x11e423a81850836 0x133426488968d2f 0x16942b080a51166)) (q (w 0xc1c2d085d50b2e 0x1b063d784ea8b43 0x160235cc0550d71 0x1e6a3c3c35d06c2) (w 0x17e23cdc56f0bc2 0x115411a86ff8dfe 0x1b8622986e08f3f 0x5fa360c2050d81))) (q (q (w 0x87c10e81870316 0xb4c16b85b282ff 0x196c4b7837c85af 0x14dc386838d075a) (w 0xe0c46483848f5f 0x6405c80288fa3 0x105c15f814b00de 0x8f41fa84dd04c2)) (q (w 0x41c2fd40198856 0x1be02a85f28053 0x18d205cc9b70d71 0x34c32d414b820e) (w 0x4ac223872084c3 0x17ce0d285fe882f 0x133235cc6df0fdd 0x20d237dc34f0df6))))) (q (q (q (q (w 0x2142390c4cd0dee 0x10c43b47eb83fe 0xc9c18640438306 0xd3a3f6c34f06a2) (w 0xccc25147ef8556 0x17b410286c109ce 0x94021433380e6 0x19c4898527057e)) (q (w 0x3ea021c2ef032e 0x7540eb8201127e 0x1f8c09286b30142 0x128e02a8543092a) (w 0x24bc0fb81ff0a39 0x249c4ab452781ee 0x149c3228541103b 0x1542a1852b0346))) (q (q (w 0x20ae02f80610a4f 0x884251820103ae 0x154039856f043e 0x20ee04c86ea8947) (w 0xd323b3c2e30ecd 0x17c42cb84ed1042 0x93e11a824e907f 0x19be3cf866f0699)) (q (w 0x1d7e3af87c50cc9 0x1b223d4c7a90d75 0x24b40b947c58726 0x218e090892890bf) (w 0x21a61608287057d 0x207a35cc6b90a79 0x1a4c4c6481f876a 0x89c259817490db)))) (q (q (q (w 0x12ce1b183e482eb 0x21de113830f10fd 0x1c0a218c43108f5 0xc0c4ac48798856) (w 0x1236254848c90fb 0x1f1a00cc2e50031 0x141c41a43b5876a 0x1de628787788f8f)) (q (w 0x1a323b2c5050ec9 0x1c64137468d88a2 0x12e286804a84df 0x11722aec5130ab9) (w 0x141c39e445d8a16 0x1c8628387208e33 0x13e239ec2270ecd 0x144c1f44767888a))) (q (q (w 0xa6e27e829a87d3 0xad2289c50d0d2d 0x15410f42b58a1a 0x3f429a856f0a1b) (w 0x1426284866c8d2f 0x1b82283c5070d81 0x1fdc1a6450f8a1e 0x11761b1845c8cdb)) (q (w 0x1b063b1877307d9 0xaf2370c1230c0d 0xd523b9c68710c2 0x98c3ee47f78916) (w 0x20d618387468fbb 0xa6a208c4ab0821 0x18c2430c65901a6 0x21844cb8395066a))))))) (q (q (q (q (q (q (w 0x19641e681931342 0xfac35e43958cc6 0x26430d43eb840a 0x36c01e80f08d7b) (w 0x2664075403d81be 0x37e069863a81b7 0x1872430c0d30cb1 0x19f2444c6551076)) (q (w 0x34c365488f83b6 0xbd412d82fe912b 0x225e23b847b088a 0x1efa44cc53b01f5) (w 0x21420bbc93902ee 0x76c3e347bf83aa 0x18ec41d8616914f 0x22be0c781249153))) (q (q (w 0x234205fc127017d 0xf407544b18962 0x3ae11a834a807b 0x18222fbc2050bed) (w 0x45e08c862d022e 0x14f208cc1950861 0xb244904431814a 0x24da460c3e50d36)) (q (w 0x230e0fb81f5006e 0x1dba0b4c25702d1 0x11611d874b008a 0x1d9e40387670455) (w 0x1ec61b187b10c9d 0x87a1d2c2850749 0xdf42d285770406 0x61432c8631018e)))) (q (q (q (w 0x404377825d1292 0xe344a882730dd2 0x98c27e83ad0786 0x1bbc11d864e84bb) (w 0x22b40be894884e7 0x1ecc13982bd068a 0x1c4c4a8825d05d6 0x31c4b9837c84bb)) (q (w 0x1f62063c6570c5e 0xeb41df871305d6 0x1ebc43d427384ba 0x31c22886330cb6) (w 0x98c1d683c3071a 0xb9415f80570576 0x9cc085825d0dde 0x31c08086e8818f))) (q (q (w 0x19e2063c2730216 0xeec469425d8e9a 0x22f433b4273877e 0xeee0ed8512868b) (w 0x1e0a27ec3c30c61 0x80c31445138952 0x1d3605286448b4b 0x181a1b5c36b0f35)) (q (w 0x8dc3f647838222 0x1e6e0838632846f 0x1a72167c2cf0825 0x14e42cb834f053e) (w 0xf9214fc5350b5a 0x87c10e83e702d2 0x14d4298856f0b5a 0x20c20b4c2030a6e))))) (q (q (q (q (w 0xa443cc421f88fa 0x144c4194413918e 0x1512289c9390a8e 0x22c26d4545878a) (w 0x1a761b186a48117 0x144a159c5890565 0x444307451382ee 0x44422686008f5f)) (q (w 0xb941f747b3821a 0x184441a86129063 0x43431248338c0e 0x1f1c344868e8c4b) (w 0x21ee090892a906b 0x26e245ec299003d 0x1d12464c101114a 0x1d2c0a84745803a))) (q (q (w 0x234646c82ba82a3 0x141a469c10107e9 0x141e163852908c6 0xf3a228c4510d15) (w 0xf3e34584ed0992 0x166c2ca857709c5 0x86c23084e68993 0x79426581b089c7)) (q (w 0x1b441f341b183c6 0x141422c845f09d6 0x21740e1849088b3 0x132e0c7860c8387) (w 0x8ac12d87f71015 0x1f343de8711089e 0x13212dc4250826 0x26bc3a543a98752)))) (q (q (q (w 0x21721d4c04d0752 0x12a4246848f0636 0x10441aa431b9272 0x1774199444f8456) (w 0x16c493433390a2 0x24fa247c0fd01f2 0x1b643da41e183c2 0xe342c382ae8953)) (q (w 0xe2e1c5838504c6 0x98c2d683370705 0x30c07d824d0a6a 0x7c40e6424d8716) (w 0x150c2b080990c8a 0x11042aa85c8866f 0x13c134415982b2 0x7e41be8163005e))) (q (q (w 0x14c42b2870d01ca 0x13e0b5853e805f 0x27e184809f054d 0x5ba0b1c38d0569) (w 0x6dc372416b884a 0x133c0b3825706da 0x17c4349821d0d5a 0x1a6a0b7c0730ade)) (q (w 0x165c2d6834f0e6e 0x1a6a0dbc5390a6a 0x140436a839d05ae 0x95e41b82050aea) (w 0x59401c827f02b1 0x15bc2ce85f706fa 0x25241254159906e 0x15020b2c4250f32)))))) (q (q (q (q (q (w 0x154322868b03e2 0x8464ad821084d3 0x124a022c2270089 0xeb41d442a787fa) (w 0xd5c04281a885af 0x232c4778311037a 0x9cc38842d785ae 0x245c3b642738a26)) (q (w 0x63c08882c68623 0x133c10c846c8717 0x8141de87c68883 0x124e19c8774877b) (w 0x1cd2188c3110099 0x16ca280c05d0d5e 0x19da282c38f0722 0xf2433b453f9116))) (q (q (w 0x184402e86468793 0x142e285869a8aab 0x19da2c3c3ad0fcd 0x89447e45478a8e) (w 0x177608083f08b93 0xaf2308c3ad0709 0x224c33b46af85d6 0x68e0d181f48da3)) (q (w 0x1fc21dfc3bf0b0d 0x1cc35583ab0bda 0x5cc38a458780aa 0x79421f846882e7) (w 0x214402a821b03c6 0x411b44698b02 0x16543f788528003 0x2942db85ad0d66)))) (q (q (q (w 0x1b66088860a846f 0x1806088810d0c01 0x1c56069820503ed 0xaba04fc0cd013d) (w 0x754461422f845e 0x19da39ac145034a 0x124433b4317862e 0x122e24586768923)) (q (w 0x86a110c0550441 0x11f4191421b80aa 0x1a6e02a869a8647 0x19da1f2c05507c9) (w 0x15426844af895e 0x134e02a84d289a3 0x19da267c055099d 0x11f41904315862a))) (q (q (w 0xc7618e86768643 0x13aa233c05508cd 0x15427344eb80aa 0xf9e02a83e689cf) (w 0x872255c4ab0ced 0x154236421d80aa 0x125602a849488db 0x1d6a39bc7690ced)) (q (w 0x1543a1475b88fa 0x1da623e87708e87 0x19da276c05509d9 0x15fc33b47718efe) (w 0x150602a85408aff 0x19da3bfc0550f2d 0x1542e547978f9e 0x1d5e23e87568b97))))) (q (q (q (q (w 0x19da3dac7cd0ced 0x15403947cd9022 0x15e602a857880e7 0x17c22a1c0550a85) (w 0x1542fc45f180aa 0x129602a84a48bf3 0x19da2ffc0550bfd 0x15432247cb8f96)) (q (w 0x1f3e23e882e8c8b 0x19da3f3c47d104d 0x11f413a46f38de6 0x1fbe23e882484eb) (w 0x19da2fec0550bf9 0x35433b47f190ce 0x1fde446867681ab 0x20b2352c0550d49))) (q (q (w 0x1c2c33b481188fa 0x14a602a85288e17 0x12ea1eac05507a9 0x208c33b44bb88fa) (w 0x1aae02a86aa9047 0x19da412c0551235 0x1dec33b4827922e 0xf6602a83d88ef7)) (q (w 0x492416c9150ced 0x154364412580aa 0x1e2602a87888d93 0x1b2a13dc05504f5) (w 0x15436e46cb80aa 0xb4602a82d08dbb 0x12f20a6c47d0299 0x11f412144bd88fa)))) (q (q (q (w 0x1ab602a86ac8487 0xed2375c0550dd5 0x15423743b588fa 0x136026867688df) (w 0x19da39dc0550e75 0x10e433b43df87be 0x44e08986768873 0x19da207c055081d)) (q (w 0x1541d543e187c2 0xf1e23e83c68757 0x1df239cc47d0e71 0x1543dc477d80aa) (w 0x1f8e02a87e28f73 0x19da246c48d0ced 0x12b433b47118e22 0x12fe23e84be895b))) (q (q (w 0x17ca014c0550051 0x15441d45f380aa 0x17ee02a85fa905f 0x5fa235c05508d5) (w 0x1543cf417f80aa 0x12ce02a84b28f3f 0x19ba41dc055107d 0x1eaa337c05508fa)) (q (w 0x15437f47ab80aa 0x1f1602a87c48dff 0x19da360c6c10ced 0x11f440f483f90be) (w 0x146e02a851a88fb 0x19da208c4110ced 0x5dc33b481f90aa 0x1d3602a874c82ef)))))))) (q (q (q (q (q (q (q (w 0x22ba258c4b10ced 0x154345485580aa 0x17de02a85f68d17 0x1ea2167c055059d) (w 0x15446047a980aa 0x217e02a88a890bb 0x22223d8c7b10ced 0x1540b4486780aa)) (q (w 0x222602a889482d3 0x9721f5c3eb0ced 0xea433b425d80aa 0xc6e18d86768753) (w 0x19da2a2c5450ced 0x15422841c38386 0x141e02a850688a3 0xf3a227c44f0ced))) (q (q (w 0x15427143cf80aa 0x144e289867689c7 0x782445c99f0ced 0x96c33b41e180aa) (w 0x22e045867684b7 0x1322199c0550665 0x15419b44c980aa 0x93602a824c866f)) (q (w 0x6da0b7c05502dd 0x15412b41b780aa 0x56602a815884af 0x19da34ec0550d39) (w 0xb5c33b42a7854e 0x110602a844085af 0xef2139c2730ced 0xc4433b405580aa)))) (q (q (q (w 0x5ce0b986768623 0x14321dec98b0ced 0x147410081f302be 0x15dc0eb81d5038e) (w 0x269c33441f38a56 0x22360ec868a8cef 0x224e2b785590999 0x13e427b84450971)) (q (w 0x225634286788973 0x150216ac2d50a65 0xe942734533834a 0x17c21d2c499109a) (w 0x14421ebc3d70b2e 0xe4c2944511832e 0x22a60c988ce909b 0x13c21ddc3bb0cf1))) (q (q (w 0x5dc1a284f182e2 0x20b44138474915f 0x198c0ed845c88eb 0x45c27a84970cf2) (w 0xe34223819902e2 0x193c40783ad0772 0x1c0c23a8703088e 0x5c420b4199888e)) (q (w 0x198c40d835a88eb 0x106c08b84390cf2 0x1d2c17a82f1110e 0x203c3ca84770586) (w 0x162c3c88171092e 0x111c3e5819909f2 0x211208bc447115e 0x13bc454419989e2))))) (q (q (q (q (w 0x1c4a0ccc4470332 0x30c1c4435b917a 0xa1c0d286dd090e 0x17c42ea84970f2a) (w 0x256c1ad842f0ffa 0x45c22384f903fa 0x5c423b81990f22 0x666223819909f2)) (q (w 0x45c0cc84750975 0x40442789a08713 0x1d64409864e88eb 0x1f443c980c30106) (w 0x1d5c19c847510fe 0x7f41da87030f22 0x5c4223880f041a 0x45c0cc84bb0712))) (q (q (w 0x66622388a88107 0x6660cc820d1371 0xcd2106c193118d 0x80c49d43358326) (w 0x196431880c90bf6 0x115414988848713 0x76c1954475888e 0x15bc2fd81d503ae)) (q (w 0x1d642b385630baa 0x11d4082862f0406 0xcd40cc815d09be 0x1962082c1a50106) (w 0x80c3ac815d8192 0x20c08285430a56 0x12ea082c3350c62 0x38a23ac447041a)))) (q (q (q (w 0x1bbc07144ef8e12 0x1c22278c5430aee 0xe3429484f10dde 0x125c0ed84ce89e3) (w 0x106c33c84f10f22 0x1e5423b880f0586 0x111c23a895b02e2 0x1a4c08283350332)) (q (w 0x111c10644758be2 0x1d641f3871e89e3 0x15bc2ba85630daa 0x32432e471f843a) (w 0x14ac3ac899103b6 0x1c7c38483e70b6e 0x1e54161838d084e 0x13c425d81fd02e2))) (q (q (w 0x6640828083066a 0x133c34a821c8193 0x1a564c98647084f 0x1f5c2aa896b099d) (w 0x159c29d86930d52 0x1a5447f87590ad2 0x11dc20d85c705d6 0x12ec0fe81710f2a)) (q (w 0x414041833509e2 0x1e4424b84470332 0xa641ca45c78192 0x171c0418475072b) (w 0x1974436865488eb 0x23fc3ac87270ace 0x11d434a82430c9e 0x3243c884970b8e)))))) (q (q (q (q (q (w 0x7f40b884770836 0x111c08284f10976 0x32619a81990106 0x14a2082c1db084d) (w 0x11e4161829308aa 0x90e2238177071a 0x106c0cc81050cf1 0x22a082c44708ee)) (q (w 0x414463896307fa 0x22a2045c0c9088e 0x22e223808b02e2 0xf9c2d8886d0cf1) (w 0x106c1618199071a 0x105c1d4864f08ee 0x13cc422817108f2 0x22c24b8083088e))) (q (q (w 0x151a082c6630192 0x15bc07183a983a6 0xe3432a862d0226 0xf9a071c44709e6) (w 0x1e5408982c30b5a 0x38c121862f0cae 0xe340b8810512b6 0x22c24b84f3108a)) (q (w 0xcd40cc8083088e 0x12b40bb408b8192 0x111c3cb88ca81c7 0x44e0ed868a820b) (w 0x414377875d018e 0x111c3cb82f10332 0x38c33c80c90116 0xeea045c0c90116)))) (q (q (q (w 0xcf417884970332 0x7f41a284f909ea 0x32606484470116 0xf2c147819308f1) (w 0x13e427a833d0192 0x20c19a808b03fa 0x4c0e54083888e 0x2143bd4013839a)) (q (w 0x1022042c7f70a7e 0x104a045c2590462 0x1c1428540c9832e 0x25fc48487bc81c7) (w 0x7b2082c1950326 0x254c333417187fe 0x6563ef83cc82ef 0x198a0ccc1db0439))) (q (q (w 0x86a0e5c67b08b2 0x1ffa0f6c5430aee 0x1b5c259421b843e 0xb0c233421f8332) (w 0xbc636b82208487 0xcd60ed836307d1 0x26ca16ac2d50a51 0x167a1a2c10101d2)) (q (w 0x8aa1ddc68f01a6 0x21a4455878f062a 0xf2e00e84190e8a 0xee020803b0689) (w 0x47c01f804901d1 0x3a61dd86588083 0x1d121a2c4d50bf1 0x18c21ffc95105d6))))) (q (q (q (q (w 0x14ec080811f0a7a 0x1d1437383f10bf2 0x2c41ff80070126 0x8c01083cb010e) (w 0x1c821ffc0870162 0x19ec26d86bf03a6 0x24c14c83010526 0x74434874507fe)) (q (w 0x89c3ad80b10046 0x10d2180c0870642 0x1d6c113830105de 0x21c05887450642) (w 0x19d426582c68603 0x1d2c4a886bf0cf6 0xc0418a851305c6 0xb041c0874507fe))) (q (q (w 0x21c058801d0046 0xc8632986808603 0x198c1b180e30699 0xc0c04980e38cf2) (w 0x1d1416183ff0c9e 0x1afc18080870162 0x74c266438187fe 0x158407181010182)) (q (w 0x254419d83150a86 0xc041c082ef05c6 0x1c32783030126 0x1d1416183ff0036) (w 0x841e580870162 0x1e04380b10046 0x2c400e802300f1 0x21c003831f0452)))) (q (q (q (w 0xe7c24785b2800f 0xcb44b6853b12be 0x14a42fc86450d4a 0x8604387408037) (w 0x108400383530582 0x9a2011c00706a6 0xdc433c84dd03a6 0x43c331869b0c42)) (q (w 0x1cc2d680930152 0x2c455889112a2 0x8415f82c304be 0x9b41158353010e) (w 0x8c1388817061e 0x2a03cc007062e 0x21c03c874b0e8a 0x1c0118271061e))) (q (q (w 0xb8c01082be80f3 0x9c4187835300f2 0x3a2010c0070046 0x24c21082631342) (w 0x1c01083530606 0x2c00e87288047 0x1c011802106a6 0x26b415f401d810e)) (q (w 0x21c3a087290043 0x8e00e800706a6 0xec4d980410581 0x37421b833b01d2) (w 0xafc13182e505da 0x2ac03484210042 0xd4c00e8023000a 0x21c1818093000e))))))) (q (q (q (q (q (q (w 0x124200ec355000f 0x2cc04784c100ea 0x8607680e7067e 0xc32011c28f05ed) (w 0xd14193807d0fc2 0xc403082350f3e 0x14f201dc4950c8a 0x41c05280290d12)) (q (w 0x1d611782b08083 0xba03cc38d0a25 0xbe1cd88ff040e 0x1e3e980071139) (w 0x1f61ab809307a9 0x1f2047c3b10ff5 0xfb203ec38d0586 0x80c3f240a9877e))) (q (q (w 0x17c06880fa8157 0x34602685128167 0x38e07c86890439 0x39e30b84710c71) (w 0x3a60c781110fc5 0x3b607d86890441 0x362087c3af07dd 0x3e206cc38710e2)) (q (w 0xd8400d414f829e 0x34c0a7401b8d4a 0x46c1788778829f 0x81e10b82d48237) (w 0x85e1c8838f0f6d 0x24c117c89d0c9d 0x33400887f884bf 0x19141a283610062)))) (q (q (q (w 0xb0618383d7092a 0xdfc01886a30e7d 0xd7c3c683d906f2 0x142a018c30706ce) (w 0x13943b442d586c6 0x1412178c79905cb 0xb240598301925e 0x17e435284ed0a76)) (q (w 0x73438080f8861b 0xd40b685c4863f 0x13ac03d800d04fe 0x3e4402837d01ca) (w 0x14d42ce85310e0e 0x1ee1cd856f0ae2 0x39637f82a10d49 0x76404c810d0e41))) (q (q (w 0x8d4351852882db 0x15343c38137058a 0x184072851f0a42 0x16243228495019e) (w 0xdd407540e58bf2 0x17e42c4807484ff 0x1a2442940758586 0x81423743278332)) (q (w 0x47c452433f84c2 0x1d940d7821686a7 0x1a4c2d684d107ca 0x1e8429c853504a6) (w 0x2942d587a50efe 0x19f4447811506e3 0x6bc12c821686eb 0x134426983e50eca))))) (q (q (q (q (w 0x14e429a86930b5a 0x6be07c877f063e 0x73210bc0a706ad 0x114c16743798336) (w 0x1afc3d989b2859f 0xec606286ca8703 0x1dcc3aa888309f1 0x1a1c3a88703061e)) (q (w 0x9c42f2804701ae 0x1b721dfc069000a 0x94095872b12a2 0x4f6002813d02f6) (w 0xc3c331807d04dd 0x4944a8874b0d5e 0x108409e8183030a 0xefc38d80c3057a))) (q (q (w 0x9c42f280471372 0x21203ec0d700d2 0x179403e813d87fa 0x25aa03ec06904e2) (w 0x15dc092821d031e 0x1f442143bf8a86 0x1b8a03ec06904e2 0x2fc1e5c61911b6)) (q (w 0x2942e880e2817f 0x136c0e987da87ab 0x1dd438d83d507af 0xb7c1c183150eb6) (w 0x24357876d01ba 0x1f432782bd0d0e 0x26e4061827100d2 0x1d6c1eb40dd81ae)))) (q (q (q (w 0x69439d42df8c9e 0x940e98183030a 0x9bc19e881109b6 0x11c061800905be) (w 0xc54208402581ae 0x1bf42d54025804a 0xa3c1c18303014a 0x8b434380250456)) (q (w 0x145c32782bd0842 0x9c4002806900fa 0x9606b89b90186 0x1fec148847d1045) (w 0x1a1c0128703117a 0x1f41388069057a 0x7bc01580be804b 0x1d5427c820f0256))) (q (q (w 0xaf4343877305c6 0x124a015c64f0162 0xf2a015c02b0452 0x13dc48f81bf0176) (w 0x1d2c09383390676 0x1d44381802b00ca 0xaf4210822d0d0e 0x2c4061827100d2)) (q (w 0x35c4dc80050012 0x1f4327802501ba 0x1c6c1ea864e800b 0x30c03e8025000a) (w 0x1a442180d71372 0x229c33c400584e2 0x962bb80098cf6 0xd442cd85770439)))))) (q (q (q (q (q (w 0x19608088e68057 0xd3a03ec6850f49 0xc5c1c240bf8542 0x49e24b849081bb) (w 0x4ae0ed848109a1 0x6fe212810505e1 0xde0fa803703ed 0x43433288c50c45)) (q (w 0x7be3cd87af022a 0x71e35581c70c89 0x7ec0ff82010a9d 0x3ec29b85650eb2) (w 0x24ec28641f5834a 0x8a6019854e841f 0x1aac2f987a90402 0x9be0ea81d7034a))) (q (q (w 0xf92138c059125d 0x165436a834d1042 0x2492148c56f0aea 0xe343dc42df847a) (w 0x936165824c85e3 0x115411a82b30bf1 0x18ec229865a8567 0xf2e04c831e867b)) (q (w 0xf564bf81c10f79 0x77e0d281df0795 0xf2e3ac86cd0331 0x1b5405983d30601) (w 0x201c25c43d78a76 0x9f4294420b8416 0x17e42c482c5055e 0x95428a850484fb)))) (q (q (q (w 0xddc15682af0022 0xc32066c0b3019a 0x14ec059892f12e2 0x4fc0c842ad8bf2) (w 0x1ad436281ff0402 0x1c0c3e842af8332 0x1bcc3bd8241014e 0xff42bf4377862e)) (q (w 0xffe43d89b887b3 0x1964dc80651341 0x822204c2e30579 0x22941f8804d0fde) (w 0x105e47f86dc8823 0x85636e82150a65 0x26cc03281010821 0x14ca032c9a107fe))) (q (q (w 0x63428e43ff8126 0x268403288d28823 0x8ac044805280cb 0x29c046831306ae) (w 0x22627184ce80a7 0xcba046c11112d5 0x161c1e781b50592 0xe4c42685bb09d2)) (q (w 0x1bc383827b040a 0x26820dac0730ade 0xafc32042c987c6 0x191441483aa865f) (w 0x1bac3be82ac879f 0x191220cc0730b5a 0x16241c880cd055a 0x17e41b786c70a76))))) (q (q (q (q (w 0x19041e6850f0596 0xcba066c6750592 0x1a6c11682a10586 0x14d42cb85ad069e) (w 0xcbe02b82c90a72 0x1e1c1a782530d35 0x742210c39f1242 0x14d42ac8853001e)) (q (w 0xde42484427814a 0x11742db84970ac2 0xc643a9437987ca 0xf96002835706b2) (w 0xf8221ac7b50e95 0x7f40cc43e1844e 0x16dc24b857709ee 0x1b3a21bc69b0d32))) (q (q (w 0x142c12e84d30586 0x156436a856f0bc2 0x19d426184cd0abe 0x134a223c2c907d2) (w 0x15bc2f0825d0d9e 0x108a22ec4c30592 0x170c44d8143080a 0x142c12c82810446)) (q (w 0x1a4c36a84d30e86 0x15bc2b985750ab2 0x142a0a1c2c907d2 0x156436a845d0586) (w 0x1172202c2c90abe 0xb0c24b84070a5a 0x152421b84f70026 0x69444d813f0a3a)))) (q (q (q (w 0xb241f48675080a 0x7f41c680090356 0x50c12e819902ce 0x22202c2c90986) (w 0x130c0a1812f0106 0x101416483e90cea 0x108e1648008880b 0x1eb427b83410179)) (q (w 0x54c04c86210846 0x11ec14b843302aa 0x9740c28093071a 0xb240cc81fd0986) (w 0x126421b867a817b 0x101405e82c30d32 0x111c1f48675071a 0x1b9205ec2c90286))) (q (q (w 0x126c12c814702ce 0x1a2c3f18281093a 0x2f436185790d5a 0x13dc33d40bd8592) (w 0x50e1c684970932 0x1fc44d840307f1 0x164411185bf0722 0x121a03fc1290a46)) (q (w 0x1fc0cf81cd1052 0x17840a184cf028e 0x158403785d300e6 0x193c1b6836f0a86) (w 0x1fe0b381fd06c6 0x106c232847b0ce9 0x50e1618185099e 0x13dc222880b0eed)))))))))) (q (q (q (q (q (q (w 0x24c20584f50cd6 0x22ac36281cf08fe 0x17c42e085430ac2 0x131424b83630c9e) (w 0x6420a3c4990cf6 0x51c09f816f05a6 0x131424e82070cea 0x59c03f85290286)) (q (w 0xdb412e868b03fa 0x130c03985e10ade 0x32c0a080e480ff 0x3962d584cd03a2) (w 0x50e28988790e21 0x22320a3c03b0cad 0x58c2764153840a 0x58e258812e82ab))) (q (q (w 0x17aa0b7c3b90c59 0x6ba0cfc38d0962 0x166405f41af81a6 0x2fe35285f9092a) (w 0x22fc29088e50115 0x3f4151869a8117 0xd320e6c29f046e 0x1a4c29285970256)) (q (w 0x81e18a881e8257 0x1cd2111c0d30ca9 0x96626682378426 0x146402f80cf0f55) (w 0x7440ee81370a96 0x150c2b081a5099a 0x7a60f488d483bb 0x88416a806d0b5d)))) (q (q (q (w 0x16c400880cb019e 0x4ac37d831f0ae6 0x73432389930e3a 0x460d2864f014a) (w 0x83c2b784270661 0x8140d28851106e 0x14ac12c883680db 0x211a095c5770ac2)) (q (w 0x2943c24259814a 0xb4e1e88658853f 0x15bc16382370f8d 0xb56037856500e6) (w 0xfba1a6c8590cbd 0x4041a280f305e2 0x8241f742f1860e 0xf4610283ca868b))) (q (q (w 0x88a1f7c2050e4d 0x14ec05285ab0582 0x16b2160c64f0bf2 0xdc21bcc37910fa) (w 0x5c194437183b6 0x22cc0e7850b04a6 0x33c2ac86d5069e 0x15bc2ba84c9073e)) (q (w 0x814453821f01c6 0x94c4b3401783b6 0xd3c459850b0966 0x150a0e7c59b0b6e) (w 0x29400b4025804a 0x4a00bc8950cf2 0xa741be4013894e 0x13bc486821f8a52))))) (q (q (q (q (w 0x1c3429d857701f6 0x268403785f90a86 0x80c0cc425391fe 0x150c32e862b0aee) (w 0xab2129c9a104a6 0x1b543be867907a6 0xaba14ec6450bf2 0xa7433382ad834a)) (q (w 0x14ec22b80d30fae 0x150c2b085770bf2 0x87c1eb8176853b 0x17e429d80fb0c8a) (w 0xca64538668843f 0xabc32582cd0a01 0x19740ed81a50a66 0x14ec22b829d0caa))) (q (q (w 0x15842bb85f90b12 0x106214ec9a10a86 0x17e436a867907a6 0x7f42a28766869f) (w 0x199c30481990206 0x94c06987d7069e 0x150c2bb85f90a76 0x1f1c3344103853a)) (q (w 0x1c34069821f0e12 0x40c2a1857700de 0x26c2081c6591342 0xa762aa82538246) (w 0xa7402e84570559 0x1ea42a1856f0ac2 0x40c14c80730dd6 0x1a041028758853b)))) (q (q (q (w 0x6840a28936855b 0x2dc09288890d16 0x2de03785650e36 0x1bac05b844d1361) (w 0x40c14e87a900be 0xa7617e83f4816f 0x2dc17ec1010702 0xb5c32740b78206)) (q (w 0x15dc00482d790b2 0x2dc2fc85430a76 0x2de08182fd0206 0x434081c44d0c35) (w 0x2dc32c43f9936e 0x198c4cb829a816f 0xc0c02f870e8807 0x1e342828357125e))) (q (q (w 0x274050864f06de 0xc7c3d080bd0126 0xa6c0d281db071e 0x2dc33c80d30cc6) (w 0x4fe09f8012871f 0x15d42af82211136 0xc7c10081ff07ae 0xa6c0d281db0796)) (q (w 0xf4433443d781a6 0x1f021ebc0d307ae 0x16841bf82a9054a 0xdec18380d3014a) (w 0x2dc1c780650c9e 0xe242268620854b 0x34c33c85d103be 0xa9615282fd054a)))))) (q (q (q (q (q (w 0x38c32780931115 0x151421b81fd112a 0x1c5c14b88970586 0x67c09781950852) (w 0xa6c2e8838d0bd6 0xa9433c83950cc6 0x100c0698299016e 0xb5a0cfc0b701a6)) (q (w 0xa6e014856f0a6a 0x10a40fe85451175 0x1884097819508de 0x18c41e1844d0962) (w 0xa6e06980830536 0x26c403d844d0c61 0x2410288350e32 0x1744069829b0cf6))) (q (q (w 0x2dc14c8457033e 0xa74331407b854a 0x2c205bc1010592 0x30405d8027010e) (w 0x1ec05b8380804f 0x21e320807b8cb2 0x2c632388a70c91 0x2de00388590c9d)) (q (w 0x201c27b820b0979 0x193c04988ab1016 0x1e8418f81fd0b4a 0x191c4c981a50796) (w 0x1e8205dc07b01be 0x30606981a503b6 0x19e20cfc363053d 0xa6e003864f0182)))) (q (q (q (w 0xf4432440bb8176 0x2da14ec0df0c8e 0x34c15685690a76 0x1c060864e816f) (w 0x1ec05d829d016e 0x2ee2c58162816f 0xf14403874b05bd 0x1f603e86788183)) (q (w 0xd8c3c44163845a 0xa7633c86630c62 0xafc222817d08f1 0x34c03e417d8fb2) (w 0x8b400380a90c9e 0x193a03ec08702fa 0x2940a740a9853a 0x1c5c15b818302ae))) (q (q (w 0x4bc0fe84730272 0x82c2c5854509e6 0x1d2c25780a90182 0x193c03e82eb05ce) (w 0x1f605b8087000e 0x38a054c007010d 0x19a2060c8ff0e36 0x1c220a7c32106e2)) (q (w 0x5dc0a787190c2a 0x1aec29b870d0f86 0xafc15d805704c6 0x53c340415781a6) (w 0x34c0b18156829f 0x304226862682af 0x14d40ed80a506d6 0x20d2060c681069a))))) (q (w 0x55c06080a50ba2 0x21c054864f00fa 0xa0c38440c1816e 0x34c0a780a5106a) (w 0x193c06082c305d6 0x21c03e80b70152 0x7d8cb2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,218254266155014),(2,14698537099),(3,15503909071),(4,175938773909536),(8,614082944617474532365700890656),(9,93695514408154967579131944),(10,846849518089030855946956030024),(11,9150593935602455601184),(12,1121523315909451977),(13,5111707005502737599354427712733206),(14,118211393142935),(15,1139547611097325646),(16,2810231490018892465337052939756773910703603826),(17,1135039612819579085),(18,138555108999200),(19,64685316704132068912824465),(20,21475295261),(21,26297162157931235939450902),(22,68725986705437),(23,8458304593732594053445274197794833),(24,3858483556694910362998453838504726118323601414),(27,172627352502283),(29,282283578217540755963993391126),(30,66498963705985443386523794),(32,5838929949),(33,16174932113),(34,1085485721589457035),(37,1441218403963764753),(38,995415378846400626),(39,4132561606655254863912),(41,544758604427789899019886682257),(42,14020966784797604806688),(50,1761313),(54,123617277259590345895084064),(55,3407982),(57,3383406),(58,517492185239027637977648087054),(60,139104931954781),(61,1117025214242963535),(62,1117025214242963488),(63,36574249289928777029582880),(64,4787193425973211725245748555784332),(65,16980517037),(66,124259512541298),(68,7708246677015855167254775164534840),(69,32702370427496626141899870971053987423418547519494),(70,136349105987617),(71,76473745650158324044890312),(77,1540297598853333017),(79,104584702257691367991533587),(85,21072592925),(86,13577366650333038239821),(87,12987016787981905813536),(88,11807051250633477308448),(89,1288079526508888075),(92,1441271737995706424),(93,9335137989764784038002),(94,4464630033127414890552),(95,33249039104117203223707670),(99,1139537164663234671),(100,1121528813870227601),(102,1080977168387547227),(104,9335174017465445892210),(106,990912325082046578),(108,990912328102019210),(109,76170444013849974603464852),(110,990912328974418034),(111,119860592492571),(113,270246766115504150),(114,51513385890571592527500844930133393430),(115,10552501493742019657754),(116,62129789403153),(117,12618036865563303231567),(118,252227969559511054),(124,157232310468630),(125,157232310468622),(126,157232310435854),(127,157231907782670),(129,8892344073301466497048),(130,136905372786865),(132,931042139757982528365619109949),(133,131956832059503),(135,1013430326641557661),(137,66527835947040),(139,1139543211574141042),(140,136905372598441),(141,4169401060403506970641),(145,139103321661585),(146,60477166452768),(147,115460667252850),(148,222104838832168),(149,1950127365845942294),(150,1139547611030061237),(157,127008761372807),(158,126458535796850),(159,767553654031605494408584462375),(161,1139547610426335346),(163,4665493985155457171392671915442198),(165,136349911810081),(166,74962256293718162583183475),(168,74962293182698312127078598),(169,68726858973209),(170,76469022698140424242397216),(172,309518863138905041861486051354),(174,14629969947),(178,75264524642109967967109296),(180,10588867998052820164634),(181,9298280541963484004523),(182,8389550105),(183,9335061429124296605724),(184,9335174030110970667160),(185,9187564043225106022514),(186,1139547609620979900),(188,71636972226331059042861204),(191,14316114619603850887185),(192,138548935098401),(200,4132304886632550826000),(202,927840491164500079),(204,175929981108256),(207,4464630033127280664608),(209,94902890647218711393550342),(215,299615947471999269705080897558),(216,517290344743233387603467071870789917147193),(217,62476251402708055010567876863376916520),(218,37782990583552574746787866),(219,710640149700285549333606301718),(222,139102986346675),(223,623997044324473767416338448499),(225,9150580471538992169074),(227,495428948185055258),(229,623989483815194188581500756000),(230,33551270559020860517384214),(231,71780827090787119222936129863204175894),(238,299616250183119053924639850502),(239,544998778978123801),(240,96715689062810399510044678),(244,9187293788211378331798),(245,136905372278937),(246,60477166518320),(247,16107044897),(249,15976627795826120540183),(250,4242931298532222681098),(259,1121520566727778418),(260,123709890822301),(261,1139543210299138205),(262,1121528814205984941),(263,517946945717927962),(264,9298280541963484111028),(266,517974432501940246),(267,118211594100883),(269,623997044324473768516387455091),(270,175925887434784),(271,470992671531038303017036931702742220800026),(272,175925618933792),(273,123159932829723),(276,234211372765085711),(279,127007485771862),(283,172631043547185),(287,936862535436583047),(289,13577744952702140252264),(291,127008761307271),(293,8560329705974331482318),(294,542281209981985938386473713678),(295,103367400792108542871592982),(297,139103321595927),(299,117270416625535002922450961),(300,170432020537382),(301,9187564043225575850098),(302,175938503835680),(303,127007485247511),(304,131956025983003),(308,60476897886230),(309,827043686681441294707860275270),(311,4243246582943812157466),(312,213856555245583),(313,1139547610426384498),(314,66499000716595771708375155),(317,4058720595412903002138),(318,4058720588815833235470),(319,846782120142559458392667709515),(328,794823699591872109683300106262),(329,139104932995150),(330,224851671465990),(331,1085494517749383337),(333,9150625505881031925792),(339,1035949424625729650),(343,792375321358280039168951451664),(344,12322920481182758518798),(345,463918595677175822),(346,76472675203013761460273184),(352,4543799557756877196735694561198112),(355,68726859104288),(359,1657386792527716369),(360,2515318406800869513226164955185184),(361,157244793299031),(362,68727195156512),(365,29017319088589939268976656),(369,116562259992721),(370,623997043992400840645837717619),(372,990912328638808198),(376,557135886064287667367516356641),(377,1013430876665806993),(378,132505379938449),(379,1135039612819579088),(380,113259361976353),(381,224855429668879),(382,16175079457),(384,3579087235097609560074),(389,7464233779847732961745848897241160),(390,33249039117628551861633047),(392,8302030246898474532978),(393,118211795427475),(394,120410819158130),(395,120410953375858),(397,9335174021863828021362),(398,120410684416114),(399,252229069071138838),(400,9298276029016866521177),(401,981901281160478835),(403,544983387694432270),(404,11807051237433633669152),(405,7504798598752878630140239046606888),(407,10588867995857487839247),(408,27447746566),(409,309521281802300123644080586801),(410,544997683829071904),(411,495429497873760281),(414,1080983771161682010),(415,1080983765725872153),(417,9003002017000365203609),(418,1013424278790733981),(421,1540279456911474758),(422,10552672637123050528800),(423,9150080509851369857056),(424,1540278906820018198),(425,123708950945945),(429,1139547611097514095),(434,123159664853081),(442,5030631827382989614259509857542170),(443,76473081472793875477373042),(444,58654639767851103546791415749043027990),(446,1558296054712582170),(447,1558295504352788506),(448,16174415905),(453,68727060938769),(466,63140865400600210088290008187105935388),(468,139104931954745),(469,495446542653210650),(472,60477166403613),(474,9335169526510470668403),(475,121510733349021),(477,409872651033772054),(478,136901345615986),(479,9150233641036068388896),(480,1139547609218121885),(483,9298276019114752237646),(484,15385147570105860448316),(485,544998780857221146),(486,16107815023),(487,7932595398237759995930),(488,563016481592573978),(489,12987052816778052313120),(490,136905372786869),(491,5111721853832070091632987702157344),(492,9298276032315267891314),(493,123709756670152),(494,12322888959833724805134),(495,990912328840626290),(496,8523382168583398826098),(498,120410953343126),(499,1585320401323032608),(500,4464621025927824343072),(501,563012632094400526),(503,4612208499212189098010),(505,139103321694353),(507,1085491220019675281),(508,1085491219884884001),(511,83020846317624),(516,954876934013198478),(519,1950152100898144278),(520,1747458781316784172),(521,1121528813870227632),(523,981870488392155196),(524,36574064763937945572409376),(527,1139543210634641553),(528,8276094731445308140653526317793302),(531,1860034478215528455),(534,136904701190297),(536,157236001505309),(538,9187564043225173450866),(539,626464155263030187089012916256),(540,990912328974811250),(543,37783101318056363772248104),(544,7627097171416228316221363402178593),(545,4575283473772280610860),(547,4464630033127079084054),(548,9187564032779745624237),(550,132506251927705),(551,75264155635162102235725938),(552,508963386768687136),(556,309519166071363266107903713312),(557,1139531116342124698),(563,13577312605488510992464),(564,4237642536536581450522741654308784237416251444),(565,36574175502948083540820000),(566,13577312605488242360368),(567,4026744857),(574,9335038907277064642675),(577,1020099166546656298998465691680),(580,14161445043),(581,134705409843314),(582,1139547610090717298),(583,1752057487357558801),(584,134154512908402),(586,60475287191566),(591,4612231016112089432136),(593,60478441521184),(594,931043344219167655751412547668),(596,132506252435616),(597,136905641074802),(598,9335174030110500823154),(600,1139531664151781490),(601,12987052816778924843040),(603,9187564043226314350744),(607,1135041810433212531),(611,37782510950181810334679046),(613,9664602161),(614,170432020283414),(616,1693419988130136120),(619,8523382166934332252302),(620,1121530463808970936),(627,1711436585663037500),(631,11807033223037472997408),(638,139103322218524),(639,113260167282721),(640,827030392371331861258491396113),(641,75264524642054434038972448),(642,1747449987975569480),(643,4612194985664930611232),(644,544997684231733304),(646,175925887369248),(647,508960090113040416),(648,1121528812326690961),(649,139104932823154),(653,522480786076221490),(654,213308745809960),(655,222652312666118),(656,224851335921670),(657,224853617901608),(658,3449143),(659,33247083533042367032541190),(660,495449291499372576),(661,3547451),(665,63229301030934),(666,3383583),(669,3514655),(670,157232310493206),(672,60476898033686),(673,3539054),(675,139104932528242),(676,3186983),(679,234211372765085706),(680,198182024312340486),(681,222104301953034),(683,1139547611030405333),(684,3383607),(686,436899747497377866),(688,3547447),(689,3383611),(690,3416379),(693,8855419053355559501905),(694,1441220608356393001),(699,3547457),(701,513464788983578696),(702,37480131907821365445066780),(704,224306009833544),(708,3514703),(709,1139543211641249949),(711,27506272503542194532073478),(714,3383639),(716,3514711),(721,3514715),(722,113260167282749),(723,1819510327235371014),(725,157236001505306),(727,2877773149089082458118),(730,3285347),(732,414381198463467542),(736,3449191),(740,1139543210634739888),(741,60479045820486),(743,1040445877024571527),(744,2031673),(745,3416435),(746,3449203),(749,1288149350664634390),(750,15101296673),(751,1824024375511933004),(753,37783396497502685985865832),(756,76171477306276165937881288),(759,4612231017211601059900),(760,3440750),(761,63229300916250),(762,3383667),(763,563009333223620640),(764,3506286),(765,175925618802717),(766,4243215057748501389391),(767,60476495314970),(768,10201727009),(776,1139534415481421978),(786,136349643374625),(802,60475287224342),(805,119861129461783),(806,69521130293702676906770446),(808,9150666047630171045977),(822,5131994359914411246737366922297366),(823,846820508149126327687409426454),(827,9298276029012705771609),(833,12322934001327489499206),(837,60477166518304),(838,13208413754460270542886),(839,157236269940758),(840,113813212446865),(843,270242368068960270),(846,4464607515128875319328),(847,13872496542763753201752),(848,126458467762203),(849,12322920488329584156742),(850,495449291230937120),(851,544999334170386520),(852,1288149350664634382),(853,60477166469146),(855,1085491219147604110),(856,1121528812528042168),(857,3547423),(858,66527835848736),(859,131951865233469),(860,562977443359727638),(861,157236269940750),(862,119856968712215),(864,1139534415548506226),(866,170432422887462),(868,4058720595963598790688),(872,8302021238599506788466),(873,132506252337312),(874,3514721),(876,126453501706273),(877,60479649579064),(878,63229301063706),(879,2580767),(880,9335065931070227300368),(884,139103322103968),(885,60479246696470),(886,986406530055225478),(887,139103322218696),(888,76472638732920062094139546),(890,37783396492985339107278880),(891,2629943),(892,13208413754460270772294),(897,139103053766856),(899,3416445),(900,136354475016249),(901,1139547610090455154),(904,139104932921458),(905,15436726383),(906,172631714914354),(907,132506654916777),(908,562999984958734350),(909,16912711741),(912,563013179098267670),(913,16107036775),(914,126454307012635),(917,1135039612819210412),(918,8486488679886492393677),(919,4612208486565724749856),(920,986406530055766216),(921,3039543),(923,986406529451376754),(924,9298280541963484291187),(926,1040445326866129038),(931,13651153631026661179442),(932,16644243513),(933,132505379938511),(934,60478978261018),(935,226507784323104),(936,1139531116342493384),(939,9335169523761758765171),(940,172631043571738),(943,1080987069696835665),(944,9298086821201158496334),(945,132506252443855),(947,9335137985368885264541),(948,1135044010866016371),(949,968390482010407111),(950,123709890977992),(951,1085485721589465289),(952,1017933926604423282),(954,1139544862251253964),(956,12987016787981905428497),(957,120410952876146),(959,3579064711049474424854),(960,1139544861244612796),(961,119856431841313),(963,1837521980254511180),(965,157232310493198),(966,27506161805062804009533446),(969,990912328639299788),(972,1121528813870252208),(974,1139547611097522389),(975,463919145969901590),(976,391843957262516250),(977,13577312604388730871887),(979,13577348635934797389872),(980,60479246696462),(982,76473708761179823500034248),(983,131951059927073),(984,8080281956762583310425),(986,1121528813870293106),(988,4243246583495850123290),(989,136904701657257),(990,136905574195431),(991,224857711648817),(994,4612181467718820225056),(995,175930249510944),(996,170430141235250),(998,1139534964968824946),(999,9298280541963484373107),(1000,990912328638890130),(1002,517961789661773853),(1003,1288072926284955665),(1006,12323366405167913754694),(1009,60476898017312),(1011,1040451375120064627),(1012,1666395641519685651),(1013,224857711681585),(1014,846853145309220564801958363154),(1016,986406529787306098),(1017,1139531116543705242),(1018,9298244507668504617179),(1024,76473708761179823164465352),(1025,16711614581),(1027,139103053611165),(1028,157236672569366),(1029,1085494518957662409),(1030,1121523315976626377),(1034,1135039612752502985),(1036,3763315956463528132614),(1038,256729370700505094),(1042,21475328025),(1045,4058639504778604052495),(1047,60479246696473),(1048,1013430876330598560),(1049,7505115550092362133623752429551632),(1050,562999984958734358),(1051,175930249445408),(1052,911193692718559914615343013959),(1053,542264284909772317393349246998),(1054,15101173963),(1055,9187564043226246914162),(1056,130306826453197),(1060,1139547611365736648),(1061,8080597252170094690443),(1062,4612181467718820167712),(1064,224857711607857),(1065,157236001505294),(1066,508967235059187729),(1067,9298280541962209190092),(1068,157236270391328),(1069,981902930159935638),(1070,123323420671523352985853984),(1071,8043708241230869151776),(1072,1785883),(1073,123708950945937),(1074,1121528813467541680),(1075,8265123213310912364576),(1077,1139543211977171151),(1079,118211392749703),(1081,127558852821161),(1082,1013430876330262673),(1083,1139531116678127770),(1087,1139531116342476954),(1088,113809252540554),(1093,118211795402866),(1095,136355548889145),(1097,176479334236182),(1098,136354474958935),(1099,626470506219332373586554446000),(1100,235847391854606),(1101,170432020283430),(1103,128107534688406),(1104,1135039611141693582),(1105,1121528813870399654),(1107,175930250043424),(1109,1859699),(1110,1049465171377447046),(1112,1135044011469701289),(1113,188022394642514),(1114,113260167282715),(1115,1139547061341700269),(1116,9150566928848098377817),(1117,1085495068646342832),(1122,123705595469969),(1123,1121528814205984944),(1124,15101190177),(1125,132506252443860),(1126,1139547610761887925),(1128,995415378376646854),(1131,123708951314577),(1134,1049465171444646094),(1135,981898531710288010),(1142,9298194954321929101383),(1144,13872496542763753201720),(1145,4169342504813331906609),(1146,136903225057464),(1148,16107036751),(1149,136905372401833),(1151,14631010331),(1153,1277979),(1160,123159127375905),(1164,170430141235238),(1166,126454038577185),(1168,1837537373954220104),(1169,12080971821),(1171,26105569286),(1173,123705796829329),(1175,26105536522),(1176,1179681),(1177,123709823811791),(1178,113259898847265),(1183,234211372563652614),(1184,108211921663784335138676774),(1186,234211372563619850),(1187,139103322202272),(1189,139103321718941),(1190,224855429701647),(1192,16108011631),(1197,1121528813870096557),(1199,138553095847963),(1200,1245241),(1201,139104933027954),(1212,1278013),(1215,136905372786872),(1216,1121498023584923801),(1217,139104932765880),(1218,1121528812595151032),(1219,1085494515601842257),(1223,131955220553809),(1224,136349911293980),(1225,136353266909241),(1226,1135039612819316912),(1227,138553095626845),(1229,5050916749743348250800121921994896),(1230,9335174030110903369933),(1232,1835041),(1233,136354072559643),(1234,9664471073),(1237,1085494518890602715),(1240,1245207),(1243,119857237147681),(1244,1277985)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2334977,get4 s2334977 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2334977 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d4488844d09fd 0x268417783f4810f 0x4041c0807b010e 0x6344a2407b80fa) (w 0x1bac10081ff0066 0x1aac2ff84a30f52 0x34c33e81a508a6 0x10641b7830c80fb)) (q (w 0xc8c19d803c8153 0x4741ab87e700a6 0x14e03d8674807b 0x1e8c26287e90f19) (w 0x8b418186830886 0x193c0c4835906ae 0x17342e980610126 0xdbc1b6846b0b12))) (q (q (w 0x1ea437585290d3a 0x143c2fc807300de 0x137c02984530596 0x87a037c07b00fa) (w 0x1bc1eb85f90b46 0x34c03d840100fa 0x46c02c830080df 0xf4302818f01da)) (q (w 0xdbc04987e7100e 0x7f42d2864f0c92 0xf441f4831f0c2e 0x6940ef83cb066a) (w 0x1bc32186471326 0x149a037c07b01a6 0x1ad402f80b7831a 0x114c10080a10f52)))) (q (q (q (w 0x19940d283cb063e 0x1bc31e87090cce 0xf2037c07b01a6 0xe34049803d83fa) (w 0x1a2c05c864f0c0e 0x63c29488b90a82 0x6940ed83350aee 0x150c35a82cb0a1e)) (q (w 0x18ec32e865b0caa 0x1be03d806f067a 0x2de35a8201016d 0x2dc36e40c1877e) (w 0x114c3d4805f00c2 0x1ec069807d00a6 0xf0c08f83f080fb 0x169430b8649016f))) (q (q (w 0x191c1e581df07a2 0x1f603780d300fa 0x1af20a7c3f30c0d 0x1334074865f0dc2) (w 0x15dc2b081db114e 0xcf432e865b0a86 0x1be03d806f00fa 0x1f60c782d90905)) (q (w 0x1acc35d82710d1d 0x69428e832b0bae 0x1e8412f831e82af 0x8040ff815703ae) (w 0x34c200818f041e 0xa6c0374157834a 0x58e4d0806f8cb2 0x5de3c188c50c35))))) (q (q (q (q (w 0x48c1e383ef0c91 0x854229893505f2 0x19432780a501a6 0x19740ed853282fb) (w 0x58c052817d067a 0x194327807b00a6 0x1ccc419417d80de 0x40404686e9099a)) (q (w 0x2360d280650c9e 0x19c15f823d0689 0x294318808d05da 0x41c088864f0202) (w 0x58c0be806f00ca 0x23605486ea80df 0x19e20b1c7eb0b01 0x7fc20840cd819a))) (q (q (w 0x1a2c3f1892f0402 0x1bac02f80cd0e12 0x1ec02984530f52 0x8b435140cd8c82) (w 0x81410183590afa 0xdbc1b6864f0126 0x14a4134868b0b12 0x76c2fc850f066a)) (q (w 0x18ec32e86550ad6 0x14c03d80cd067a 0x3041298008819b 0x1ea437580610cf2) (w 0x150c35985770166 0x2e40a7865e8183 0x19740ed88a701d2 0xf3402985430aee)))) (q (q (q (w 0x181205cc07b019a 0x217c05880e90246 0x15dc05c80c11326 0x14c06683cd0a86) (w 0x19441ba40b980f6 0x1ec33280070c9e 0x1be06980b900de 0x1c32783350cc5)) (q (w 0x1be05c806f0cf2 0x15bc1f984cb0441 0x20d429a86310cf6 0x76c05288590082) (w 0x14c33c80070c9e 0x14e32c80b900de 0x26e449888c50c41 0x14c4d0806f821a))) (q (q (w 0xd9c1af82da80a7 0xb141cf83e680f7 0x14ec497848e8173 0x8dc0ea85690a3a) (w 0x1402060c18b030e 0x150c2fc86b30b12 0xcc449083e6819b 0x131a0a7c0610546)) (q (w 0x33c06580a106de 0xf4439086f50e5e 0x61e102849902fb 0x8040ff818d0025) (w 0xcc405c87868027 0x1cc32280610b5a 0x20aa05fc495017e 0x128c24a8189031a)))))) (q (q (q (q (q (w 0x76c134421588a6 0x32c03081dc843f 0x4041fb838083bb 0x6860d081b2847b) (w 0x13bc25984310c69 0x17e42b785ad0a76 0x420d9c64f00e6 0x6cc12fc663112a)) (q (w 0x3143ac42718c9e 0x150c345852b1322 0x76c24c872e8507 0x1c0c38d86790cf6) (w 0xe3445582711016 0x774314427180a6 0x202432284950c6a 0x17e429d83590126))) (q (q (w 0xa0e38d828283bb 0x13bc0ee82410e06 0xf3403981b30ade 0xe34029840104e2) (w 0x1a0405280be8367 0x12cc19442718cce 0x15bc2d680b104e2 0x202c327825f00e6)) (q (w 0xf3401240b19156 0x6cc1dc83b70162 0x2c64d0838d00a6 0x35c1c2884b0e61) (w 0x6ce3c3885c81af 0x97e31a81a50155 0x202c1da87310f25 0xa843c542719156)))) (q (q (q (w 0xad41a589931322 0x9c4327869d06c6 0xa0c1da87930606 0x2c402984ef04be) (w 0x166429d80730ade 0x97e2a1852b0bf2 0x22066c2cd0199 0x15bc058805304e2)) (q (w 0x474013429b80e6 0x4bc0c2829705fe 0x1a2c09281d30e92 0xce410584f703fa) (w 0x1e4c13a82270676 0xa6c00483b50b16 0x14c039856f04be 0x35c00540278162))) (q (q (w 0x8040ff813e81af 0x1ad40cc813f9136 0x1cc2b7888f034a 0x23ca105c5f10a4a) (w 0x4e4225812f0356 0xc3c0c1822b0eae 0x3641c38383008e 0xac4351826300ae)) (q (w 0x77411682410d06 0xb2c2fc85890802 0x1cc2d680af065a 0x1a8a023c50f030a) (w 0x15f206cc2851072 0xdcc26f804701c2 0x143c2d680af065a 0x1f1c2be404780e6))))) (q (q (q (q (w 0x11c14181db01c2 0xd8c241864f01b2 0x2bc28782cb065a 0x22ac029837307a6) (w 0x1cc2e685ad0ade 0x100410585f90b12 0x8840d28012808f 0x15bc02389930db6)) (q (w 0x82c2f8852500e6 0x4c0cc40478802 0x11c38486b5034a 0x15bc29286790416) (w 0x100401380730be2 0xd8c00840138162 0x61c33d40118c9e 0x198c0ed801104e2))) (q (q (w 0x14c00983cd0cf2 0x2172008c9a10162 0x2e41e9858106da 0x147c2d382588027) (w 0x15bc0678559084e 0x9e0d2850d041e 0x198c1b180a5088d 0x1c32785d1008f)) (q (w 0xa2008c0110cf2 0x15bc0628203038e 0x1dec327402980e6 0xee438b80ba8163) (w 0x36611c87ec8177 0xc5c1dc80d505d1 0x9a4049877a81c3 0xddc310413983b6)))) (q (q (q (w 0x18c4062820308de 0x38412480ba8307 0x28407e40bb8306 0x3f60a7833101c3) (w 0x3f407182fb01f5 0x8140ed83d30026 0x15d436a856f0a6a 0x4e433d8641114e)) (q (w 0x29410f40138176 0x19e400980bb8c9e 0x4ba07ec0530022 0x12c421b8195130e) (w 0x1040e686290772 0x3f40ed80a5022e 0x44009864f06c6 0x19ea07ec67900a6))) (q (q (w 0x4c32780fd002e 0x198c33c801100a6 0x14c09c80ba8027 0x4c1e686790022) (w 0x152400081368027 0x634428851d0b26 0x17e42cc81ed0312 0x4e4d080128003)) (q (w 0x1040ad840f039d 0xd8c0ed8117014a 0xdcc26f80070c9e 0x12ca00bc053000a) (w 0x3f6052836306f2 0x1c6c03580d50015 0x142d580e3036e 0x1d2c2e74117814a))))))) (q (q (q (q (q (q (w 0xc7418a800b00d6 0x1408b80c3070a 0x3f41c6836303b6 0x5c0ed80070c9e) (w 0x14c00886790026 0xcd433a40118cc6 0x19e400980070c9e 0x464d086630022)) (q (w 0x4e24a894d0c89 0x4e00980a10529 0x5e1d683df1195 0x2054368876d1195) (w 0x4de3fa823c822f 0x4e600889ab00a5 0x1a2c3a680c51321 0x22d4155802a829f))) (q (q (w 0x76c1e58327014a 0x1e040fe814f0cf2 0x9d432783030672 0x14c1da82710f26) (w 0x2642015c1390022 0xf2a0a7c68b0052 0xac38d86791206 0x60e449821c8057)) (q (w 0x1e043c9833904e9 0x19ea0c3c3b504e2 0x60c0fe81870e42 0xac22687491362) (w 0xae09c801100a6 0xb3c10a82530c05 0x13e421d85a50406 0x17340a781fd0d6e)))) (q (q (q (w 0xeb401583cd00e6 0x14ca09cc01100a6 0x47c3a4814f9362 0x4402989470272) (w 0x15bc004802b079a 0x2601583cd00e6 0x240088017022d 0x84c251401780a6)) (q (w 0x1d244478123077e 0x294058402b9326 0xac13480b18126 0xf3402980090022) (w 0x5c1e68025002e 0x44029886b0013 0x15bc265825c802f 0x19d431885590242))) (q (q (w 0x19e40ed87d5099a 0x5c0a6864f014a 0x14c00488ab128e 0x19c26b40178022) (w 0xeb400b86c0804b 0x5e02980090022 0xae38d890301c5 0xd442c183670471)) (q (w 0x3c18183311166 0x16540618919070a 0x15bc07183270ab2 0x19e433d88a7040a) (w 0x2942e8802b075e 0x100400b80070c9e 0x2414c801100a6 0x15bc2f080888013))))) (q (q (q (q (w 0x156424c82050e0e 0x19e4266867b0ab6 0x193c05285d10cea 0x4044a3813700ca) (w 0x5e02980110012 0x1ebc30982050001 0xbcc032864f05f2 0x15042928919033a)) (q (w 0x10041e683df0be2 0x174408880a506e6 0x26e41d7823d1296 0x404032864f002e) (w 0x602980110012 0x4041a988750c01 0x26e41d78001002f 0x602980110012))) (q (q (w 0x1962004c2030761 0x1f5c1574011869e 0x190400882230cce 0x14ec039856f034a) (w 0x1c4c2f885250bf2 0xa431840118002 0x7f42e8868a80a7 0xc0c243849709ee)) (q (w 0x1c4c2f885d50f26 0x45c1dc8052822f 0x1c4c00883b5034a 0x2a008c4570002) (w 0x14e034806b0626 0x148c02c818b01d9 0xdbc2828581125e 0x15743068391017a)))) (q (q (q (w 0x14c15e82c305de 0x1dbc400822b064a 0x7fc0d281db063e 0x77c31083cb0402) (w 0xae40a8406981a6 0x4cc11440bd80a6 0x15642b186c503f6 0x12404880ee822f)) (q (w 0x201c13b822b007e 0x11446f40499002 0x188403480bd0092 0x34c1e581fd03be) (w 0x34c1e582030c62 0xe40fd40458cb2 0x14dc0c5856503ea 0x34c0d286bb01da))) (q (q (w 0x24bc025851c8073 0xe408b80350ade 0x14c15e82ef0c1a 0x69433586210456) (w 0xf2c10081ff03b6 0x2004131876f01a6 0x193c02282630ede 0x34c0cf81df063e)) (q (w 0x433c81db0cb2 0xd633181a50022 0x116c15f83191101 0x21dc318874b0de2) (w 0xe600280c3018a 0xc7c022c09307c9 0x694023864f0072 0x4401a867903b6)))))) (q (q (q (q (q (w 0xd60c7811a8023 0x2bc1e9836d0615 0xfa201cc2cb0a1e 0x19e433a81db00fe) (w 0x198c000801112a2 0x76c0be40118cf6 0x4410286790932 0x113430f40118cc6)) (q (w 0x16407d40478c5e 0x25c04a81e10a3e 0x4a428e8191091e 0xeb43f988ca8093) (w 0x1743eb86a90186 0x1ee4327404b889a 0x234431588ff0476 0x1d8c435838d0dde))) (q (q (w 0x180c025862905d6 0x1884025c44d0246 0x180a029c5f90a76 0x79c02940698246) (w 0x14e10181fd0022 0x17e429d804b029d 0x440fe820300a6 0x1cc2b781990cf2)) (q (w 0x31c3b1404b8cf2 0x402580538e26 0x1a2025c67b0022 0x90a03fc6b701d2) (w 0x63c03440918876 0x69c2a840698c66 0x2ac0af8033001a 0x14ec004853d0f16)))) (q (q (q (w 0x262a1852b0bf2 0x79c31080b70c61 0x62c02440958406 0x12631183f30c1e) (w 0x13ea04bc3f30c15 0x23c424b83ed0122 0x1240748097083a 0x17342b786310786)) (q (w 0x17e429d80730bc2 0x8040ff820303fa 0x1fa024c0950fc6 0x80c04a8049016e) (w 0x49400480688093 0x1a2c0f38621016e 0x12c33c80110092 0x12c4a8867b0002))) (q (q (w 0xa1402740098002 0x17b40a281e309ce 0x1cc163868b0bde 0x19e4102849908ae) (w 0x76c39740498012 0x1c4c17583ed071a 0x19e424c82050092 0x4600480110002)) (q (w 0x12633c82050225 0x400889510012 0x13e408484f68013 0x37407b864c8023) (w 0x6641dc826903e2 0x15bc061872503b6 0x5fc16e404b80e6 0x3ac1a582010462))))) (q (q (q (q (w 0x249c181858d0a3a 0x28c0f181e5070a 0x20ec0aa838d0502 0x193c1b1869d0966) (w 0x15bc061804b027a 0x17e42cc80730b5a 0x116c316404b88ae 0xeb40b7404f8c22)) (q (w 0x1fe052826880d3 0x193c03488cb0e12 0x12c0278317062a 0x31406180090002) (w 0x3741d983d88097 0x29441d4069862e 0x1a432783210123 0x193a034c0c307c6))) (q (q (w 0xe1406e83030136 0x19a422683af0c4e 0x314025863700d2 0x30c33c85f90b32) (w 0x12e000800910c2 0x18cc05787f10c51 0x37422d887f071a 0x1a603985ad062e)) (q (w 0x1a432783630121 0x21840618679018a 0x2ea034c04b0012 0x314034804f062e) (w 0x2443080c30cf2 0x70c01f8020809f 0x1cdc053800b023a 0x184c18b80dd0ef6)))) (q (q (q (w 0x1f419086770f62 0x19fc33983e305a2 0xacc07b803a8043 0x9b4418822a807f) (w 0x189c08f803f0c92 0xc54131864f0136 0xe141c380dd0606 0x18dc0108669075e)) (q (w 0x1664025804f0ce6 0x31433c80730bf2 0x24000886106e6 0x7f400840218186) (w 0x54411d87ac8023 0xfe1fe87cd0e96 0x17c0c681890a4d 0x24bc0f9404b8946))) (q (q (w 0x19142a180e900b2 0x187c091860a809f 0x227c44b40698cc2 0x17241ac88cb0456) (w 0x1ad40cc818503fa 0xff43e680730ade 0x2463228093009a 0x24404ac5ab0c9d)) (q (w 0x400485f90a76 0x24401f80948123 0x2400085f90a76 0x25e054865a8123) (w 0x25c01c808d0cad 0xe603985cd0b5a 0x1f8c1b6836f02c5 0x264c168827b08a2)))))))) (q (q (q (q (q (q (q (w 0xe4321863f0c76 0x94c30740398c8a 0x343eb804b0cca 0x19142fc853b01f6) (w 0x190c008863e811b 0x15bc0268199011a 0x25403985e10b9a 0x401c85f90a76)) (q (w 0x8433c80910012 0xa2408e80808023 0x187c0fe828b051a 0x66417184090c5e) (w 0x15bc30580290132 0xdbc2bd403980e6 0xe437c82d106da 0xd64115822d04f2))) (q (q (w 0x15c2f885c110b6 0x19d4039807d0126 0x24400483fd0f9a 0x3ec32280110cf2) (w 0x8400085f90a76 0x17e429d8021012a 0x26402780688073 0x17e429d80fb0c8a)) (q (w 0x16bc01985fe80d3 0x1a3404e804f0392 0x24c14c8359045a 0x14ec07d8675001a) (w 0x17c42e086450bf2 0xe404a867500d2 0x24400885f90a76 0x19ec33c80210002)))) (q (q (q (w 0x14ec09e80948023 0x2400880210bf2 0x17a435740118002 0xe613188d68043) (w 0x8617588a10041 0x1812027c393079d 0x190c18a838b05e6 0xebc226811f070a)) (q (w 0x42034c6290c2e 0xc9c32740118092 0x4401f87128093 0x6ba01fc0010012) (w 0x1964052836303b6 0x2401f864f0cc6 0xfe008800100a6 0xfc008800112a1))) (q (q (w 0xa4201fc67b0cf2 0x1c4c008407d8186 0xc0c09340818002 0x12c433684d10352) (w 0xe3431885e701aa 0xd8c07e8041081e 0x2140ed864f014a 0x21ac331404187fa)) (q (w 0x1445b815b0082 0xfc00086790102 0x400889510012 0xf242b8403f8cf6) (w 0x19e432c8663114e 0x10601f82050012 0x8402b81db0e31 0x20402086790cb2))))) (q (q (q (q (w 0x2544000803f09be 0x38a020c0110002 0xd8c052807d80fa 0x21445381db0c9e) (w 0x433c83fd0cc6 0x24020803f040a 0x15c04280488103 0xff433c87130042)) (q (w 0x4400480010102 0x10401f820509be 0x26000801112a2 0x27c12780a30061) (w 0x162429d85fd046a 0x462fc85a30b32 0x1972010c9a10011 0xe92018c671049e))) (q (q (w 0xd7c350824f040a 0x252c4af803106ce 0x3cc47f80df0cde 0x454083864f0202) (w 0x17e42cc80730bda 0x3d403a403180ca 0x27c2fe82f1065a 0x191c11a87b9049e)) (q (w 0x14ec32786710cba 0x1942fc85a30b32 0x106000866a807f 0x23c41b3835f0361) (w 0x48c32f84990d4e 0xfe43c1861b0cb6 0x43432780410022 0x1cc2f685e10b9a)))) (q (q (q (w 0x84018803f00ca 0x682008c0010012 0xe5c20e85e30ada 0x190c3b086490e8e) (w 0x21c09183070f72 0x24d417c863b0c7e 0x193c018803f0022 0x1cc2f0856f0042)) (q (w 0x2403285f10baa 0x10f403d40118002 0x126427386a70882 0x10744af8031840a) (w 0x1e0c30d865b0246 0x1a844d180d307f2 0x45408681110c9e 0x17b42f085cd0042))) (q (q (w 0x24032800100e6 0x189201fc0110532 0x2472024c14b06a6 0x41c36c862f118a) (w 0x1ee41c685dc80eb 0x197a03dc0650c9e 0x196c091841d0062 0x1ec1fc87830c36)) (q (w 0xa6401f804900ea 0x17342f085ed0022 0x4032864f00e6 0x2408a810d0222) (w 0x115402340118042 0x434083810b010e 0x8400880319192 0x163a008c0090002)))))) (q (q (q (q (q (w 0x18402f879f06ce 0x193c1bf82b301ea 0x177c252403f80ca 0xeac1be830504ca) (w 0x17e42d180730bc2 0x1262da85d90b7a 0x1a8c01f85df04fd 0x16642c485bd0092)) (q (w 0x193c11a85f90b46 0x3c346403f80ca 0xd9c1a380ff0b1e 0x8643d340498692) (w 0x1d634f850909c2 0x1ee0f184a10111 0x3d4051808b07b9 0x17e42c4879f04ce))) (q (q (w 0x193c18485f10b82 0x4044a5408180ca 0x1be401f83fa810f 0x1074043864911da) (w 0x26e4032864f03de 0x7ba01fc5f10b82 0x226004802105fa 0x2b413380490101)) (q (w 0x1cc2e680650c9e 0x17c42e0841d0a76 0x17e42d1837d0756 0xbe446280e68093) (w 0x17e429d89b90092 0x19e406982fd007e 0x19400880210082 0x12604480010012)))) (q (q (q (w 0xd9c102807b08d1 0x1241cc839700ea 0x17842e6856f0c9e 0xbf401f80730bda) (w 0x224008802101a6 0x2403280410cf2 0x21c33d40118002 0xfe00480211372)) (q (w 0x127c11883670b95 0x119c27084408093 0xe5c03a836705b6 0x44432780490732) (w 0x1cc2f085cd022a 0x19d420e829900ca 0x19e417e8011007e 0x5dc00480410042))) (q (q (w 0x8400489b9021a 0x2400080210062 0x43c3ee83828023 0xc61d783510606) (w 0x3d41ee82c3021d 0x193c08082350062 0x17e42cc858900ca 0x41c31880410c82)) (q (w 0x5c00880090042 0x41c0108631075e 0x254200bc0110012 0x198c31883af047a) (w 0x41c08a8011002e 0xb92004c0090002 0x1c40774011884a 0x176c10880c301b6))))) (q (q (q (q (w 0x24c0e083410c8a 0x1ce41ab897f0f7a 0x1f3c17a85f90a76 0x1e7411540178012) (w 0x2334106812e8043 0x2674222828f0292 0x228c40680210826 0x1e62018c0090043)) (q (w 0xfe212824b020a 0xc4008817b0f31 0x2445588a3007e 0xc60cb87988023) (w 0x106018879d05e9 0x5c00480310021 0x22ac00880410436 0x109438840118012))) (q (q (w 0x10608c8172802f 0x41412d40498012 0x193c052801a80cb 0xb0c331801700ca) (w 0x6e00480110092 0xc600d80310011 0x6c01887b505e9 0x11b2008c0090022)) (q (w 0x6e03985cd0996 0x1f8a018c6750836 0xc426e81d30996 0x24008875f0cea) (w 0x185c1c6803c8063 0x263a01ec0930c52 0x3402540498022 0x1c610a80658f52)))) (q (q (q (w 0x1d631e86550cca 0xe9a024c0110092 0x3dc03dc5a904fa 0x14a410a8013065a) (w 0x57406780d30d4a 0x3ec030804a8027 0x137c00985f90a76 0x20600880490cea)) (q (w 0x1b74294803d0c89 0x18ec06f8029105e 0xc601880490102 0xc431e80710ca9) (w 0x982018c0110cea 0x17e429d85ab0026 0xf6160863a8027 0x193c01e801300e9))) (q (q (w 0x100426f80490062 0x63411040138022 0x19fc10286dc8063 0x194322403d84c2) (w 0x1b72024c65f12be 0x28440e406581a6 0x854345818d0312 0x12410286dd0946)) (q (w 0x192410280648093 0x4c01e80490c76 0x1e4364403d8022 0x852024c0d10c9e) (w 0x18ec32d80d10c96 0x9aa024c6630092 0x6d433f406584aa 0x15ac32080d30596))))))) (q (q (q (q (q (q (w 0xc60eb803080e3 0x19ea03ac06101c1 0x19640248071109a 0x198c0048011007a) (w 0xf632581468023 0x27428f82010aa5 0x190405985f30eb2 0x34c37587a9001a)) (q (w 0x150c29585f90a76 0x13c33d400d8cb2 0x34c1fe804d0636 0x14ec289834c8093) (w 0x1f1436485f9071a 0x24fa024c0490c9e 0x7541de88fb1246 0x186c0e981c703ae))) (q (q (w 0x197c10281530f8e 0x1d4039856f01a2 0x13631d85f90a76 0x18ec026803d0c9d) (w 0x12432c403d8092 0x360088009001a 0x1f1c09780830cd1 0x4740f981eb03d2)) (q (w 0x12c304892f0cca 0x28402e805f0c5a 0x1ea4014856f0126 0x219c03985430dd6) (w 0x3431e86550446 0x12fc1ab400d8012 0x22ac01f40118f7a 0x1360e9897e8093)))) (q (q (q (w 0x2e405183310365 0xf82027c67f017e 0x6b40fb405d844a 0x1e1c29b88510aca) (w 0x17e3bf80f901c6 0xffa010c8ab0041 0x25fc1ea801103a6 0x2402480090042)) (q (w 0x137435888dc8043 0xbd4288822a8093 0x74c34581fd02ea 0x1260cb841f0092) (w 0x12414980cd0c19 0x69405280e48093 0x17c429285f90a76 0x84024864f0526))) (q (q (w 0x19ea010c009001a 0x86010804985aa 0x1d4025833101f5 0x1ea038c5f90a76) (w 0x2bc0258071065a 0xa403985ad0a1e 0x19d42fc853b00ea 0x8432084df06e6)) (q (w 0x1c60248021801a 0x210421c80c91335 0xc5c212844f0046 0x932011c05d0286) (w 0x14ec03a86750096 0x8c32083170bf2 0x1760048071001a 0x4140e9816b081d))))) (q (q (q (q (w 0x5c052854312fe 0x174327800900e2 0x184025804e80eb 0x16b40528645092a) (w 0x1efc210404b80e6 0x190c13482c70a0e 0x16640a1804b0c92 0x29403985f90b5a)) (q (w 0x3402e864f00ea 0x2062025c00900e2 0xcc2a8404f8282 0x17cc36e80fb02c2) (w 0x742019c0a1013a 0x69426680cb009e 0x24c052822e809f 0x54128822a80bb))) (q (q (w 0x160c1368303062a 0x30c1988387070a 0x12ac26d40158532 0x16e401c860c80c3) (w 0xa64318802f0736 0x404369402f8cb2 0x2bc3bc80628073 0xc290852f1242)) (q (w 0x18e18c82168007 0x1d638584890919 0xf6c1f6842f05ed 0x212426d407b85d6) (w 0x252c4dc40818856 0x249c01940878202 0x59c0ff80a10a3a 0x1acc36d87e304d2)))) (q (q (q (w 0x1b7c38a40338a86 0x17b402a408990b2 0x2612045c5630ade 0x29401d408d80c2) (w 0xcdc41240918ce6 0x1cc2b7862703b2 0x87437b87c8812b 0x26605286b8812f)) (q (w 0xee014803b008d 0x1584345813f0fc5 0xcaa023c1a50a86 0x20426e409b8062) (w 0x2761c985028103 0x27e4bf842d1301 0x1962c280650b01 0x72047c227011d))) (q (q (w 0xd5200ec86f048a 0x1d42050c08f0ed6 0x124050822504da 0x244a8801d0dda) (w 0x74c3e4401d800a 0x2862a1856111ea 0x1372035c06b047d 0x15c0e982bf115a)) (q (w 0x1ac32788530f92 0x11f4047822b0142 0x25442a185610d66 0x69400e864f0012) (w 0x744a88048803b 0x25440388662803b 0x34c137401d803a 0x15bc01880330cb2)))))) (q (q (q (q (q (w 0x19d4331895100e6 0x24ca00ec9a1003a 0xc600e80090aae 0x18c426588c51361) (w 0x190401484a3042a 0xc401484fc80af 0x2544024801d12a2 0x254402b86748063)) (q (w 0x72018c01d0062 0x13a00ec03100de 0x214c2d580cf001e 0x1a42007c259014a) (w 0x18c06b403184c6 0xa4381861d0c5a 0x1c0ec801300e2 0x1004023880d0276))) (q (q (w 0x4e00e80011156 0x4c007c00f0c9d 0x10042a185610d66 0x6c35b4013803a) (w 0x146c1818751082e 0x20f416184970836 0x13741f88123023e 0x1bbc11583ed09b6)) (q (w 0x694455880d0c42 0x1584359800f1306 0x400981d90a86 0x74200804703a6) (w 0x6000801c801f 0x26a009c0070799 0x7fc10085d30ade 0x1f2404b855b0ab2)))) (q (q (q (w 0xc4306401b834a 0x196418381570776 0x130c1e684df08fa 0x4009864f014a) (w 0x74c040800f003a 0x130c26f84010036 0x7400080130c9e 0x198a000c675001e)) (q (w 0x4007c115010e 0x72a00dc0490003 0x166c2db80270842 0x2c095806d00ee) (w 0x25c0eb81d50cc6 0x1882005c1a5040a 0x1433a800b06a6 0x26404486310cb2))) (q (q (w 0x4c0b6864f014a 0x7420088ab048e 0x694000867b079a 0x164d080018036) (w 0x604088892b0c25 0x1bc002400b8202 0x6ec09640018002 0x16000870b00ea)) (q (w 0x1dd4279828b0d21 0x6e033873d100e 0x141fe805d04d1 0xea403c8034803b) (w 0xff44b1801b0c1a 0x12a00dc001000a 0xea400e4027879a 0x117c02f401d8002))))) (q (q (q (q (w 0x5a42b783a10a1a 0x193c05285ab0a6a 0x18c40628203000e 0xff4013801b003a) (w 0x19d43318009000a 0xc541a1401b9342 0x7601284ab0766 0x193a012c01b0cf5)) (q (w 0x19241b980850122 0x4d4119840c804f 0x68c21f84610cd6 0x624199839d0a9e) (w 0x17042a1852b0a0e 0x75410282c70be2 0x1cc2b787c703ae 0x19ac0e289408063))) (q (q (w 0x214401b84610b7e 0x150c29580310666 0x81416385f10b82 0x1cc2b787c703aa) (w 0x44a880250cea 0x1902018c0090986 0x1834352801d00ca 0x118c4cb86310c42)) (q (w 0xe8c1ce8393073e 0x141c42a833310a2 0x17e42c482c70986 0x1a2c0ea8675040a) (w 0x2400d800102a6 0xd601282050062 0x1834429805b0005 0x33c00e85350daa)))) (q (q (q (w 0xac2b785750196 0xf3410287c701c6 0x4c32780a50036 0x240188025006a) (w 0x66c01640038002 0x12ac18a86310922 0x7603384d7003a 0x248429a83310b55)) (q (w 0x1a5c2fb856f00b6 0x74265860d106e 0xd7400181d7087e 0x2941e6820506c2) (w 0x9401a80130c9e 0xb600080090062 0xde102807d0f8d 0x1a5c12b832f091d))) (q (q (w 0x81400e84cb0c1a 0xb40ea8002803b 0x2941e6801d06c2 0x9401a80130c9e) (w 0xe00080090062 0x265c29a84590e9d 0xda00ec20505a6 0xc1b2862103b2)) (q (w 0x193c00d80a5003a 0xc401280350026 0xe4d086630cea 0xff2009c3151265) (w 0x4004800504e6 0xd3432740058006 0xe3418883af00aa 0xd4c08f83f507e2))))))))) (q (q (q (q (q (q (w 0xc00080290c62 0x1cc2f6856f0012 0x6e00285430d66 0x6c04a81530c41) (w 0x1db4499401b800a 0x74c29b8061005e 0xd4c318802b0a7a 0x25441e680190cf6)) (q (w 0x164c1b480d8803b 0x165419880150b06 0x15bc065805b0cb2 0x20942378697106a) (w 0x1884265860d03b2 0x81439183cd11f2 0x4c1c240158cf6 0x188c19f846f0186))) (q (q (w 0x644318209002a 0x29400e867b040a 0x25441e680070c9e 0xc00280090036) (w 0x258401540138002 0x193c052801d0026 0x6c1e68951000e 0x2400280030002)) (q (w 0x403780028003 0x1d40dc85468003 0xcc33140038e16 0x158444d80470266) (w 0x128c00f40058a86 0x14ac33182370042 0x400480050a86 0xe00483fd0006)))) (q (q (q (w 0x12d444d81d309b1 0x1eec20a812f0262 0x5c21280831156 0x42a185610006) (w 0xd6c00040038012 0x1ef2001c0030012 0x22ac439812f096a 0x400484250106)) (q (w 0x400184250e22 0xf043b340038012 0x7f40c2863110ca 0x434587e30bf6) (w 0x24039856f0006 0x4942268978800b 0x150c29582370c42 0x14001800103b2))) (q (q (w 0x16001800100a6 0x12b438581bd00e9 0x2400083fd000a 0x27c0b840038006) (w 0x40418003084a 0x124001c00f0012 0x193c1f28658800b 0x24c05285630e2a)) (q (w 0x1c4c3e387210ade 0x3e0d280030cf6 0x9640e880450c9d 0x15bc06985590cb2) (w 0x8143898837041e 0x16444c4013834a 0x8dc0608569019e 0x17d44018484802b))))) (q (q (q (q (w 0x20dc009856f080e 0x694335860d002a 0x4021800f03a6 0x1c4c001867b0012) (w 0x4e4d0800f800a 0x1c5449584a9136d 0x4c000800b0702 0x40400185430a56)) (q (w 0x152002c1a5000a 0x15bc2f683ed071a 0x3a005c7150ac6 0x4c00287130072) (w 0x64c22440058002 0x1d2c007c3bd025e 0x22c4042888b007a 0x9a40c2864f0126))) (q (q (w 0x141fe87e300fe 0x3a009c0030002 0x18404682e10232 0xf2007c0050002) (w 0x4c0e9800f004e 0xff40018669012a 0x3e0008009000a 0x11e421d880309cd)) (q (w 0x17b4009c08d05c2 0x11e200ac1d300e6 0xe1c115828b050e 0x15426e838d085e) (w 0xff400a800d0ee2 0x61400280010bda 0x71c06181d3058e 0x1cc2b787c7040a)))) (q (q (q (w 0x18da006c009001e 0x193a007c095089a 0x2c404280690076 0xa400283fd0002) (w 0x71c06980c302a6 0x1cc2b787c7040a 0x54081862a802b 0x6140e980d30026)) (q (w 0x54c16387c7038e 0x4014800f040a 0x1cc2f6856f000a 0x3600680090006) (w 0x3e3a5872d10ad 0x32009c9a10019 0x3a006c01300de 0xc0008085040e))) (q (q (w 0x34389800507fa 0x1641f5400f8012 0x5640af818b0a9e 0x1c54069819d03f2) (w 0x3c32c89970116 0x19ec10284570c1a 0x2402180050006 0x3e000800d0e26)) (q (w 0xfb40c982a70891 0x46431083bd025e 0x34c005846f0336 0x198c175807b0cb2) (w 0x19ec1028713001e 0x24000800d0006 0x1b4c3314005800a 0x10c0028101134a)))))) (q (q (q (w 0x16000800d0e26 0xf5425b80b50021 0x10940b2897f1176 0x22ac3e783f1020a) (w 0x1cac4ca81788017 0x4143b48341118e 0x14ec2d580c30f7a 0x228c09882590abe)) (q (w 0x1c32784251156 0xc00280090f9e 0x13404b400d8002 0xc006871b034a) (w 0x400480070c9e 0x10d40204007800a 0x140008009000e 0xd0408e80f0800f))) (q (q (w 0x6fc3b4895b00a2 0x36212809f0f7a 0x18c00687390fa1 0x22ac0b6821b0c42) (w 0x19ec00080050012 0x104c3c9400d8006 0xfc3de81050916 0x19641c6800d0046)) (q (w 0x19ec331809d0a06 0x140018001000e 0x1caa003c9a10012 0x1c005883f020a) (w 0xc0028009084a 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h53 h59 h61 h95 h108 h117
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u87 := (R (R (R Z4029 u23 23) u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u96 := (R u127 (R u95 (R u87 Z1588 87) 95) 127)
  have u93 := (R u127 (R u95 (R u87 Z1594 87) 95) 127)
  have u91 := (R u127 (R u95 (R u87 Z1597 87) 95) 127)
  have u79 := (R u127 (R u95 (R u87 Z1599 87) 95) 127)
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u27 := (R (R (R Z4045 u53 53) u91 91) u117 117)
  have u29 := (R (R (R Z4060 u53 53) u93 93) u117 117)
  have u32 := (R (R (R Z4074 u53 53) u96 96) u117 117)
  have good : Claims4 f s2334977 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u32 (R u29 Z1502 29) 32),Z2594,Z3895⟩,⟨(R u65 Z437 65),(R u34 Z1916 34),Z2922,Z4167⟩,⟨Z777,Z2063,(R u63 Z3265 63),Z777⟩,⟨(R u95 (R u87 Z1172 87) 95),Z2307,Z3641,(R u95 (R u87 Z1172 87) 95)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 (R Z1631 u31 31) 32),Z2665,(R (R Z3935 u53 53) u117 117)⟩,⟨(R u27 (R u15 Z529 15) 27),Z1965,Z2978,(R u27 (R u15 Z529 15) 27)⟩,⟨Z818,(R Z2114 u97 97),Z3327,Z818⟩,⟨(R u29 Z1242 29),Z2344,Z3737,(R u29 Z1242 29)⟩⟩,⟨⟨(R u65 Z231 65),Z1780,(R (R Z2776 u50 50) u53 53),(R (R Z4109 u53 53) u117 117)⟩,⟨(R Z617 u108 108),(R (R Z2010 u111 111) u119 119),(R Z3017 u114 114),(R Z617 u108 108)⟩,⟨(R u18 Z972 18),(R u98 Z2163 98),Z3489,(R u18 Z972 18)⟩,⟨(R u82 Z1329 82),Z2370,Z3787,(R u82 Z1329 82)⟩⟩,⟨⟨(R u15 Z318 15),(R Z1850 u108 108),Z2872,Z4135⟩,⟨Z671,Z2040,Z3194,Z671⟩,⟨(R u18 Z1081 18),Z2228,Z3579,(R u18 Z1081 18)⟩,⟨(R u32 Z1406 32),(R u63 (R u15 Z2402 15) 63),Z3858,(R u32 Z1406 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1513 32),(R Z2615 u59 59),Z3909⟩,⟨(R u65 Z450 65),(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61),(R u65 Z450 65)⟩,⟨(R u15 Z781 15),Z2077,(R u63 Z3269 63),(R u15 Z781 15)⟩,⟨(R u32 Z1197 32),(R Z2327 u125 125),Z3686,(R u32 Z1197 32)⟩⟩,⟨⟨(R Z188 u66 66),(R u98 Z1739 98),Z2680,Z3949⟩,⟨Z547,Z1974,Z2992,Z547⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2122 34),Z3337,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),Z2356,Z3749,(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R u65 Z238 65),Z1792,Z2795,Z4113⟩,⟨(R u29 Z628 29),Z2016,Z3087,(R u29 Z628 29)⟩,⟨(R u82 Z997 82),Z2174,Z3498,(R u82 Z997 82)⟩,⟨(R u27 Z1355 27),Z2376,Z3817,(R u27 Z1355 27)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z1875 u33 33) u53 53),Z2881,Z4140⟩,⟨Z719,Z2044,(R Z3200 u61 61),Z719⟩,⟨(R u18 Z1088 18),Z2232,Z3595,(R u18 Z1088 18)⟩,⟨Z1436,Z2460,Z3866,Z1436⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1548 u93 93) u96 96),Z2630,Z3916⟩,⟨Z498,(R u98 Z1943 98),(R (R Z2961 u123 123) u125 125),Z498⟩,⟨(R u32 (R u15 Z785 15) 32),Z2093,(R u63 (R u32 Z3273 32) 63),(R u32 (R u15 Z785 15) 32)⟩,⟨(R Z1205 u23 23),Z2331,Z3704,(R Z1205 u23 23)⟩⟩,⟨⟨(R u1 Z205 1),Z1754,Z2691,(R (R Z3956 u53 53) u117 117)⟩,⟨(R (R Z564 u79 79) u91 91),Z1983,Z2998,(R (R Z564 u79 79) u91 91)⟩,⟨Z917,(R u34 Z2132 34),Z3452,Z917⟩,⟨(R u18 Z1299 18),Z2361,Z3760,(R u18 Z1299 18)⟩⟩,⟨⟨Z287,Z1799,(R u63 Z2811 63),Z4120⟩,⟨(R u15 Z633 15),Z2025,(R Z3094 u59 59),(R u15 Z633 15)⟩,⟨(R u82 Z1009 82),(R Z2196 u59 59),Z3521,(R u82 Z1009 82)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R u63 Z2388 63),Z3833,(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩,⟨⟨Z394,Z1893,Z2898,Z4156⟩,⟨Z723,Z2051,Z3223,Z723⟩,⟨(R u82 Z1113 82),Z2242,Z3615,(R u82 Z1113 82)⟩,⟨(R u29 Z1453 29),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3875,(R u29 Z1453 29)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u32 Z1623 32),(R (R Z2646 u119 119) u123 123),Z3929⟩,⟨(R u27 (R u15 Z518 15) 27),Z1958,Z2966,(R u27 (R u15 Z518 15) 27)⟩,⟨(R u32 Z793 32),Z2103,Z3319,(R u32 Z793 32)⟩,⟨Z1224,Z2337,Z3722,Z1224⟩⟩,⟨⟨(R u1 Z213 1),(R Z1769 u33 33),(R Z2699 u114 114),Z4103⟩,⟨Z608,Z1997,Z3010,Z608⟩,⟨(R u87 Z950 87),(R u98 Z2151 98),Z3463,(R u87 Z950 87)⟩,⟨(R u82 Z1316 82),Z2365,Z3765,(R u82 Z1316 82)⟩⟩,⟨⟨(R u15 Z302 15),(R u34 Z1811 34),Z2863,(R (R Z4128 u53 53) u117 117)⟩,⟨(R (R Z665 u79 79) u93 93),Z2031,(R (R Z3119 u123 123) u128 128),(R (R Z665 u79 79) u93 93)⟩,⟨(R (R (R Z1046 u17 17) u23 23) u53 53),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3572,(R (R (R Z1046 u17 17) u23 23) u53 53)⟩,⟨(R u32 (R u27 Z1400 27) 32),(R u63 Z2396 63),Z3847,(R u32 (R u27 Z1400 27) 32)⟩⟩,⟨⟨(R u1 Z408 1),Z1905,(R (R Z2909 u119 119) u128 128),(R (R Z4160 u53 53) u117 117)⟩,⟨(R (R u15 Z747 15) u31 31),Z2055,(R (R Z3227 u125 125) u128 128),(R (R u15 Z747 15) u31 31)⟩,⟨(R u82 Z1121 82),(R Z2297 u61 61),Z3620,(R u82 Z1121 82)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3883,(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 (R u29 Z1503 29) 32),Z2598,Z3896⟩,⟨(R u65 Z443 65),(R u34 Z1918 34),(R (R Z2933 u59 59) u61 61),(R u65 Z443 65)⟩,⟨(R u15 Z778 15),Z2064,(R u63 Z3266 63),(R u15 Z778 15)⟩,⟨(R (R u87 Z1178 87) u119 119),(R (R Z2323 u111 111) u125 125),Z3651,(R (R u87 Z1178 87) u119 119)⟩⟩,⟨⟨(R u65 Z129 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2670 u50 50),Z3936⟩,⟨(R u15 Z530 15),Z1968,(R Z2989 u50 50),(R u15 Z530 15)⟩,⟨Z821,(R Z2115 u97 97),Z3328,Z821⟩,⟨(R u29 (R u27 Z1247 27) 29),Z2345,Z3739,(R u29 (R u27 Z1247 27) 29)⟩⟩,⟨⟨(R u65 Z232 65),Z1789,(R (R Z2778 u50 50) u53 53),Z4110⟩,⟨Z618,Z2011,Z3071,Z618⟩,⟨(R u18 Z974 18),(R Z2166 u108 108),Z3491,(R u18 Z974 18)⟩,⟨(R u82 Z1332 82),Z2371,Z3799,(R u82 Z1332 82)⟩⟩,⟨⟨(R Z323 u23 23),Z1852,Z2875,(R (R Z4136 u53 53) u117 117)⟩,⟨Z694,Z2041,Z3196,Z694⟩,⟨(R u18 Z1082 18),Z2229,Z3589,(R u18 Z1082 18)⟩,⟨(R u32 Z1407 32),Z2435,Z3860,(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1545,(R Z2616 u59 59),Z3912⟩,⟨(R u65 Z452 65),(R u98 Z1937 98),Z2946,(R u65 Z452 65)⟩,⟨(R u15 Z782 15),(R Z2086 u33 33),(R u63 Z3270 63),(R u15 Z782 15)⟩,⟨(R u32 Z1199 32),(R (R Z2328 u111 111) u125 125),Z3688,(R u32 Z1199 32)⟩⟩,⟨⟨(R Z190 u66 66),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2681,Z3951⟩,⟨(R (R Z559 u79 79) u91 91),Z1977,Z2994,(R (R Z559 u79 79) u91 91)⟩,⟨(R u82 Z906 82),(R u34 Z2125 34),Z3339,(R u82 Z906 82)⟩,⟨Z1288,Z2357,Z3756,Z1288⟩⟩,⟨⟨(R u65 Z239 65),(R Z1794 u97 97),Z2799,Z4114⟩,⟨(R u29 (R u15 Z630 15) 29),Z2019,Z3091,(R u29 (R u15 Z630 15) 29)⟩,⟨(R u82 Z998 82),(R Z2191 u59 59),Z3500,(R u82 Z998 82)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z2377,Z3823,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z1877 u33 33) u53 53),Z2883,(R (R Z4153 u53 53) u117 117)⟩,⟨Z720,Z2045,(R Z3201 u61 61),Z720⟩,⟨(R u18 Z1089 18),Z2233,Z3596,(R u18 Z1089 18)⟩,⟨Z1440,Z2476,Z3868,Z1440⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1617 32),(R (R Z2641 u119 119) u123 123),Z3917⟩,⟨Z512,(R u98 Z1948 98),(R Z2962 u123 123),Z512⟩,⟨(R u15 Z786 15),Z2094,(R u63 (R u32 Z3274 32) 63),(R u15 Z786 15)⟩,⟨(R u87 Z1212 87),Z2332,Z3706,(R u87 Z1212 87)⟩⟩,⟨⟨(R u1 Z206 1),Z1756,Z2692,Z3957⟩,⟨Z593,Z1984,Z3003,Z593⟩,⟨(R u27 Z926 27),(R u34 Z2134 34),Z3456,(R u27 Z926 27)⟩,⟨(R u18 Z1302 18),Z2362,Z3762,(R u18 Z1302 18)⟩⟩,⟨⟨Z288,(R u34 Z1800 34),(R u63 Z2814 63),Z4123⟩,⟨(R u29 (R u15 Z634 15) 29),Z2026,(R Z3096 u59 59),(R u29 (R u15 Z634 15) 29)⟩,⟨(R u82 Z1011 82),Z2211,Z3524,(R u82 Z1011 82)⟩,⟨Z1394,(R u63 Z2390 63),Z3835,Z1394⟩⟩,⟨⟨Z396,(R (R Z1899 u97 97) u117 117),Z2901,Z4157⟩,⟨(R u15 Z725 15),Z2052,(R (R Z3224 u125 125) u128 128),(R u15 Z725 15)⟩,⟨(R u82 Z1115 82),Z2276,Z3616,(R u82 Z1115 82)⟩,⟨(R (R u29 Z1468 29) u31 31),(R (R Z2485 u111 111) u128 128),Z3880,(R (R u29 Z1468 29) u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u32 (R Z1628 u31 31) 32),Z2647,Z3930⟩,⟨(R u15 Z519 15),Z1961,Z2968,(R u15 Z519 15)⟩,⟨(R u32 Z797 32),Z2106,Z3320,(R u32 Z797 32)⟩,⟨Z1235,Z2339,Z3724,Z1235⟩⟩,⟨⟨(R u65 Z221 65),Z1777,Z2753,Z4104⟩,⟨(R Z614 u108 108),(R (R Z2005 u111 111) u119 119),(R Z3013 u114 114),(R Z614 u108 108)⟩,⟨(R u87 Z962 87),(R u98 Z2152 98),Z3465,(R u87 Z962 87)⟩,⟨(R u82 Z1319 82),Z2367,Z3771,(R u82 Z1319 82)⟩⟩,⟨⟨(R u15 Z305 15),(R u98 Z1826 98),Z2865,Z4129⟩,⟨(R (R Z667 u79 79) u93 93),Z2033,(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R Z667 u79 79) u93 93)⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R Z2222 u111 111) u123 123),Z3574,(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R u63 (R u15 Z2398 15) 63),Z3848,(R u32 (R u27 Z1401 27) 32)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1906 34),(R (R Z2910 u119 119) u128 128),(R (R Z4161 u53 53) u117 117)⟩,⟨(R (R u15 Z748 15) u31 31),Z2056,(R Z3229 u128 128),(R (R u15 Z748 15) u31 31)⟩,⟨(R u95 (R u87 Z1160 87) 95),(R Z2299 u61 61),Z3632,(R u95 (R u87 Z1160 87) 95)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3884,(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 (R u29 Z1504 29) 32),Z2601,Z3906⟩,⟨(R u65 Z446 65),(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61),(R u65 Z446 65)⟩,⟨(R u15 Z779 15),Z2065,(R u63 Z3267 63),(R u15 Z779 15)⟩,⟨Z1182,(R (R Z2325 u111 111) u125 125),Z3670,Z1182⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1735 98),Z2678,Z3938⟩,⟨(R u27 (R u15 Z531 15) 27),Z1970,(R Z2990 u50 50),(R u27 (R u15 Z531 15) 27)⟩,⟨(R (R Z824 u79 79) u96 96),Z2117,Z3333,(R (R Z824 u79 79) u96 96)⟩,⟨(R u29 (R u27 Z1248 27) 29),Z2351,Z3741,(R u29 (R u27 Z1248 27) 29)⟩⟩,⟨⟨(R u65 Z233 65),Z1790,Z2793,Z4111⟩,⟨(R u29 (R u15 Z621 15) 29),Z2013,Z3085,(R u29 (R u15 Z621 15) 29)⟩,⟨(R u18 Z981 18),Z2170,Z3495,(R u18 Z981 18)⟩,⟨(R u27 Z1343 27),Z2374,Z3810,(R u27 Z1343 27)⟩⟩,⟨⟨Z330,Z1854,Z2878,Z4137⟩,⟨Z695,Z2042,(R Z3198 u61 61),Z695⟩,⟨(R u18 Z1083 18),Z2230,Z3591,(R u18 Z1083 18)⟩,⟨(R u32 Z1412 32),Z2458,Z3861,(R u32 Z1412 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1546,(R Z2619 u59 59),(R (R Z3913 u53 53) u117 117)⟩,⟨Z486,(R u98 Z1938 98),(R (R Z2959 u123 123) u125 125),Z486⟩,⟨(R u32 (R u15 Z783 15) 32),(R Z2089 u33 33),(R u63 (R u32 Z3271 32) 63),(R u32 (R u15 Z783 15) 32)⟩,⟨(R u32 Z1200 32),Z2329,Z3689,(R u32 Z1200 32)⟩⟩,⟨⟨(R u1 Z195 1),Z1746,Z2682,Z3952⟩,⟨(R (R Z561 u79 79) u91 91),Z1979,Z2995,(R (R Z561 u79 79) u91 91)⟩,⟨(R u82 Z910 82),(R u34 Z2128 34),Z3341,(R u82 Z910 82)⟩,⟨(R u18 Z1290 18),Z2358,Z3758,(R u18 Z1290 18)⟩⟩,⟨⟨Z244,(R Z1795 u97 97),(R (R Z2802 u114 114) u117 117),Z4118⟩,⟨(R u15 Z631 15),Z2020,(R Z3092 u59 59),(R u15 Z631 15)⟩,⟨(R u82 Z1000 82),(R Z2193 u59 59),Z3505,(R u82 Z1000 82)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z2380,Z3826,(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩,⟨⟨Z363,Z1880,Z2884,Z4154⟩,⟨Z721,Z2046,Z3220,Z721⟩,⟨(R u18 Z1095 18),Z2235,Z3613,(R u18 Z1095 18)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3873,(R (R Z1441 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1618 32),(R (R Z2642 u119 119) u123 123),Z3918⟩,⟨(R u15 Z513 15),(R u98 Z1949 98),(R (R Z2964 u123 123) u125 125),(R u15 Z513 15)⟩,⟨(R u32 (R u15 Z787 15) 32),Z2096,Z3317,(R u32 (R u15 Z787 15) 32)⟩,⟨(R u87 Z1215 87),Z2333,Z3716,(R u87 Z1215 87)⟩⟩,⟨⟨(R u1 Z207 1),Z1763,(R Z2696 u114 114),Z3959⟩,⟨Z597,Z1985,Z3004,Z597⟩,⟨(R u27 Z937 27),(R u34 Z2137 34),Z3460,(R u27 Z937 27)⟩,⟨(R u18 Z1303 18),Z2363,Z3763,(R u18 Z1303 18)⟩⟩,⟨⟨(R Z299 u66 66),(R u34 Z1801 34),(R u63 Z2823 63),Z4124⟩,⟨Z651,Z2028,Z3112,Z651⟩,⟨(R u82 Z1012 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3525,(R u82 Z1012 82)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R u63 (R u15 Z2392 15) 63),Z3837,(R u32 (R u27 Z1395 27) 32)⟩⟩,⟨⟨Z405,(R (R Z1901 u97 97) u117 117),(R (R Z2906 u119 119) u128 128),(R (R Z4158 u53 53) u117 117)⟩,⟨(R u15 Z729 15),Z2053,(R (R Z3225 u125 125) u128 128),(R u15 Z729 15)⟩,⟨(R u82 Z1119 82),Z2281,Z3618,(R u82 Z1119 82)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3881,(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u32 (R Z1629 u31 31) 32),Z2652,Z3931⟩,⟨(R u27 (R u15 Z524 15) 27),Z1962,Z2969,(R u27 (R u15 Z524 15) 27)⟩,⟨Z814,Z2109,Z3321,Z814⟩,⟨(R u29 (R u27 Z1236 27) 29),Z2341,Z3733,(R u29 (R u27 Z1236 27) 29)⟩⟩,⟨⟨(R u65 Z225 65),Z1778,Z2767,Z4105⟩,⟨(R Z615 u108 108),(R (R Z2008 u111 111) u119 119),(R Z3015 u114 114),(R Z615 u108 108)⟩,⟨(R (R Z967 u81 81) u91 91),(R u98 Z2160 98),Z3467,(R (R Z967 u81 81) u91 91)⟩,⟨(R u82 Z1323 82),Z2368,Z3773,(R u82 Z1323 82)⟩⟩,⟨⟨(R u15 Z309 15),(R u98 Z1828 98),Z2866,Z4131⟩,⟨(R (R Z668 u79 79) u93 93),Z2034,(R (R (R Z3122 u108 108) u123 123) u128 128),(R (R Z668 u79 79) u93 93)⟩,⟨Z1076,Z2224,Z3575,Z1076⟩,⟨(R u27 Z1403 27),(R u63 Z2399 63),Z3849,(R u27 Z1403 27)⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1910 34),Z2912,Z4163⟩,⟨(R (R u15 Z749 15) u31 31),Z2057,(R u63 Z3234 63),(R (R u15 Z749 15) u31 31)⟩,⟨(R u95 (R u87 Z1163 87) 95),(R Z2300 u61 61),Z3635,(R u95 (R u87 Z1163 87) 95)⟩,⟨Z1500,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3885,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u29 Z1510 29),Z2607,Z3908⟩,⟨(R u65 Z447 65),(R u98 Z1932 98),(R (R Z2935 u59 59) u61 61),(R u65 Z447 65)⟩,⟨(R u32 (R u15 Z780 15) 32),Z2076,(R u63 (R u32 Z3268 32) 63),(R u32 (R u15 Z780 15) 32)⟩,⟨(R u32 Z1196 32),(R (R Z2326 u111 111) u125 125),Z3680,(R u32 Z1196 32)⟩⟩,⟨⟨Z172,(R u98 Z1736 98),Z2679,Z3939⟩,⟨Z542,Z1971,(R Z2991 u50 50),Z542⟩,⟨(R (R Z827 u79 79) u96 96),(R u34 Z2119 34),Z3335,(R (R Z827 u79 79) u96 96)⟩,⟨(R u29 Z1254 29),Z2354,Z3745,(R u29 Z1254 29)⟩⟩,⟨⟨(R u65 Z237 65),Z1791,Z2794,Z4112⟩,⟨(R u15 Z622 15),Z2014,Z3086,(R u15 Z622 15)⟩,⟨(R u18 Z983 18),Z2172,Z3496,(R u18 Z983 18)⟩,⟨(R u27 Z1344 27),Z2375,Z3813,(R u27 Z1344 27)⟩⟩,⟨⟨(R u87 Z336 87),Z1867,Z2880,Z4139⟩,⟨Z718,Z2043,(R Z3199 u61 61),Z718⟩,⟨(R u18 Z1087 18),Z2231,Z3593,(R u18 Z1087 18)⟩,⟨(R u32 Z1413 32),Z2459,Z3864,(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1547 u93 93) u96 96),Z2623,Z3914⟩,⟨Z497,(R u98 Z1942 98),(R (R Z2960 u123 123) u125 125),Z497⟩,⟨(R u15 Z784 15),Z2091,(R u63 Z3272 63),(R u15 Z784 15)⟩,⟨(R u32 Z1202 32),Z2330,Z3691,(R u32 Z1202 32)⟩⟩,⟨⟨(R u1 Z200 1),Z1751,Z2690,Z3955⟩,⟨(R (R Z563 u79 79) u91 91),Z1982,Z2997,(R (R Z563 u79 79) u91 91)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2131 34),Z3385,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1297 18),Z2359,Z3759,(R u18 Z1297 18)⟩⟩,⟨⟨Z262,(R Z1796 u97 97),(R (R Z2804 u114 114) u117 117),(R (R Z4119 u53 53) u117 117)⟩,⟨(R u29 (R u15 Z632 15) 29),Z2021,(R Z3093 u59 59),(R u29 (R u15 Z632 15) 29)⟩,⟨(R u82 Z1007 82),(R Z2195 u59 59),Z3517,(R u82 Z1007 82)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),(R u63 Z2385 63),Z3829,(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩,⟨⟨Z384,Z1887,Z2897,Z4155⟩,⟨Z722,Z2047,Z3222,Z722⟩,⟨(R u82 Z1109 82),Z2240,Z3614,(R u82 Z1109 82)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z2483 u108 108) u111 111),Z3874,(R (R Z1442 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1620 32),(R (R Z2645 u119 119) u123 123),Z3928⟩,⟨(R u15 Z517 15),Z1955,Z2965,(R u15 Z517 15)⟩,⟨(R u32 Z791 32),Z2102,Z3318,(R u32 Z791 32)⟩,⟨(R u87 Z1218 87),Z2335,Z3719,(R u87 Z1218 87)⟩⟩,⟨⟨(R u1 Z211 1),Z1764,(R Z2697 u114 114),Z3960⟩,⟨Z599,Z1991,Z3007,Z599⟩,⟨(R (R Z940 u17 17) u23 23),(R u98 Z2148 98),Z3462,(R (R Z940 u17 17) u23 23)⟩,⟨(R u18 Z1306 18),Z2364,Z3764,(R u18 Z1306 18)⟩⟩,⟨⟨Z300,(R u34 Z1810 34),Z2859,Z4127⟩,⟨Z653,Z2029,(R (R (R Z3118 u108 108) u123 123) u128 128),Z653⟩,⟨Z1023,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3546,Z1023⟩,⟨(R u32 (R u27 Z1399 27) 32),(R u63 Z2394 63),Z3841,(R u32 (R u27 Z1399 27) 32)⟩⟩,⟨⟨Z406,(R (R Z1903 u97 97) u117 117),(R (R Z2907 u119 119) u128 128),(R (R Z4159 u53 53) u117 117)⟩,⟨(R u15 Z735 15),Z2054,(R (R Z3226 u125 125) u128 128),(R u15 Z735 15)⟩,⟨(R u82 Z1120 82),Z2285,Z3619,(R u82 Z1120 82)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R Z2487 u108 108) u128 128),Z3882,(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u32 (R Z1630 u31 31) 32),Z2664,Z3934⟩,⟨(R u15 Z525 15),Z1964,Z2977,(R u15 Z525 15)⟩,⟨Z816,(R Z2112 u97 97),Z3325,Z816⟩,⟨(R u27 Z1239 27),Z2343,Z3735,(R u27 Z1239 27)⟩⟩,⟨⟨(R u65 Z227 65),Z1779,Z2768,Z4108⟩,⟨(R Z616 u108 108),(R (R Z2009 u111 111) u119 119),(R Z3016 u114 114),(R Z616 u108 108)⟩,⟨(R u18 Z971 18),(R u98 Z2161 98),Z3488,(R u18 Z971 18)⟩,⟨(R u82 Z1325 82),Z2369,Z3774,(R u82 Z1325 82)⟩⟩,⟨⟨(R u15 Z315 15),(R u98 Z1837 98),Z2869,Z4132⟩,⟨(R (R Z670 u79 79) u93 93),Z2039,Z3177,(R (R Z670 u79 79) u93 93)⟩,⟨(R u18 Z1077 18),Z2226,Z3578,(R u18 Z1077 18)⟩,⟨(R u27 Z1404 27),(R u63 (R u15 Z2401 15) 63),Z3854,(R u27 Z1404 27)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1911 34),Z2921,Z4164⟩,⟨(R (R u15 Z750 15) u31 31),Z2059,(R u63 (R (R (R Z3247 u31 31) u59 59) u61 61) 63),(R (R u15 Z750 15) u31 31)⟩,⟨(R u95 (R u87 Z1166 87) 95),(R Z2302 u61 61),Z3639,(R u95 (R u87 Z1166 87) 95)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3886,(R u32 (R u29 Z1501 29) 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
