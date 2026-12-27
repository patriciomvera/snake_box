import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2568800 : Store4 := (node (node (node (node (node (lf 155655) (lf 62126769446957) (lf 5973401685) (lf 3424615)) (node (lf 3422740499) (lf 12282290327) (lf 127008761233574) (lf 136351656640566)) (node (lf 120407060603027) (lf 11806492703664571351072) (lf 2007157) (lf 120407060603027)) (node (lf 1384489) (lf 5033746447) (lf 3162411) (lf 1384489))) (node (node (lf 13355835527) (lf 32439284441139) (lf 1794139) (lf 3482023)) (node (lf 954862087250813074) (lf 101717107875993) (lf 1080992019110232232) (lf 1572928)) (node (lf 121508719730837) (lf 12027736550504451858438) (lf 13872528070710125199416) (lf 121508719730837)) (node (lf 1400875) (lf 50033618214931) (lf 3424567) (lf 1400875))) (node (node (lf 10403029131) (lf 1089973376486105234) (lf 12839352759550854397980) (lf 3408255)) (node (lf 118209782145171) (lf 1414163272303001642) (lf 1639371844329504812) (lf 1966192)) (node (lf 1318945) (lf 8560262142083443769480) (lf 8657969217) (lf 1318945)) (node (lf 837765199746654346) (lf 1089988771796639890) (lf 3178821) (lf 837765199746654346))) (node (node (lf 122891) (lf 16443220149) (lf 194620672491619) (lf 102265050841116)) (node (lf 6789122479188201341064) (lf 103916399599773) (lf 132506990543024) (lf 6789122479188201341064)) (node (lf 12081004712) (lf 5436448843) (lf 3244315) (lf 12081004712)) (node (lf 26941189349415) (lf 16443416725) (lf 3490135) (lf 26941189349415)))) (node (node (node (lf 1204363) (lf 132503030849705) (lf 8120901705) (lf 3211625)) (node (lf 10403094675) (lf 66524279136309) (lf 66527500754985) (lf 119859250413626)) (node (lf 120409073868947) (lf 12953526449) (lf 1675405039931916340) (lf 120409073868947)) (node (lf 7046832169) (lf 183623408467982) (lf 3408175) (lf 7046832169))) (node (node (lf 10268778631) (lf 63225878470707) (lf 1558296054712582170) (lf 3277173)) (node (lf 3691192343) (lf 136902151184565) (lf 59930564976683) (lf 126458467762266)) (node (lf 8117414157133615939732) (lf 117661167575174) (lf 136905641107641) (lf 8117414157133615939732)) (node (lf 32438747488267) (lf 12470512453668838203410) (lf 3359035) (lf 32438747488267))) (node (node (lf 13624270987) (lf 4094074931) (lf 121510666338460) (lf 3539327)) (node (lf 963870385950048390) (lf 12685107371) (lf 132507057627309) (lf 963870385950048390)) (node (lf 270361) (lf 7181393995) (lf 3195139) (lf 270361)) (node (lf 4094042157) (lf 7852433491) (lf 3211591) (lf 4094042157))) (node (node (lf 11745222795) (lf 31339772796967) (lf 15705358563) (lf 131951865233436)) (node (lf 7969822190145161560200) (lf 851282596235411612) (lf 1666395641519816786) (lf 7969822190145161560200)) (node (lf 30239724199943) (lf 7315628109) (lf 3473695) (lf 30239724199943)) (node (lf 1360113478899417102) (lf 1540279456911474710) (lf 3473755) (lf 1360113478899417102)))) (node (node (node (lf 4764852231) (lf 132504104607917) (lf 136903762043081) (lf 3457387)) (node (lf 12013723795) (lf 66524279136297) (lf 136905372803303) (lf 136351925076026)) (node (lf 981886983818403978) (lf 1679561) (lf 136905641074869) (lf 981886983818403978)) (node (lf 11342766217) (lf 925777) (lf 3178801) (lf 11342766217))) (node (node (lf 110512261243017) (lf 133602945179827) (lf 120960977551514) (lf 3375481)) (node (lf 3691175943) (lf 136902151184537) (lf 1630361895557480490) (lf 128658296356966)) (node (lf 2214813719) (lf 7047159881) (lf 136905573990584) (lf 2214813719)) (node (lf 10994736874783114616842) (lf 133605361361107) (lf 3309885) (lf 10994736874783114616842))) (node (node (lf 7453250302387237781643) (lf 12416622771) (lf 6241853473) (lf 105563317338136)) (node (lf 101715631349911) (lf 1548349) (lf 62129454063665) (lf 101715631349911)) (node (lf 10805813401) (lf 129207314784459) (lf 3326211) (lf 10805813401)) (node (lf 12684992683) (lf 14832804051) (lf 3359055) (lf 12684992683))) (node (node (lf 792721504878035080) (lf 1396146674501828646) (lf 1612345848116297798) (lf 1425454)) (node (lf 6107144219) (lf 1532087) (lf 134706483716307) (lf 6107144219)) (node (lf 100616656707719) (lf 13758980237) (lf 3195173) (lf 100616656707719)) (node (lf 11745452199) (lf 119311441748119) (lf 3318163) (lf 11745452199)))) (node (node (node (lf 10134560903) (lf 16174686377) (lf 136903761928345) (lf 3342701)) (node (lf 14161436819) (lf 66524816023577) (lf 136904835915945) (lf 126456722931776)) (node (lf 103914386186389) (lf 1630279) (lf 2039929) (lf 103914386186389)) (node (lf 12416524425) (lf 16174948553) (lf 3277107) (lf 12416524425))) (node (node (lf 2885804043) (lf 133603213598867) (lf 6241869901) (lf 3219847)) (node (lf 118207768879251) (lf 33539064487979) (lf 1062978719843958954) (lf 131957099724906)) (node (lf 157232310468630) (lf 14564335817) (lf 8658034801) (lf 157232310468630)) (node (lf 129204227498123) (lf 120410953375891) (lf 3473729) (lf 129204227498123))) (node (node (lf 11611119757) (lf 12685090997) (lf 1585337443753263136) (lf 128653061865496)) (node (lf 101715094446217) (lf 11658617006051033448476) (lf 13577380161131920359472) (lf 101715094446217)) (node (lf 160532187676712) (lf 128657491853515) (lf 3514795) (lf 160532187676712)) (node (lf 12684992653) (lf 16443449557) (lf 3162451) (lf 12684992653))) (node (node (lf 936845490254889096) (lf 12416639155) (lf 128108608643271) (lf 119858981978166)) (node (lf 6107127819) (lf 1581121) (lf 134156727894226) (lf 6107127819)) (node (lf 127005875298439) (lf 14832738445) (lf 3326245) (lf 127005875298439)) (node (lf 62125695688749) (lf 972895731106496662) (lf 3539297) (lf 62125695688749))))) (node (node (node (node (lf 141838208024582) (lf 62126769446953) (lf 5973401673) (lf 3457383)) (node (lf 5570224147) (lf 828762948696850582) (lf 1908841) (lf 1490998)) (node (lf 102814874558603) (lf 11806492703664571285536) (lf 66528306159701) (lf 102814874558603)) (node (lf 3288670247) (lf 183623811153990) (lf 3244331) (lf 3288670247))) (node (node (lf 11208417415) (lf 63225610018867) (lf 51133398212635) (lf 3539313)) (node (lf 954862087519248530) (lf 136901614297257) (lf 1117020816129196200) (lf 119861129461846)) (node (lf 121508719730829) (lf 127008023060679) (lf 13872528070710125068344) (lf 121508719730829)) (node (lf 32438747504683) (lf 63227757748243) (lf 3473719) (lf 32438747504683))) (node (node (lf 11476770955) (lf 1089973376620322962) (lf 121510733455517) (lf 3441023)) (node (lf 118209782145159) (lf 1414163272303001626) (lf 132507057873101) (lf 1982578)) (node (lf 2214830105) (lf 1663051) (lf 1056833) (lf 2214830105)) (node (lf 1053937981860438154) (lf 1089990970819895442) (lf 3227973) (lf 1053937981860438154))) (node (node (lf 3154239495) (lf 16443154581) (lf 194621209362531) (lf 105563585773596)) (node (lf 7969714099905612644488) (lf 106115557138589) (lf 132506722107568) (lf 7969714099905612644488)) (node (lf 1368103) (lf 6241755211) (lf 3359007) (lf 1368103)) (node (lf 26941189316623) (lf 1761367) (lf 3539287) (lf 26941189316623)))) (node (node (node (lf 9799024774) (lf 12953460911) (lf 8120901657) (lf 3342697)) (node (lf 12013707411) (lf 35737953558569) (lf 13282160193960348811304) (lf 126456320278586)) (node (lf 120409073868939) (lf 12953526433) (lf 136905641320661) (lf 120409073868939)) (node (lf 7046897705) (lf 1712209) (lf 3440943) (lf 7046897705))) (node (node (lf 92919001325703) (lf 63225610002451) (lf 1558295504352788506) (lf 3309941)) (node (lf 5838675991) (lf 136901614280857) (lf 1630362445917470794) (lf 131956025983066)) (node (lf 8117414157133615939724) (lf 126457260597382) (lf 136904835801273) (lf 8117414157133615939724)) (node (lf 58827831894059) (lf 120410953392339) (lf 3391803) (lf 58827831894059))) (node (node (lf 11476885643) (lf 4094107701) (lf 121510666272924) (lf 85772107743256)) (node (lf 84122774184073) (lf 12550824107) (lf 130307833036972) (lf 84122774184073)) (node (lf 532513) (lf 6107521035) (lf 3227907) (lf 532513)) (node (lf 7315267629) (lf 6241853525) (lf 3162443) (lf 7315267629))) (node (node (lf 95667109314694) (lf 31339772796951) (lf 16242229475) (lf 136349911810076)) (node (lf 1269787) (lf 1581243) (lf 1666395641519816754) (lf 1269787)) (node (lf 56628540203047) (lf 14027432139) (lf 3490079) (lf 56628540203047)) (node (lf 1360113478899384334) (lf 1540279456911376406) (lf 3490139) (lf 1360113478899384334)))) (node (node (node (lf 2617434119) (lf 16174686381) (lf 119311441666201) (lf 3539307)) (node (lf 14161207443) (lf 35737953542169) (lf 132506789404873) (lf 1523770)) (node (lf 981886983751221386) (lf 1745097) (lf 136355885498580) (lf 981886983751221386)) (node (lf 15637749927) (lf 7583965261) (lf 3211569) (lf 15637749927))) (node (node (lf 900812294652502150) (lf 133603213615283) (lf 120410617757850) (lf 3424633)) (node (lf 5838659591) (lf 136901614182553) (lf 129758144512202) (lf 131956831289446)) (node (lf 2214813711) (lf 14027399367) (lf 1121530463204868280) (lf 2214813711)) (node (lf 10994736881380184383498) (lf 120410819158163) (lf 3350935) (lf 10994736881380184383498))) (node (node (lf 10537246859) (lf 12685058227) (lf 5973352481) (lf 117657945423896)) (node (lf 101715094462601) (lf 35738222026805) (lf 13577380161132188991568) (lf 101715094462601)) (node (lf 106113677893785) (lf 120410282221707) (lf 3350935) (lf 106113677893785)) (node (lf 15906218155) (lf 16443416787) (lf 3457359) (lf 15906218155))) (node (node (lf 936836692953890952) (lf 1396146674501828630) (lf 1612345848116297766) (lf 102266795671606)) (node (lf 3959644179) (lf 1532079) (lf 134706483716275) (lf 3959644179)) (node (lf 127005875314855) (lf 14832771277) (lf 3227941) (lf 127005875314855)) (node (lf 792729753094504590) (lf 118211661586583) (lf 3375457) (lf 792729753094504590)))) (node (node (node (lf 13355786375) (lf 16174817457) (lf 1117012018962530504) (lf 3285391)) (node (lf 86321931657363) (lf 101717107974297) (lf 136905372803273) (lf 128655746220096)) (node (lf 121508719763613) (lf 5839069255) (lf 66528306077785) (lf 121508719763613)) (node (lf 15637881001) (lf 1728595) (lf 3309875) (lf 15637881001))) (node (node (lf 5033287691) (lf 837769598330101906) (lf 6241869853) (lf 3416479)) (node (lf 100615582834823) (lf 33539064487963) (lf 129207784521898) (lf 136355146301546)) (node (lf 157232310468622) (lf 15638077641) (lf 1056889) (lf 157232310468622)) (node (lf 129205167055019) (lf 133605092909203) (lf 3506497) (lf 129205167055019))) (node (node (lf 13758603405) (lf 12416622741) (lf 1585337443484827680) (lf 131951596797976)) (node (lf 119307280490633) (lf 11658630518499183001628) (lf 132507057856689) (lf 119307280490633)) (node (lf 1417385) (lf 119860459298954) (lf 3547567) (lf 1417385)) (node (lf 15906349229) (lf 14564368533) (lf 3342675) (lf 15906349229))) (node (node (lf 936845490254872712) (lf 101717107957911) (lf 127558852821190) (lf 126456051843126)) (node (lf 6107389979) (lf 35738222010417) (lf 134156727894194) (lf 6107389979)) (node (lf 819750800968704134) (lf 15906480269) (lf 3162407) (lf 819750800968704134)) (node (lf 35737416622121) (lf 118761685827734) (lf 3162467) (lf 35737416622121))))) (node (node (node (node (lf 1138823) (lf 11216124826914795126824) (lf 8120901719) (lf 3539303)) (node (lf 3422773267) (lf 1515577) (lf 66528037642343) (lf 105565599039546)) (node (lf 120407060603019) (lf 11806492703664302850080) (lf 66528306159669) (lf 120407060603019)) (node (lf 3825541159) (lf 183623811153934) (lf 3309867) (lf 3825541159))) (node (node (lf 13355901063) (lf 63225878454323) (lf 1558296054712647754) (lf 3391859)) (node (lf 1237015) (lf 136901614297241) (lf 1117024664621220008) (lf 131955757547606)) (node (lf 6936696433977169445004) (lf 118210990497927) (lf 13872528070709319761976) (lf 6936696433977169445004)) (node (lf 58827026571307) (lf 12470404365078758055954) (lf 3506487) (lf 58827026571307))) (node (node (lf 10403045515) (lf 1482805) (lf 121510733389981) (lf 3473791)) (node (lf 819738705199775878) (lf 1414163272302936090) (lf 132507057873069) (lf 2031736)) (node (lf 4362346525) (lf 6107537483) (lf 3162371) (lf 4362346525)) (node (lf 3288703019) (lf 5973385299) (lf 3293509) (lf 3288703019))) (node (node (lf 122887) (lf 9002857885867424759956) (lf 194621209395299) (lf 119857237147676)) (node (lf 7969822190145161576596) (lf 106115557073053) (lf 1990771) (lf 7969822190145161576596)) (node (lf 30239724216359) (lf 7315497035) (lf 3408159) (lf 30239724216359)) (node (lf 25841409253391) (lf 48934106587207) (lf 3359067) (lf 25841409253391)))) (node (node (node (lf 1105927) (lf 16174686383) (lf 136903762043093) (lf 3391851)) (node (lf 14161191059) (lf 35737953558553) (lf 13282196222757367775272) (lf 128655343566906)) (node (lf 837755303000948874) (lf 869298094524989600) (lf 136905641320629) (lf 837755303000948874)) (node (lf 11879653543) (lf 663629) (lf 3457327) (lf 11879653543))) (node (node (lf 11342651529) (lf 11289920813158069854226) (lf 120960977617098) (lf 3342709)) (node (lf 3691175955) (lf 106115288604825) (lf 1630362445917470762) (lf 136354072559706)) (node (lf 8117414155484147122316) (lf 5973286983) (lf 136905574121688) (lf 8117414155484147122316)) (node (lf 58827026554891) (lf 133605092925651) (lf 3522875) (lf 58827026554891))) (node (node (lf 13624369291) (lf 7852204085) (lf 121510263619740) (lf 100065759117336)) (node (lf 101715094462613) (lf 12550758555) (lf 131957301805228) (lf 101715094462613)) (node (lf 4362346525) (lf 7181262859) (lf 3285391) (lf 4362346525)) (node (lf 7315365933) (lf 7852499029) (lf 3293515) (lf 7315365933))) (node (node (lf 11879424137) (lf 31339772698647) (lf 16242262243) (lf 1277980)) (node (lf 1946378251) (lf 1581239) (lf 1666395641519685682) (lf 1946378251)) (node (lf 10847144907794660253702) (lf 14832738507) (lf 3522847) (lf 10847144907794660253702)) (node (lf 1360112928808026126) (lf 1540278906820018198) (lf 3244381) (lf 1360112928808026126)))) (node (node (node (lf 4764917767) (lf 12953460905) (lf 136903762043033) (lf 3178861)) (node (lf 12013756563) (lf 66524816023605) (lf 132506789404841) (lf 117660629778496)) (node (lf 1286173) (lf 1745101) (lf 134706416484532) (lf 1286173)) (node (lf 12416589993) (lf 7583965257) (lf 3244337) (lf 12416589993))) (node (node (lf 1138699) (lf 133602810945683) (lf 1810525) (lf 3449251)) (node (lf 5838921751) (lf 7084382990303170461848) (lf 129758144512170) (lf 136354877866086)) (node (lf 2214780943) (lf 14564270279) (lf 136904768684216) (lf 2214780943)) (node (lf 102815948431499) (lf 133604958691475) (lf 3375425) (lf 102815948431499))) (node (node (lf 95118293049483) (lf 12148170901) (lf 1585337443753328720) (lf 119856968712216)) (node (lf 119307280507017) (lf 35738222026797) (lf 13577380161132188991536) (lf 119307280507017)) (node (lf 12953329821) (lf 129206375243915) (lf 3449251) (lf 12953329821)) (node (lf 12685025453) (lf 14295916693) (lf 3490127) (lf 12685025453))) (node (node (lf 936845489046913160) (lf 1396146674501730326) (lf 1612345848116068390) (lf 105565330604086)) (node (lf 6107127827) (lf 1499311) (lf 134706483585203) (lf 6107127827)) (node (lf 127005875364007) (lf 15906513101) (lf 3260709) (lf 127005875364007)) (node (lf 1450033) (lf 118761685926086) (lf 3490145) (lf 1450033)))) (node (node (node (lf 10134610055) (lf 8855301943827497320616) (lf 977398781112287384) (lf 3375473)) (node (lf 99516339658901) (lf 136901614297269) (lf 136905372803241) (lf 131954281152576)) (node (lf 103914386137229) (lf 6912925767) (lf 66527500640313) (lf 103914386137229)) (node (lf 15637749897) (lf 63227757764691) (lf 3359031) (lf 15637749897))) (node (node (lf 2885902347) (lf 1089973376620331187) (lf 6241820701) (lf 3359103)) (node (lf 118207768879239) (lf 33539064422427) (lf 1941613) (lf 1917034)) (node (lf 157232310435854) (lf 15638143177) (lf 8658034753) (lf 157232310435854)) (node (lf 129204361715851) (lf 133605361344659) (lf 3522881) (lf 129204361715851))) (node (node (lf 1171471) (lf 16443187381) (lf 1859683) (lf 1245208)) (node (lf 119309428007061) (lf 106115557187741) (lf 132506990739664) (lf 119309428007061)) (node (lf 1482921) (lf 128656552321162) (lf 3383707) (lf 1482921)) (node (lf 15906218125) (lf 16443482325) (lf 3424599) (lf 15906218125))) (node (node (lf 1204243) (lf 12416639143) (lf 127558852821158) (lf 128655075131446)) (node (lf 85232590957988797898440714) (lf 35738221944865) (lf 134156727763122) (lf 85232590957988797898440714)) (node (lf 1035923583082487942) (lf 5436432399) (lf 3211559) (lf 1035923583082487942)) (node (lf 62125695688745) (lf 118211594469526) (lf 3309923) (lf 62125695688745))))) (node (node (node (node (lf 1204359) (lf 11216124835161333661736) (lf 8120901717) (lf 3178857)) (node (lf 5570256915) (lf 35737953558581) (lf 66527500755017) (lf 117660227125306)) (node (lf 120409073885339) (lf 12953559217) (lf 1675403390463148084) (lf 120409073885339)) (node (lf 3825606697) (lf 183623811121166) (lf 3359023) (lf 3825606697))) (node (node (lf 13356032135) (lf 32439284424723) (lf 1558296054712647706) (lf 3424627)) (node (lf 1677910023) (lf 106115288703129) (lf 1925227) (lf 1753174)) (node (lf 8117288054694580748428) (lf 127008023044231) (lf 136905641238745) (lf 8117288054694580748428)) (node (lf 58827831877675) (lf 12470512451469814947858) (lf 3522871) (lf 58827831877675))) (node (node (lf 11476787339) (lf 3825639475) (lf 121510666338508) (lf 3506559)) (node (lf 963853893275631750) (lf 1414162721943142426) (lf 130307900154029) (lf 963853893275631750)) (node (lf 270365) (lf 7181279307) (lf 3187075) (lf 270365)) (node (lf 4094009387) (lf 6241820755) (lf 3342661) (lf 4094009387))) (node (node (lf 385039) (lf 1499191) (lf 133606435250403) (lf 126454307012636)) (node (lf 7969822190145161576584) (lf 864795044787683500) (lf 63228563054643) (lf 7969822190145161576584)) (node (lf 56628540153895) (lf 6241787981) (lf 3440927) (lf 56628540153895)) (node (lf 1360113478899417126) (lf 1540279456911474758) (lf 3391835) (lf 1360113478899417126)))) (node (node (node (lf 1543626759) (lf 12953460909) (lf 119311441764505) (lf 3441003)) (node (lf 10403111059) (lf 66524816023607) (lf 13282196226605859799080) (lf 131953878499386)) (node (lf 981886983818403986) (lf 178126521466952) (lf 134706483601589) (lf 981886983818403986)) (node (lf 12416524455) (lf 663625) (lf 3522863) (lf 12416524455))) (node (node (lf 13490135177) (lf 11289920815357093109778) (lf 120960977617050) (lf 3252619)) (node (lf 5838659603) (lf 136902151184553) (lf 1630362445917274154) (lf 1785946)) (node (lf 8117414157133615890572) (lf 7047028807) (lf 136905574121656) (lf 8117414157133615890572)) (node (lf 10994520702001000833034) (lf 118211795902611) (lf 3277117) (lf 10994520702001000833034))) (node (node (lf 13624500363) (lf 7852236853) (lf 6241853521) (lf 102264782405656)) (node (lf 119307280507029) (lf 846779546229620890) (lf 1974385) (lf 119307280507029)) (node (lf 4362346521) (lf 12175328519691929477130) (lf 3293443) (lf 4362346521)) (node (lf 11879686315) (lf 14564368595) (lf 3342667) (lf 11879686315))) (node (node (lf 14027071629) (lf 30239992635415) (lf 1892455) (lf 136351119769646)) (node (lf 3959660571) (lf 1581231) (lf 1666395090623021106) (lf 3959660571)) (node (lf 10847144912192706764806) (lf 15906480331) (lf 3178789) (lf 10847144912192706764806)) (node (lf 11879702699) (lf 119311441748167) (lf 3342685) (lf 11879702699)))) (node (node (node (lf 9597689991) (lf 132504104607913) (lf 136903762026649) (lf 3244397)) (node (lf 14161240211) (lf 66524816023593) (lf 136904835915977) (lf 119859653066816)) (node (lf 121506840682651) (lf 14228750536) (lf 136355885252788) (lf 121506840682651)) (node (lf 15637815465) (lf 16174948557) (lf 3162419) (lf 15637815465))) (node (node (lf 1812062219) (lf 133602945163411) (lf 6241869909) (lf 3187075)) (node (lf 84023517546404981246148614) (lf 1531963) (lf 129758144315562) (lf 1884262)) (node (lf 1812127759) (lf 15638012103) (lf 3129472) (lf 1812127759)) (node (lf 129205167038635) (lf 133605361377491) (lf 3440961) (lf 129205167038635))) (node (node (lf 112710479093899) (lf 16443154611) (lf 1585337443753328672) (lf 126454038577176)) (node (lf 119309428007063) (lf 35738222026781) (lf 13577380161132188794928) (lf 119309428007063)) (node (lf 12953329817) (lf 129207314768011) (lf 3482023) (lf 12953329817)) (node (lf 15906250925) (lf 14832836821) (lf 3539279) (lf 15906250925))) (node (node (lf 936845490254889100) (lf 1396146124410372118) (lf 1612345298024710182) (lf 117659958689846)) (node (lf 3959644171) (lf 105565600006318) (lf 133605898215603) (lf 3959644171)) (node (lf 127005338427527) (lf 15906611405) (lf 3309861) (lf 127005338427527)) (node (lf 35737416622125) (lf 118761685926038) (lf 3514795) (lf 35737416622125)))) (node (node (node (lf 11208351879) (lf 1466419) (lf 1117012018828214424) (lf 3457393)) (node (lf 117108525703317) (lf 136902151184567) (lf 132506789159081) (lf 136352327729216)) (node (lf 121506572181645) (lf 5839052807) (lf 13872528070710125199448) (lf 121506572181645)) (node (lf 8560118009301034123400) (lf 63228026216531) (lf 3408183) (lf 8560118009301034123400))) (node (node (lf 5033385995) (lf 1089971177462849682) (lf 6241755165) (lf 3383707)) (node (lf 118209782161559) (lf 32439015923739) (lf 1639370194860736556) (lf 136355548954736)) (node (lf 157231907782670) (lf 15638012041) (lf 1056881) (lf 157231907782670)) (node (lf 129205167022219) (lf 981902380739747986) (lf 3547567) (lf 129205167022219))) (node (node (lf 3154239499) (lf 12685058197) (lf 63229100089443) (lf 100066027552796)) (node (lf 119309428007049) (lf 103916399665309) (lf 132506990739632) (lf 119309428007049)) (node (lf 1482925) (lf 1679437) (lf 3211543) (lf 1482925)) (node (lf 1433647) (lf 14832803989) (lf 3473751) (lf 1433647))) (node (node (lf 1812127763) (lf 12282388631) (lf 127558852591782) (lf 131953610063926)) (node (lf 102814874558611) (lf 35737953509409) (lf 133605831098546) (lf 102814874558611)) (node (lf 1035927981531652230) (lf 5436399631) (lf 3309863) (lf 1035927981531652230)) (node (lf 62126769446959) (lf 1777753) (lf 3342691) (lf 62126769446959))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc5a363c3910705 0x18fc2b146c98672 0x162a365c5b50ac7 0x18fc2da458b8c6a) (w 0x1b3e07d81388d9b 0x159a2dec55b0b79 0x16ea368c6010c6a 0x16ee2b583050ab2)) (q (w 0x16dc319c6350c65 0x1b4e233847a8b6f 0x161a36ac413062d 0x52c22d45878c7e) (w 0x1b66242851e8daf 0x1b6e35480fb0d15 0x4f436ec5630be5 0x157431e85368dbf))) (q (q (w 0x1b8631f863c8abb 0x116c371c5370be6 0x16a631f85a88dcb 0x18c2301c5570c05) (w 0x1b9e29b86e18dc2 0x1b22374c1930949 0x18fc30e46eb86d6 0x1bbe2ad856c8ddb)) (q (w 0x12fc2e1862f0c2d 0x5ac0f34617861e 0x1bce2c3861c8de3 0x14da37ac1ff0609) (w 0x156c32446f78c8e 0x15a22b6c56d0a6e 0x1b3a37cc58d0c42 0x19a237dc14b016a)))) (q (q (q (w 0xb5c33246fd85ae 0x2f41fd46ff8602 0x1c0e07d813a8e03 0x1362382c1ab03d1) (w 0xc1422d87078a3a 0x1c262da85f30c3a 0x165a385c2390015 0x564116856f0c6e)) (q (w 0x165e1478270845b 0x1c36199833907f5 0x16d2387c2510475 0x5d423e47118b52) (w 0x1c4e20a853482eb 0x1c5635082dd0d25 0x17d238bc2a101c1 0x18842e947198bee))) (q (q (w 0x17562fb85d48e37 0x11622aac5550b41 0x414005471d8dba 0x18fc2f2471f8202) (w 0x1c8631d85aa8bcb 0x1c7c34447238aca 0x1c96081800a8e3f 0x1c7e38f872781fe)) (q (w 0x15e418785530b8d 0x190e32185368e53 0xfd236ac40f0da9 0x155c2c6472b876e) (w 0x444004810e8e5b 0x44631f859c821f 0x15ac13a85590b49 0x177631a85dc8b3b))))) (q (q (q (q (w 0x15542b3472f8ace 0x163431086448e63 0x1cce0f5858d8a6e 0x15aa2c7c55b0b1d) (w 0x1054298456b8ab2 0x15642fa84588e6b 0x8bc2a685988ab3 0x1704187454d8aea)) (q (w 0x5642a985788b33 0x15e62c385f28aa7 0x12da2fac3b907ed 0x25400541bb8376) (w 0x1ce623384b48e6f 0x17cc31fc63f0ba1 0x1cf631d85e68e77 0x1adc39fc4910d81))) (q (q (w 0x1d0e38d85688e83 0x1d162a1853b0d3d 0x28a2c5c58b0b41 0x97e12f83df0242) (w 0x18f23a3c2d70cd9 0x18f629b83030d9a 0x28a2ddc5bb0279 0x1be409e46cd84aa)) (q (w 0xebc1fb474983d6 0x64c27143af881e 0x3bc333474b831a 0x17dc323474d8d16) (w 0x1d3e2b6813c8c8f 0x1d4619c833d09c5 0x12da2abc5570c3d 0x133230fc1d103b6)))) (q (q (q (w 0x18d4313475386ea 0x10c02380708c4f 0x1d5e25e84de8eab 0x1d6633c816b0d51) (w 0x1d6e312863b0b3d 0x9c23aec6310a49 0x7b23afc1ed0b16 0x18dc2a2458b8b16)) (q (w 0x564001856f0ec3 0x189631d86248ec7 0xa3b2c1ab03d9 0x16222a2c5470a8a) (w 0x19ba2a3c5ab0c76 0x16b22c4c6910356 0x5ac23b455b8ab6 0x12c02684ba8b57))) (q (q (w 0x11c02484ba8b5b 0x174637685d0808f 0x18421a0c4830681 0x8a4161466f8c42) (w 0x183631d860c8ddb 0xb023b3c45f0961 0x1bcc0f447698ab6 0x170431b85d88de7)) (q (w 0x172e31b85ca8bb3 0x18023b5c3b70865 0xf5c18b46018c6a 0x13840cb84a28edb) (w 0x97428a44a389ba 0x12823b7c52d0a6a 0x1dc629685310336 0x1702379c6f309ad)))))) (q (q (q (q (q (w 0x170618780030ec2 0x88611082270ec5 0x89e02a82e50249 0x1a82394c72902b1) (w 0xc5422547618a86 0xedc1fb44498892 0x1dce36a87008897 0x10bc3bac3dd09f1)) (q (w 0x66c29847778762 0xcd41fb419b8a5a 0x15340ac477987fa 0xdcc1bc80748a9b) (w 0x10cc1b6842e8ef7 0x18ee31d85648efb 0x1b8629b86e10a45 0x19023bfc6e308ad))) (q (q (w 0x14dc21287818e7a 0xd141a585c08f07 0xcec199847e868b 0x10b4026835c8697) (w 0x1cc409e435d885e 0xddc265478584e6 0x1e2610b84de8f0f 0x179a3c5c49109c5)) (q (w 0x75c3c345e78c76 0x17a231dc4e309ba 0x12c421286110c42 0x1b7422d44258692) (w 0x184607781388bd3 0x1e1e18b83ab06b5 0x13e427f82570a2d 0x168431a86428f1b)))) (q (q (q (w 0x15b409c45a184e6 0x17a62f481388c6b 0x116a3c7c39109a5 0x10d43bf4791871e) (w 0x1e560c6817c8f27 0xfac29b86470bc1 0x190632085368c8f 0xc3a3cbc32b07f1)) (q (w 0xa407045c78b8e 0x1e6e05a86468f33 0x7022f0c5f70bc1 0x19223cec23b0012) (w 0x14dc163879f8ab6 0x1e8e19583f48f43 0xfda2d3c5bf0b4d 0x134a012c3f5004a))) (q (q (w 0x16fe1c886c70ba2 0x1e8a2e8c5a704ed 0xa8c29a46c7804a 0x191632285368f47) (w 0x2d409c46218c42 0x1e9e24284708f4b 0x126423e818f0a69 0x12640b9847c831f)) (q (w 0x143411884fa8f53 0x1eb60a0807a8f57 0x11522e1c5c3061d 0xca2371c3910dc6) (w 0x11ec3d7c47d004e 0x11ec37484808f63 0x1ece248852c8dd3 0xfe23dac0fb058d))))) (q (q (q (q (w 0x64c25047b78632 0x143411884fc8f73 0x1ef607d84288f77 0x185a2e2c5c5061d) (w 0x176418746178396 0x176620686c6861f 0x10ca2f5c5f70bd5 0x1e7c29b45f78216)) (q (w 0x174e31085d28f3f 0xd6a310c0b504e5 0x1efe25a84b3009e 0x109a3cfc79f0585) (w 0x13723c0c5370f02 0xa7c29847c18922 0x1b3604586cc853f 0x1b5a36cc5390db1))) (q (q (w 0x2e41d746d78a86 0x16fe29f85be875f 0xa384c53d0e11 0x1544001454f8a9e) (w 0x15262a480028aa3 0x562001c54b0005 0x15c40ac454b8ade 0x15c62b981588adf)) (q (w 0x5622b9c57502b1 0x192429b41598aee 0x15d631b85fa8a6f 0x16022bbc6370af5) (w 0x18e42a4457b8c6e 0x15be31c856e8a93 0x15c2001c62f0005 0x18bc2e145718c5e)))) (q (q (q (w 0x15ce30d85728b03 0x153a2e1c5f10b99 0x17c42e2454f8be2 0x15462d985508b8b) (w 0xc0213dc27b0e1d 0xddc27045b385ae 0x121c24487288b9b 0x17c62ae85b4890f)) (q (w 0x1dd22cdc54f0b35 0xf4c27f45fb87a2 0x1d0c09d461b89f6 0x132a31bc3890c5f) (w 0x18e626e84e303ae 0x4f405980af0aa1 0x1dd628587b28c93 0x1f0e18f831b0b81))) (q (q (w 0xefa3e2c73d0c81 0x2641df47c78126 0x1f2e2f883048f93 0x18ea3e6c5510bb5) (w 0xe6c21747cf8922 0x1f4e19383fc8fa3 0x13322f8c5f10601 0xc6c1a247d583a6)) (q (w 0x18242454345863e 0x12443d846098ade 0x1f6601083fc8faf 0xe9a190c5c90641) (w 0xd243c1430f861e 0x17262a98618874f 0xf0a0a7c14f0601 0x1e0e1fd83f50126))))))) (q (q (q (q (q (q (w 0x1f6e191849308f5 0x1f6a3eec32308f5 0xcec26f47df88ce 0xc9c38047e189c2) (w 0x1f8e233878c8e03 0x141a3f2c4670965 0x141e28f8525049a 0x11fa28fc0bf07f5)) (q (w 0xd8c1c147e78646 0x17b4220436786ce 0xd4425945818b02 0xb8c0b045ed8986) (w 0xe0c01d834e8fd3 0xdc4039403b870e 0x1f4e06187d286e3 0x134c26c83690c2d))) (q (q (w 0xc641fd44d3890a 0x1fae10d830c8c2f 0x11fa3f6c5530c15 0xc8c24987790502) (w 0x1fc6082876a8fdf 0x1fce240833708f9 0x1efa3fac2610a2d 0x1fde23387e506da)) (q (w 0x4e23fcc32707f5 0x25c1e0471d8e3a 0xc741f343c18862 0x1ff61cd83e68ff7) (w 0x1e0e18983230f05 0x1ffe18884930c71 0xc5a400c3430861 0x1f52401c4450886)))) (q (q (q (w 0x1f5625984bb06ee 0x160e2b885830361 0xec2e5c5cb0b31 0x201619283fa8077) (w 0x5ea2acc5590ded 0x9e23e847b004e 0x11f40c7853504fa 0x130c1cb84dc84fb)) (q (w 0xe8c05783ec900f 0x202e24d83169013 0x103418b480d8ede 0x125c3ee480f8822) (w 0x11ec19a87b08fbb 0x106420b83169023 0x1ecc1ee876e8833 0xdcc36448138922))) (q (q (w 0x126c3b746c987ae 0xf0421648158626 0x205e15885348783 0x9f240cc101085d) (w 0xcec3b7481b8922 0x15ec0d7481d8626 0x189c27441af8a96 0x120c23d457b8c86)) (q (w 0x208614e8530903f 0x2082411c02d01cd 0xef427f48218a1a 0x1ffe19c87fe904b) (w 0x209e1bb836f0859 0x13f2414c373062d 0x1372415c50d0466 0x164038482d86d6))))) (q (q (q (q (w 0x13e43e484fa905f 0x1f7623387dc8f93 0xc5a13ec46704f9 0x74c0e048318986) (w 0x144628885309067 0x20d6102856f0b25 0x10c241bc3d3062d 0x80c2a948399006)) (q (w 0x59c239483b8402 0x2d409e44898912 0x11c618c8470907b 0x3ec37b85eb0851) (w 0x210628584f8907f 0xdbc26e4843875a 0x9f6248827c908b 0x106a423c19509c5))) (q (q (w 0x94c11d441b867a 0x211642286389093 0x11fa315c5c50c55 0xef440c484b82f2) (w 0x20661e783c2877b 0x213624c82b30a69 0x116c29284d10609 0x157438c86330b6a)) (q (w 0xfa2268c6f70c86 0xe7c1f34633873e 0x21460548784909f 0x1372429c55b0589) (w 0x14d242ac31706ee 0xf6428a4857855e 0x11ca42dc52f10b3 0x119c374485d88ba)))) (q (q (q (w 0x8c049800a8dd3 0x3cc07b855090bf 0x7dc0fd854a90c3 0x3d407c854e90c7) (w 0xb4c149830090cb 0x7dc0fd81588527 0xf641e784f890cf 0x1f1a435c46710d3)) (q (w 0x18ac28347c7879e 0x18ae2a186f68a0f 0x4ba436c2e50fd1 0xc5a044c12b0112) (w 0x143427d486f867a 0xab40b042338466 0x3c409d4871854e 0xfd442f83fa90e7))) (q (q (w 0xc5c1eb842e90bf 0x21de048800a90eb 0x10cc21883d11051 0x21e612b823a9053) (w 0xcaa43dc4ff09f2 0x21f61fe83f7066a 0x13fa43fc3b709fd 0x22061db84f904ae)) (q (w 0x13fa441c1c70ec5 0x22061db88810476 0x5ea43ac77d10e9 0x64e23d84810326) (w 0x12ca2a3c5470581 0x21d2419c4bb1066 0xc5a43ac3f70ef2 0x189427648858646)))))) (q (q (q (q (q (w 0x22262c781e6910f 0xfea445c22904e1 0x1182446c33d066e 0x151c0f6488f82d6) (w 0x185e1ff86168a8f 0x7e00f80210901 0x138a448c32307f5 0x20c2449c38b0906)) (q (w 0x21bc29748318ea2 0x138c266486f8e1e 0x14bc15a815b032a 0x106418b86eb067a) (w 0x8cc17584b50976 0x13e404c886f0596 0x12ea437c86909f6 0xca244ac4b506de))) (q (q (w 0x140de819307de 0x7bc00d8074912f 0x2c0bb8481003e 0xb2c11d815f0382) (w 0x130c25088970132 0x574188837506f6 0x26444a82cb0476 0x138424084a086f7)) (q (w 0x7041f781ef03e2 0xd441aa836b0f92 0x57c297837b0966 0xb2c11d870f02ba) (w 0x2644378311112a 0xb2e43484fb09f2 0x7b21bdc31d070d 0x19c3a744a18b1a)))) (q (q (q (w 0xfa605a83e88b1b 0x19523e4c05b00f5 0x3bc334486f8292 0x131425a48978d1e) (w 0x1419481929133 0x210c1d882f306b6 0x225444c8771062e 0x58438781b70976)) (q (w 0xb2c0cd853104a2 0xca627d84f90132 0x1a921adc31d0b7d 0x155c26a867f107a) (w 0xc142da85b90ac6 0x1a9405a87848b73 0x1d842dc81ff0cfe 0x19c4142807500ba))) (q (q (w 0xd6c34a45b98f5a 0xbac2dc869d0d32 0x264387821f05e6 0x12f41a184fb09f2) (w 0x16e62a086c086b7 0x223415a80d100f5 0xd6c19d833f05d6 0xca424b833f0676)) (q (w 0x12ec25a81dd03ae 0x1c3c0db88990906 0x66c298825102c2 0x13e404c82cb0a5a) (w 0xe441c241dd89f6 0xca629f878e8597 0x132a19fc7690a6d 0x137c271835b86ea))))) (q (q (q (q (w 0x132e2338480892f 0x16fe34c831d0d29 0xefa34ac46708f9 0x10ec33643bf87a2) (w 0x19ac205864a8d4b 0x1ab420586548ed3 0x118e2ff84628f0b 0x21f23c7c3490705)) (q (w 0x1a9435747ad8776 0x141424386b68d4b 0x19ee22f867a9087 0x226e1fb80250189) (w 0x22761ab81050861 0x1d2a44fc39108b1 0x127c23e847b0666 0x228e01780e29143))) (q (q (w 0x186c18b48a582ae 0x22a624884de914f 0x10a2086c04d0219 0xe6418b48ab8692) (w 0x22be0d584ac915b 0xcf619e83350da5 0x772458c19d00e9 0x1d2459c4fb0462)) (q (w 0xfea45ac18d0322 0x14ec36242818502 0x13d404c8240916f 0xd2435e409984ae) (w 0x24413f88788483 0x21a41d683f709f2 0xf6441842578c36 0x9fe29a84970a5e)))) (q (q (q (w 0x1b62418c49d092d 0x8440b046d98dce 0x4fa43cc2170dcf 0x15b409f48b980ce) (w 0x116e1c8845a9177 0x22f618883150839 0x1a0a3e3c3f10f8d 0x14fc44f48bf85da)) (q (w 0x23062a1814e913f 0x1b62418c15b1061 0x14fc37146d98a72 0x210e28188428dc7) (w 0x19b2269c53909a5 0x145c27d48c3828e 0x743ec45178c36 0x1b4c23387ae8fb3))) (q (q (w 0x231622f84728f5f 0x1ada23ac31d08e9 0xcac1fd48c7863a 0x11f43f984a48657) (w 0x1adc24286c49193 0x12cc02781c09197 0x73c0e048cd896a 0x1ce639c87e5009e)) (q (w 0x14ba246c7ed0919 0x2254266426184c2 0xf4c28a44cd896a 0x1fb60e381ae8a2b) (w 0x13e22d7c5730b5d 0xedc01248cf876e 0x234e083843091a3 0x171a46ac3570bed)))))))) (q (q (q (q (q (q (q (w 0xcd43b6483b9076 0x14d219ac3f707fa 0x14d219dc33b0672 0x8a4139476d90b2) (w 0xa74151816090b3 0x1bdc2ea83888547 0x12c027876a91af 0x236e077866491b3)) (q (w 0x9a46ec13b0e06 0x3ec46d48df8922 0x2d4054865291b7 0x238629d86e48ca7) (w 0x19da471c0f10cc1 0x2ae329864d0156 0x1ad2326c8890a6d 0x21d2329c68102d6))) (q (q (w 0x19c36f4677876e 0xe2243ac89f0dbf 0x2d413a488980ce 0x79c01c888291cb) (w 0xa1418648e783d6 0x21de43b83f691d3 0xc0a0f3c1a103cd 0xa340a748eb83fe)) (q (w 0x6141268158829f 0x23be05e800a91db 0x312478c49910ad 0x2400282ab053a) (w 0x23ce3b086f6853b 0x144a47ac0670e91 0x16c223451387b2 0x87247bc129024a)))) (q (q (q (w 0xa3c3e54195832a 0x230614c88c0843b 0x5b23c8c4090f21 0xa242a948f98026) (w 0x14c09242918522 0x19be33784ac91f7 0x14ba47ec0f70a89 0x214c29b48ff8922)) (q (w 0x24060a585f090a7 0x12da3abc4830ead 0x1dd2481c4c306a2 0xaa4298490587fe) (w 0x2c42a249078a1a 0x242e0d081f29213 0x242a41dc3931075 0xf24284490d80ba))) (q (q (w 0x243e2bb854a8a13 0x123a488c38b0f81 0xcbe2398477065e 0x13843a88377062d) (w 0x123e26d802688ef 0x136e0f6813704ed 0x152c47ec0f311f9 0x242605689089227)) (q (w 0x13ba19fc1ab067d 0x1184284c4eb0a12 0x152c2a985750c5a 0x118428284ea922b) (w 0x153a48bc5fd02b2 0x11da48cc06300be 0x1be40f4447787ae 0x24062a189009237))))) (q (q (q (q (w 0x24760e781d7096d 0x138427184c91015 0x22b61cb88ac9017 0x6ac160480b9016) (w 0x17262e484c0923f 0x138a490c3650981 0x12c21ccc4930732 0x117c491c6410c1a)) (q (w 0x249e305832e924b 0x137a494c0670e05 0xa3c32f427f84fe 0x8be2cd822e8cbf) (w 0xe001856101f9 0xb62042c085045d 0x10c09640fd8b5e 0xb6626384b6845f))) (q (q (w 0x152a263c31d0b55 0x1940014561850e 0x13dc0ee459b80c2 0x75445444f589ea) (w 0x6dc16c41d583b6 0x16be2c6867085b3 0x18f2495c0670279 0x5ac399492d83fe)) (q (w 0x1b361f086cc8e67 0x10f621f843d0b8d 0x14d221fc0fb0c69 0x2d433c492f8922) (w 0xd8421446a38d46 0x10e432085590e7a 0x24c602c812a86c3 0x49a499c0fb0ce5)))) (q (q (q (w 0x27c093493580b6 0x27407049378886 0x16262c486ba9273 0x2da411c2a11045) (w 0x27407240b78abe 0x162e2c582768abf 0x1e7a496c5411259 0x1434298493b8452)) (q (w 0x5ac23a493d8556 0x15d62ba886288eb 0x19aa49fc0390a9d 0x76c24b465f8cbe) (w 0x764093466b89be 0x207c19441d985ce 0x1434297481f8632 0xe761ce85c09283))) (q (q (w 0x4dc2a883610b8d 0x250e02f8063026a 0x1ed2331c1470cc5 0x73c0b047b58356) (w 0x51c3304945832e 0x25260b588c4928f 0x23224a5c0ef0275 0x14fc360494d82f6)) (q (w 0x25463818692929f 0x18422a3c1ab0a8d 0x12f43794953828e 0x52432846f38342) (w 0x51c32549558296 0xc7435949578292 0x1ab407d869092b3 0x2576205869092b7)))))) (q (q (q (q (q (w 0x257e32e840b0d89 0x2824aec95d0c9d 0x286092812b07be 0xf7e0aa820f0619) (w 0x1b921e6c3cd0a0d 0x254435745078722 0xf7e17283de92a3 0x258634980fb0d5d)) (q (w 0x1da64ae89530ed1 0x111a4a9c36f09c1 0x114038496386e6 0x1a4c0d586bc92cb) (w 0x25a60df84ba92cf 0x12143aec55d0eb9 0x25b60aa812892d7 0x56c10b8495092d))) (q (q (w 0xe4c1ca83cc892f 0x23843bf86d90c62 0xc321e6c4850aba 0x1a224b7c15310da) (w 0x1992330c66101e2 0x11f24b8c6110d9e 0xc320cbc173032e 0x1bd216ec2dd02a6)) (q (w 0x119c27c46f58a82 0x1e4629d879092e7 0x87219cc3391039 0x84c405421d8a7a) (w 0x74e0e981608a7b 0x1842405c8cb0eb9 0x76c26641438286 0x1336202868683b7)))) (q (q (q (w 0x1a9a308c80b0d81 0xf3435b4687880a 0x202e1db842c879b 0x19b240ec0ef0585) (w 0x5ba4bac6931296 0x15bc116857d0002 0x7b40e482490306 0x6ac38287b5058a)) (q (w 0x15942b487210e5a 0x1334348400181f6 0x19c0008928845b 0x133606085f48003) (w 0x13f20c8c19102f9 0x232c26c456987ba 0x1712229c45303fe 0xb540ac86d90a06))) (q (q (w 0x1adc3618393072a 0x1b040a588e1125a 0x1a843088297052a 0xbc417686710d26) (w 0xe4c0e687288b8b 0xa5c14a870909aa 0x16d437a892d0a3a 0x1024203855d0c3a)) (q (w 0x1a84229839383fe 0x1714360855d0c3a 0x114e17a82ed0ce2 0x1a840a584e50799) (w 0xf36360845305da 0x19c4350814b0725 0x1b0417a82ed079a 0x26c0a880e08727))))) (q (q (q (q (w 0x1e540c88074879b 0x10141fb86a680eb 0x23c005419187fe 0x29405f876888a7) (w 0x2574367878489ab 0x18d228ec0a5017e 0x54409245c5814a 0x18460a586628beb)) (q (w 0x121a331c14b0d31 0x2304149875d05aa 0x121e2ae85b50532 0x1b660a8802f00e5) (w 0x1bd60ac800f127d 0x4b21c9c3930d89 0x8dc412425584aa 0xc4c1e7832a8e13))) (q (q (w 0x724180432b8786 0x10e43618843060a 0x1dfc3ae86e10b6a 0x213a394c6a10aba) (w 0x214a3b4c6c3118e 0x12c42e481cd0846 0xa5414b845f115e 0x1ca435e86a10d6e)) (q (w 0x183434989670d86 0x7363bf84390c82 0x1bdc2f084050ed1 0x1474195887c8963) (w 0x17263da86bc8657 0x254421f80811285 0x156c37b856b0b92 0x24a22e4c6930a6e)))) (q (q (q (w 0x1a4c33886f70ad6 0x1ca635782f505e2 0x1af23b4c2f50ce1 0x1adc3618967124a) (w 0x1dfc21a84310686 0x1e5639482f10ce2 0x10bc1cd88c707cd 0x1bdc3bf85e1086a)) (q (w 0xd5c00548258d4e 0x10bc21883b91087 0x1ca43ca88250f26 0xfec28d84708f27) (w 0x197422f80bf0af6 0xe6c35b86c30d7a 0x190c30083ff0866 0x259c3b386bc88e3))) (q (q (w 0x11c41a186b70d86 0x1a9c20586410c1a 0x210c2194471880a 0xffc20286a7099a) (w 0xe2c36c865c8a37 0x10d422683170ab2 0x12ec21880470086 0xd5c2f6840b1066)) (q (w 0x11c428d83ab0016 0xffc20286a7099a 0xbc4338846b0f26 0x102e17a83930e52) (w 0x1a9a0bec74b02f9 0x17841f38471918e 0xedc35384050dee 0x1ca4205842f0736))))))) (q (q (q (q (q (q (w 0x11a4221878c87cf 0xedc1fb851b09aa 0xffc202856b0d4e 0x102c178877f0dee) (w 0xf9e1f384350e52 0x10140c8851d0d4d 0x7360e686ae8817 0x102c35380970655)) (q (w 0x1bdc2b581cd080a 0x133c17682f10ce2 0x73617a83e70726 0x426084810b0015) (w 0x1a843a3896710a5 0x102e3b4832b8d26 0x102a266c0eb020a 0x3ac266800b0202))) (q (q (w 0xf9c17681cd0212 0x1a9c25886ae8213 0x11ac2d683e6839b 0x21f40e6440b8212) (w 0x102c0058097011e 0x24644ba41cd87ce 0x15bc0ac8593040a 0xc040e28247052e)) (q (w 0x1d1c429863d0f3e 0x1a4c2da856b0d42 0x1f4080855d0dee 0x11ac2d680eb0016) (w 0xbb408482f1039a 0x4261f38393099e 0xa0a0e6c17d0505 0x1d4039812f01b2)))) (q (q (q (w 0x1714168821f02a2 0x121c16287a10cba 0x1adc4b38435086e 0xe2c02080450d26) (w 0x1dfc19586a10ab6 0x14dc37283610016 0xbb41f3867101d6 0x1aba03ac2f10d5e)) (q (w 0x101c17886710b92 0x13fa03ac0750812 0x1d4102c095012e 0xbd4234810907ce) (w 0xbc4266800a80eb 0x81417683e700ea 0x1d61f3810908d2 0x1b841c582850399))) (q (q (w 0x11c43fe42978dca 0x1dfc2ee8435085a 0xcae35384050c86 0xc4c1b0c3d70d8d) (w 0xcac1db842d089a 0x12c08284b70986 0xe4c1f3800b009a 0x136394810900ea)) (q (w 0x13f40c88501052d 0x13404a808f012e 0xbd408483e70726 0x1d60a586a0809b) (w 0x111a026c04d05da 0xe8c1ce41098bf6 0x8dc1dd84fe8323 0xd741a9842c846f))))) (q (q (q (q (w 0xc541d8835c852f 0xd4e442872a8657 0x20c21aec4911021 0x237c248847d031a) (w 0xe4e19983f4831b 0xe7635e88ab0d5d 0xfea1acc36d06b1 0x109a00ec021003a)) (q (w 0x52c34d402181f6 0xf9e1a4883e8747 0x111a205c1450cc9 0x1eca238c3110626) (w 0xe6c1d3447d8a1a 0x5ac25044878d8e 0x119c1bb81088943 0xdf43de41098fee))) (q (q (w 0x13361b985cc8963 0x258a010c7c50041 0x133226ac7cf0eea 0x1476223851b8436) (w 0x15be26a84690bf6 0x15ee1b983770945 0x15ec22383d10d8d 0x1c04887968b27)) (q (w 0x15ee2bd84468b8b 0x25422e4c7c50739 0x1564377873d0962 0x1abc15b85370c82) (w 0x173624e87a28963 0x1d84350814b0961 0x10d42e444b1886a 0x171438745c9916e)))) (q (q (q (w 0x172408485928b8b 0x164e35780fb08e2 0x13f414f85c50a61 0x42428e83d107ba) (w 0x11c425885930ade 0x24413d429f856e 0x14b423c84f884f7 0x52405488748963)) (q (w 0x15be25883f48a3b 0x164e1c8814b0ab1 0x253c1f3c3e70d79 0xa7c35784350212) (w 0x253c1cd80208b8b 0x10d42e284710d8e 0x1aaa010c29f0d5e 0x52432d429f8722))) (q (q (w 0x146c2e2c77f0dc6 0x19960a5877e8b93 0x1a8401083ff086a 0xf9c357469b8ec2) (w 0x1b8c25186c087cf 0x10d445b83e70212 0xddc23886c907fe 0xf9e01083d7088e)) (q (w 0x1722251c51b129d 0x105425183ff086a 0xf5c223869b07ce 0xc943b940218042) (w 0x21ec04884fe87cf 0x167409c44a387ee 0x167610683988a37 0x201214ac2950a95)))))) (q (q (q (q (q (w 0x1bf434e45c98186 0x121e24386bc8d37 0x19c34c84a10ce9 0xf5c3e7841e8db3) (w 0xf442b4441f88e2 0x1bf601086928ad3 0xe6c3db472985e6 0x1d2e1a483a70712)) (q (w 0x20c204838d061d 0x1dfc2ac858d078a 0xf8c35e86c5074e 0x19c43b084e5086a) (w 0xdcc20f430f8e52 0x13541eb8415088e 0x1a12187c6af061e 0x1d4187441f8296))) (q (q (w 0xe8e1d383a2861f 0x11a42fd84710af5 0xffc24343a7861e 0x11c421a87610efe) (w 0xe6c1d144d5861e 0x13544aa84150d8e 0xe9c3b08471086a 0x1bf2187c6af061e)) (q (w 0xc3e18783a385d6 0x1ae21d3c2f30d25 0x19c38d83910e96 0x16343228559014a) (w 0x1d1421a86a10296 0x8418783a70ce2 0xffc33286a0874f 0xe9e3a28435074e)))) (q (q (q (w 0x1c2a26ac3910d71 0x12023a2c4ff004a 0xb3a0bbc32702ee 0x226c00480ff0386) (w 0x49207fc161109a 0x34406680b90e4a 0xde407f815b056a 0x14d41ee84f3088e)) (q (w 0xfd417884790ade 0x1a4c41583f7004a 0xe9c01084490e52 0xe1c1a484d481a3) (w 0x18fc03380ff8712 0x50418c84570be6 0xffc06280a107fa 0xcc3bd44d58ec2))) (q (q (w 0xb3c0e181cf02b6 0x1354004823900d6 0x10d417886710e4e 0x203c1bc84151056) (w 0x45e08b80728067 0x2840a086df08ad 0x29400c8671022e 0x1c19387d907fa)) (q (w 0x203c36483790066 0x20ac06883ff082a 0x1ca4349876108e2 0x841878449074e) (w 0xa741fd4033886a 0x66c298847902c2 0x147432c40a18a5a 0x346212867d0d72))))) (q (q (q (q (w 0x6840da80a1082a 0x1c9c00582cf0ce2 0xad2050c45d05e2 0x70c0cd853102be) (w 0x2f400c8117059e 0x6600287f9003a 0x17942f9895508ad 0x45e3b080eb084e)) (q (w 0x45c16781a101a1 0x19c400c83ff082a 0xdcc1bc80a105e2 0xf4427b84f1088e) (w 0x1a4c019839b0776 0x11241d3872908ba 0x6621a8021061e 0x664223837300f5))) (q (q (w 0x66c29a83dd032a 0x23ac36040338932 0x115c2fc85bd0d42 0x10541ff82d112aa) (w 0x46c09187610066 0xb8416f81610ce2 0xc3c22486930032 0x1ca41d384350042)) (q (w 0x1d141dd800a8033 0x1742e980fe8067 0xcc0b081b500a2 0x64c0c783190e4e) (w 0x1a4c11983790ec2 0xc9c42f84808067 0x1a4c1788033000a 0x1d8421a85c48067)))) (q (q (q (w 0x111c019841507fe 0xe9c39480190bf6 0xc3c1ac84490042 0xb7200cc3a30d5e) (w 0xbac1d34033855a 0x14635780210d26 0x1712050c5b90d41 0x284068c3ff082a)) (q (w 0x1440508471090e 0x6621a830f0032 0x28435085930d81 0x1a4c175801880a3) (w 0xd8200cc6af0042 0xdb40dd40a187a2 0x2842bd40ff86ee 0x45e00c810908e2))) (q (q (w 0xbac08b843500a1 0x227c34740518dfa 0x12dc0f7814b099a 0x45e1b68377086a) (w 0x133425b81f503cd 0x227a08dc36d06ee 0x5ac08d868f083e 0x1a1421a81170ce2)) (q (w 0x15742c785f30d16 0x111c01086730a6e 0x11c400c81090142 0x5043e541178ec2) (w 0x1b64142825b11ee 0xffc332411b8ec2 0x1d8436c811b0a62 0xb2416681610a1a))))))))) (q (q (q (q (q (q (q (q (w 0x12dc0fa849d0342 0x10d426684dd05b2 0x19c41b6837706e6 0x19fa07fc44701fe) (w 0x1dc208dc6b302d6 0x344091c6c709e2 0x3fc3b084350966 0xdb41bb80510892)) (q (w 0x4240508447022e 0x3461d1801908e2 0x111c40783dd0ee1 0x1f1c0e640ff88e2) (w 0x8c43dd8821000a 0x127415181610382 0x133426e84b7123a 0x111c1b9837706da))) (q (q (w 0x11c402880a105ea 0x45e00c80d10212 0x52c0f48579113d 0x48c25c80670342) (w 0xbd433881ff086a 0xffc37141238d1e 0x1a3c34284350246 0x45c07f837706da)) (q (w 0x42423880510042 0x34417880d10032 0x19a200cc0d105da 0x127426e4021829a) (w 0x23fc248876c80a3 0x3fe24e885681a3 0x3fa084c2a90a21 0x57424e82af10b6)))) (q (q (q (w 0x48e13c870e822f 0xfb20a6c16b0b15 0x1b3c47141958e5e 0x97428a41998272) (w 0x1da20cdc7b3125e 0x126c41b41b591d6 0xe1a0ddc5350a62 0xbc404c41c180ce)) (q (w 0x11620e1c5310506 0x4f20e6c38d0872 0x21c2e041cf9236 0x61444141e7878e) (w 0x7a403f803d0026 0x163c09e813b03d6 0x116203fc24b0dde 0x75c3c541ef8e76))) (q (q (w 0x131445441d78f82 0x96e0c5848c8467 0x16f4182807f0605 0xcdc3dc81c280ff) (w 0xa941fd83f70a6a 0x1b2407441c3882a 0x1b2403d4279824e 0x36c03d429d81c6)) (q (w 0x57425240db824e 0xb260d587a0855f 0xb662b3855511c9 0x1e0216ec04d0d3d) (w 0x117c35d42df873e 0xcde2f3842a861f 0xe121acc2290d1d 0xcdc38143618c5e))))) (q (q (q (q (w 0x1c8c162433781f6 0xdde1cf83ec858b 0x6664b881990d11 0xde6259836b0f7d) (w 0x11ea1d1c43508b1 0x1c1a1d3c7b10666 0x107e32287cb0aae 0x1902212c5e107d9)) (q (w 0xe041f64447910e 0x19c209fc42b027e 0x2ec38b42f385e6 0x1254271402b8056) (w 0x16c1cb807a8177 0x112649582f28703 0x250212cc25904c1 0x7fc3e542618552))) (q (q (w 0x1206124854c88e3 0xcba243c1890c11 0x15b409d426984d2 0x12961a888d2891b) (w 0x1b4c2338333114d 0x10ae1a4842a8973 0x13563b086ff0d2d 0x13de20084030b8d)) (q (w 0x10ba288c31d0c8d 0x16ca086c42d021a 0x1d84320451d828a 0x102e20586968a5b) (w 0x1536348828f0d09 0x102e344840b09a9 0x135635580fb0d1d 0x1e822abc5d10a6d)))) (q (q (q (w 0xf141d4456f8452 0x4ea2bcc3eb07da 0xa1c14582d51226 0x1f2c31e86ef0162) (w 0xbe43b085370e9e 0xb0c169854a8af7 0x15822c5c1371212 0x162c31a85a111fa)) (q (w 0x1d8429b855b0442 0x184032856185f2 0xc142bd82d50516 0x1d842ae85b50606) (w 0xdac4a9457b85f2 0xdac1b8458b8862 0x164e0a888a286e3 0x20f22d9c15700f5))) (q (q (w 0x11da0cac0b5032a 0x52432b44778d92 0xdde18e83768b73 0x31e4078419018d) (w 0x206429883d30785 0x24ac3a1888887a7 0x15b62b687028b8b 0x1dd447f84170569)) (q (w 0x56c0af853d0a16 0xf643a8841c856b 0x115a20bc8ff125e 0x1274271441d880a) (w 0xc5c40785c88ba3 0x854156830c8b93 0x17ee0db88988bcb 0x116a2f2c1570bc9)))))) (q (q (q (q (q (w 0x14ec026445b8a7e 0xf9e18883e6809b 0xb72050c3130141 0x15040da42dd8ec2) (w 0x13462a184d0836b 0xc0e17c87610605 0x25aa026c5190099 0x57c06845398a72)) (q (w 0x141e29f850681a3 0x70a29dc7610b5d 0x105446841c3817e 0x1e2c15a835a8a7f) (w 0x13c41fa42b59152 0x15c42ca820686b7 0x132626484e08a83 0x12c213dc27b09f9))) (q (q (w 0x179c09d44b18a16 0x251426e4427884e 0x2254261837909c2 0x195405486788a87) (w 0xe764b0839c8ae3 0x44c0878041025d 0x43e0ec81288083 0x1af435780010d25)) (q (w 0x7660ab80e48003 0x2372215c0fb0855 0x4ea162c8db058a 0x13fa2cac8dd0cc2) (w 0x44a11cc3bb0472 0xd2419b45af808a 0xcde35786930d7a 0xb2c120c2410d5d)))) (q (q (q (w 0x91c04243498d82 0x5040958610810b 0x15362a68672848f 0x19fc34e828f0d7d) (w 0xf3605c83cc8bcf 0x4a2304c7470d25 0x74c25d40418082 0x8a436141d38966)) (q (w 0x106440b462f858e 0xf5c36488548c7f 0x19061c8869c87af 0x1a3a32ac3570fe1) (w 0x8242e846598722 0x14626180508413 0x10ba2e8c50d1165 0x941ab83f708a6))) (q (q (w 0xc5a012c80b076e 0xd8c01d44538a16 0x7142c1403b8706 0x199616182c1007a) (w 0xffc20288d10d4d 0x12441eb88128d9f 0x1b66153830c87af 0x214a330c8db0cc1)) (q (w 0x24cc33c46df8356 0x1b5c201843c8dfb 0x1dac00c443d88b2 0x1e00387ac8dff) (w 0x11ca381c4e51029 0x1e2a0c5c18b030a 0x812383c8a906ea 0x103c1fb470f88ce))))) (q (q (q (q (w 0x217c3f94717875a 0xc8e2338323067a 0xeb430d886910ed 0x150e2f685428e47) (w 0x22b2373c4970dcd 0x11de3e784770eea 0x1c96346845f0d15 0x1bc233dc67b0cf9)) (q (w 0x16140d9467d8356 0x121624289488367 0x12ee25986f30975 0xcf6435833d062d) (w 0x24e2379c40511c1 0x107c470429b8536 0x76c25a441f83fe 0xccc1ad87da83b7))) (q (q (w 0xc5c3ee8639062e 0x1c1c40787750f66 0x9ec29843338922 0xd6e1d6850b07ee) (w 0x12d624e88470a69 0xc4c20683ad0d8d 0xe4e1c986c68a6b 0x95611d884904a9)) (q (w 0x43213dc27b0a65 0x12c41fa4533876e 0x128a31cc80f062e 0xff2251c3f508f2) (w 0x13e427e84790122 0x128c23c82388e4f 0xfd6393852707ea 0xb2a251c2931225)))) (q (q (q (w 0x36a393c4351002 0x6840e740db82a2 0x10d40f78384839f 0x7be219842f0686) (w 0xd0c2f983a30859 0x3ac09d83610ac6 0xaec13941ef83de 0x14dc2d380a90c6a)) (q (w 0xe84057813e86c3 0x17c415d85a0815f 0x4fe17c87610c6a 0x1e3a173c1d505cd) (w 0x132c36143a18ba6 0x10dc21c85988747 0x10e41c684548997 0x203c1ad83168873))) (q (q (w 0x158e43f86c286b7 0x259a2e9c33d0049 0x1d82394c76105d6 0x22fc3b0472f85d6) (w 0x1d0e303832e8e77 0x1d164a7821b0ec1 0x1d1e39d806710a1 0x1adc4ab847712d9)) (q (w 0x8f432e816b0e8e 0xac43af80950116 0xbb4142812304a2 0x22dc175821f0e52) (w 0x1d144a787610e76 0x23fc279846c8117 0x2641fb4123831a 0x197435384150e6a))))))) (q (q (q (q (q (q (w 0x53405280a9016a 0xbb404581230d6e 0xbac10f872903be 0x1d8439d88b7129e) (w 0x75435b408b80ce 0xadc2a382e902d6 0x26639d88b705a2 0xb9435b849702c1)) (q (w 0x1a4c2a3809902d6 0x1d84033873b0e5e 0x22c12982d1043e 0x11b2045c94f0d7a) (w 0xbb4248818d04c2 0xc5c48283ea8133 0x58c23f834b0632 0x156c26d82c68247))) (q (q (w 0x12b20eac58f0b4e 0x181430988c50eae 0xbac349822903aa 0x1ca43b086c308be) (w 0x75639d816b0d7a 0x143411ec53d02c1 0x22c27d861b1062 0x7542378469116e)) (q (w 0x2392045c7610436 0xa142d385dd0246 0x2ac20b86130c1e 0xccc31f84ad0d4e) (w 0x11742368707097a 0x26437384df09c6 0x1d841768491031a 0x26404586b68133)))) (q (q (q (w 0x77c39486bd116e 0x140c9408b8e76 0x2ae27f86c28133 0x48e1cd845d09ce) (w 0x224a045c08b129d 0x7ac1bd847503ea 0x177c2c7871b0c06 0x23320eac16b0bc6)) (q (w 0x2332128c2eb08ce 0x241c235825385d6 0x114c235415f82be 0x74430f889906d6) (w 0x58410884e1061a 0x77c045853102be 0x746497876101fe 0x130c0b08109062d))) (q (q (w 0x3fc24d81d1098a 0x205c4a7808b0ec2 0xfaa0e8c7610562 0x1d820eac31d03aa) (w 0x21e424882590fd6 0x19c0ea86b71152 0x1cec20c80b50986 0xffc20a86a7129e)) (q (w 0x1d84158808b03a2 0x2aa0e8c76102ae 0x87c114845d0376 0x146c13b8473050a) (w 0x137c35b848302d6 0x22c10884c51152 0x18042aa80ef12ae 0x1a4c33681430ace))))) (q (q (q (q (w 0x1d8439d80a905d6 0x20320a1c1d10cba 0x2262084c9070212 0x168c0d0860310ba) (w 0x5ac0458277029a 0xec41858040829b 0x13f429883b507aa 0x8a436185690a16)) (q (w 0x120c033814d043e 0x137c17283170d6e 0x13140a187e11152 0x22c08481610422) (w 0x2a4175869301fe 0x74432e87610e76 0x11bc0af823c8213 0xc543b080ff03be))) (q (q (w 0x3fe04581090986 0x1adc13e84910edd 0x77c084831501fe 0x11d207fc94f0116) (w 0x5ac13b85a30c06 0x23fc29786b70906 0x45c11481610552 0x1cec05486930d86)) (q (w 0x1a9c26281d10cba 0x253c07f84c3101e 0x4263b0808b05d6 0xcf435b806703a9) (w 0x130c40786a70212 0x2a404580ff07fe 0x74432e894f0e76 0x45e0a087ea8213)))) (q (q (q (w 0x181437781491255 0x1974054848308e6 0x1adc0b5845d03a2 0x22c17681dd08ce) (w 0x137a0a1c7610e76 0x57e3b0852f0612 0x94c11480670299 0x50c35b846b0d86)) (q (w 0x4240af84830922 0xbac349808b03be 0x1d844a7873b0152 0x12da084c1d10cba) (w 0x1bac0338117039e 0x137c26e81f5060e 0x1cec3b080a90116 0x86c13f41178cba))) (q (q (w 0xf642938117098a 0x3fc4a781090a52 0x22dc045876103a2 0x3fe17786708117) (w 0x1b0a045c7610116 0x8431e4007800e 0x22c347869d0d36 0x75c23e81608213)) (q (w 0x22c033848c822f 0x2be07a80ae8287 0x25ca0a6c3450709 0x19920afc7e30a1e) (w 0x6ee0c38229050e 0x15bc11481e50aad 0x119c2e841cf8116 0x7561db86c283a3)))))) (q (q (q (q (q (w 0x1b0a0f2c2310d85 0x14343614231846a 0x94e27d86c2846b 0x1b0a12cc4f90d85) (w 0x119c361426189fa 0xaa638586c284fb 0x1b0a174c4e508d9 0x22c182430789e2)) (q (w 0x8fe272823e860b 0x115a184c4e50785 0x22c291430b8116 0xd1604585248667) (w 0x1b0a1a5c08b0a41 0xec436143ad875a 0xed61dd86c28763 0x11621dbc08b09ad))) (q (q (w 0x22c22a43bb8116 0x90e27282428787 0xc021ecc50b0d85 0x22c26c43018116) (w 0x1066045874e882f 0x11aa229c08b0b75 0x22c3bf445589ca 0x11663bb86c288af)) (q (w 0x1682233c78d0d85 0x22c2f4446b8116 0x11d63dd86c288db 0x1b0a23bc08b0f35) (w 0x1f7c361447d8fc6 0x125e36986c2891b 0x1b8226bc08b0ab9 0x22c29b44d98116)))) (q (q (q (w 0x137e045864289bb 0x1912273c08b0ded 0x22c31a44f18116 0x13e6272881289e7) (w 0x1e0a27dc7e50d85 0x1cac36144fd89ca 0xf0627283c089ff 0x1b0a19cc4e50671)) (q (w 0x1ba4361450b9042 0xa4e04582928a1b 0x1b0a1dec3bd0d85 0x774361450f9102) (w 0x146e04586e483bb 0x1b0a28bc5170d85 0x234436145218f5e 0x149646786c28a47))) (q (q (w 0x1c72294c08b0ab1 0x95c36145378116 0x151e43d86c284af 0x1e7a2abc8d90d85) (w 0x22c0a745598116 0x157633b86c2829f 0xcfa2b4c08b11ad 0x22c31e433f8116)) (q (w 0x16ee39c86c28b43 0x19322e8c7ab0d85 0x22c39945df8116 0x1636045858c8bc7) (w 0x24ea2f4c08b10a5 0x22c3ae46058116 0x8de11b86c28c1f 0x10fa309c7090d85))))) (q (q (q (q (w 0x814361443f8116 0x6600c86c2840b 0x1b0a250c08b0941 0x202c361432b8656) (w 0xd4e1a986c28c37 0x66a27ac4f50d85 0x1394068419b89ca 0x73604581cc81a3)) (q (w 0xb7a03fc08b00fd 0x22c3e542df8116 0x18d648386c28c3f 0x147228ac4e50a29) (w 0x12e4361451d8116 0x15be045856e8973 0x144231ec6950d85 0x22c49145118116))) (q (q (w 0x1076045841c8c7f 0x191a321c08b1175 0xad436146458116 0x144e2728512856b) (w 0x1b0a1e9c4e507a5 0x22c223453f8a7e 0x12c625886c2888f 0x1b0a323c8410d85)) (q (w 0x1bfc3614025804a 0x17c604585f08c9b 0x18ba164c08b0591 0x22c2b6462f89ca) (w 0x199636786c28adb 0x1b0a21ec08b0879 0x8e436146558caa 0x14ce29986c28473)))) (q (q (q (w 0xf5a191c3230d85 0x22c36f43d789ca 0x19de38786c289cb 0x11c219ec33d0d85) (w 0x18e436144718116 0x107e045841e8c73 0x1b0a13dc27b0d85 0x112c36146958e46)) (q (w 0x1b3e38b86c28897 0x128a25dc08b0975 0x14d436144a38116 0xfd61fa86c28a6b) (w 0x7ba1b0c08b06c1 0x22c1d041ef8116 0x22e04584388743 0x1b0a1adc35b0d85))) (q (q (w 0x94436144398ba6 0x45e08b86c284a3 0x1b0a2e9c93d0d85 0x744361415f82be) (w 0x1a6e34d868e83a3 0x19ba117c04b045d 0x4aa337c4f108be 0x20ea089c0890226)) (q (w 0x141c3474395872a 0x1b4e114846a8d87 0x137a36fc2290591 0x190a370c6330bba) (w 0xd4430d46e580ce 0x1ba6142861e8dcf 0x18a430582690a11 0xa1c14585730aa6)))))))) (q (q (q (q (q (q (q (w 0xd2c2db830084d3 0x3c40a1434b851e 0x23e413840f1828a 0x16403d414584e6) (w 0xa407442138426 0x73c321457390e2 0x5940fe81ea839f 0x16de09a89090a96)) (q (w 0x92c16d81c903d1 0x23b427542db857a 0xcfc0d1862988c2 0x17f42d882db0582) (w 0x3cc0b581690a9e 0x11ac13b80f70266 0x169c2c78229039e 0x137c31384dd0ab6))) (q (q (w 0x222c44784ea85b7 0x16dc2fe824b049e 0x15bc0d181a90a9e 0x2b409882c90c0a) (w 0x169c31382db0162 0x8a426e84df0b1e 0x28c04680aa8263 0x28e1f082630d9a)) (q (w 0x158c10280910ab9 0x83438340918a1e 0xb6e1478300840b 0xc063eb835d0e05) (w 0x13421aec6090d41 0x14a2287c28f080a 0x10942734395872a 0x16c634386c4884b)))) (q (q (q (w 0x193a093c153024d 0x1fa402045b78292 0x1cc0388373042a 0x414022805707be) (w 0x40e36a81530206 0xb940b082150b65 0x40c092827905c6 0x35c06a86d500ae)) (q (w 0x3140a980c9019e 0x31202bc2ed000a 0x33e1768005005a 0x23ea06ac3090031) (w 0x3140a980cf10da 0x21c2067c2ed000a 0x54c06780e9044e 0x15c1768005018a))) (q (q (w 0xf7c2f2816080af 0x31402b809d019a 0xd22067c2ed000a 0x12dc06bc4e70baa) (w 0x17402487530862 0x8543aa80710b66 0xb944368121023a 0x54c02b80cb019e)) (q (w 0x1261768005018a 0x12407586e501fd 0x12743894049814a 0xeb4018831680af) (w 0x12e40bf8393033e 0x227427e40318daa 0x27c090817f062e 0xc401680e9033e))))) (q (q (q (q (w 0x19ac27184c30daa 0xbbc00282ed0f12 0x54c1568217061a 0x1b1c1ea80e88063) (w 0x6741c086d5062e 0x8ec0188495093e 0x574156821705d6 0x25ba018c15305da)) (q (w 0x259409240cb8436 0x34c438821100aa 0xc443680cb019a 0x32406281530092) (w 0x23bc018c2ed000a 0x1562d883448093 0x3160aa821b0701 0xf02065c2110991))) (q (q (w 0x1382067c31506a2 0x34e261821b072e 0xea2081c3730c75 0x10941e280870f9a) (w 0xdc032831d0a22 0xe1a043c41909e6 0x9b430f4121829a 0x200c0808128829b)) (q (w 0xc5c1ee84388253 0x9f424685ed0a4a 0x55630184f082a7 0x10ba0bfc2d71039) (w 0x9a0cec3510f0e 0x84613e815d03ca 0x8440e981730475 0x4ea0b9c27d0c7a)))) (q (q (q (w 0x138207cc06101f2 0x1b2c1824211915a 0x141424342178276 0x1862113c3450666) (w 0x105c0e584bf0522 0x18f20e5c3910652 0xbf41ca426d8932 0x80410180fd0876)) (q (w 0xc5c19e889084f3 0x1a84147860e8523 0x942171c6c50d06 0xde417184c30196) (w 0x120c13e850d0986 0x149c0ee40cb892e 0xff40bc81d50196 0xffc19e84970746))) (q (q (w 0x1fe419381770646 0x11f2065c27d000a 0x9f400483b50d2a 0x8ec157817282ef) (w 0x145c0ae894c83bb 0x22541b781bd03ba 0x151c1d682910622 0x32c0bb800b04fa)) (q (w 0xa441d683f683bb 0x25a40ee423b867a 0x9f4261800b06de 0x77606581770476) (w 0x5840b981971161 0x5ce13e80470a2e 0x19c0f686f90b29 0x1fd41318247045e)))))) (q (q (q (q (q (w 0x794464825302c6 0x774176817302ba 0x10c32686710986 0x6e40df84fb06ea) (w 0x2c025804f037a 0x68418a80cb02ee 0x12e13e823b112a 0x9f43d485d102c1)) (q (w 0x58445a826c809f 0x1a22023c27d008e 0x198403382c5084e 0x954352861106ba) (w 0x11c31a823504a6 0x64c2a383ef0736 0x12cc3388375009e 0x6f40dc81bf0c9a))) (q (q (w 0x242d6804306aa 0x8ec44a81a10196 0x1e72021c04b04fa 0x8c40f8817b02b6) (w 0x8dc1fa80ab0c7a 0x10c00583b50472 0x8ec44a80cb0096 0x1cdc2b1404384fa)) (q (w 0x225402185570aba 0x10e13e80cb0476 0x11e26e806700fd 0xf4484404b83fe) (w 0x2424265404f8286 0x15ac1c780f902b7 0x576273851b08ae 0x113c265832d0741)))) (q (q (q (w 0x15241c7832082e7 0x2c41c2838902ef 0x5ee27384190baa 0x65e13987310271) (w 0xe8a0dcc88d0fcd 0x8e0658023064e 0x32e34e869b0be1 0x7140c386f51295)) (q (w 0x32c084856b044a 0x139c27985590bd2 0x8434d86690d1e 0xdfc28d40218d3a) (w 0x2d420c40cb8c8a 0x820dec0670213 0x2e419a4021912e 0xc741b38528837f))) (q (q (w 0x15fc27b816d071a 0x194065854f0aa2 0x1634279841901ee 0xb020b6c4e70baa) (w 0xecc18b41dd85a2 0x7c6401842f019e 0x89627385d50241 0x1132117c0b907ed)) (q (w 0x2401840a18142 0x35606a83be8063 0xc0c118c2bd03d1 0x16f42c7813b046f) (w 0x8ee47984dd0ad6 0x1602123c22b04ed 0x1b5c1b384030802 0x17cc278871b0a52))))) (q (q (q (q (w 0xbbc350425189ae 0x93c0e4848684a7 0x183c480861f071e 0x93e0a586f309b2) (w 0x956341828f0d4e 0x230a136c1d5085d 0x1143ec800b0202 0x7e174801e808b)) (q (w 0x1160ea80450ab9 0x186c005802906e1 0x1b5446188030202 0x1142ae844b0ef2) (w 0x52432e814103aa 0x5844388938808b 0x16c0388215041e 0x230c0a586a10052))) (q (q (w 0xf9c18b81018282 0x52432e86cf0016 0x1fd404a826084e7 0x6404d812f024e) (w 0x230c0a586a100b6 0x1de41fb8317082a 0x5041398127876a 0x1140a4865d0d9e)) (q (w 0x1b3c0a0812684c3 0x72a093c1490cba 0x232c26b85390c3a 0x35c25380230d6e) (w 0xbb406286830d82 0x230c362814b0d42 0xffc36a841506be 0x49c005801d002e)))) (q (q (q (w 0x1974022826100ba 0xc241fe40458292 0x1c5418c84a50112 0x4c41c384350d26) (w 0xc540a083910dc6 0x51c278871b00ce 0xe1a06bc14b00b6 0x1b041c880d70c2e)) (q (w 0x230c0a586a101a6 0x35e278871b00ce 0x2c016886d0111 0x1a840a0810100e2) (w 0x16c0a4865d0296 0x35c07f41019186 0x35e022814b0d42 0x50403b83730201))) (q (q (w 0x1b0203bc8c300b6 0x7c06286b7090a 0x94c338806b002e 0x180435e88c300ee) (w 0xbb434180d709be 0x114362814b0d42 0xedc25481e8802f 0x19c41c88067070a)) (q (w 0x7d410d820b0d82 0x163c30e871b002e 0x1af426e84d709e2 0x1a84176868301ae) (w 0x98c28a40178296 0xac41fb853101ca 0x1a8432e8017082a 0x1140a0814b0292))))))) (q (q (q (q (q (q (w 0xc5c192800a802f 0x2a00fc09f011a 0x38c18b801b075e 0xfec1fb801f0b26) (w 0x5c36a81411186 0xcda00bc1490cba 0x18da00dc39b03aa 0x212a00fc24112c2)) (q (w 0x1adc3a08045864e 0x209c416842c80d7 0x5c033801b003e 0xbc406180050206) (w 0x1ac23785350b92 0x96200fc319099e 0x19c00d83f70a4e 0x7c0618005002e))) (q (q (w 0x1ac237846905e2 0x10ac357401b899e 0x139c1cd81d50bd6 0x30c35e801b07fa) (w 0x258200dc2f10d26 0xbc41fe814303aa 0x30c00b82f50ce2 0x173411e401f800a)) (q (w 0x58203bc3ef0a16 0x11d41cb853d00a2 0x14d42e4801f00ee 0x7e267806b08de) (w 0x6e00f801b0ed1 0x166a00fc1551189 0x1ae1bb831d1012 0x1de160803d0585)))) (q (q (q (w 0x3162ac826b09e5 0x15b416a80390b05 0xa2c11485590ade 0x123c2dd40d7850e) (w 0x9f42a340e384fa 0x40e1c881ee8203 0x4cc319845105bd 0x3ac09d4127826a)) (q (w 0x55618e85688263 0x19fa0e5c5a709b9 0xcc412d420b86b2 0xc0c182845b0496) (w 0x1eca11ec5b50be6 0x9fa125c707101e 0x24ba068c49101a2 0x92a129c707101e))) (q (q (w 0xb6a129c25304ba 0x56a12cc6ed0e22 0x15ac38c80f90f22 0xe141b1852882b7) (w 0x96e27385d5071a 0x1a1205dc2190175 0x132a130c69701f6 0xe14008832d0a8a)) (q (w 0x3e407a84230706 0x2de2a480b68023 0x98e2cc840708ad 0x24240ae84070b31) (w 0x9ae273856b01f2 0xb4c16a81831069 0x9ce16d821d0b2e 0x163213fc07f09b9))))) (q (q (q (q (w 0x72c44542918152 0x5260a4865c8397 0xabe0d181a90ec5 0x17a40d181a90441) (w 0x6a626e855b0586 0x19c2013c27d004d 0x190c03480b10352 0x1abc02e80fb002e)) (q (w 0x1c41b588290d26 0x47406d84130daa 0x38408c80e704be 0xcc16883cd0092) (w 0x8542f2802d055a 0xbb434181490302 0x1c3418b40178282 0x334038807900b6))) (q (q (w 0xc34020809f01b2 0x4bc06e801c805b 0x21b200ec0590016 0x5c0b04033802e) (w 0x504019830d054e 0x200c00e405b8292 0x2c01483e7105e 0x364386807a803b)) (q (w 0x41409581251006 0x16c02c801d0062 0x504019830d0292 0x4a420988a4803b) (w 0xcc00e80b90136 0xfda00ec1410292 0x17d414e809701be 0x26c0b080590226)))) (q (q (q (w 0x352019c0090172 0x16e02083f707a2 0x1b5406f86c90f91 0x58202dc04100b6) (w 0x35401685af1262 0x16c04f80dd07ee 0x12418682a70066 0x52418682a70066)) (q (w 0x21b400e80170282 0x1e6200ec2eb002e 0x144c00c402d817a 0x224092809504ca) (w 0xbc03684150252 0x27405c83cd01ca 0x90c28982648067 0x4bc20a81050032))) (q (q (w 0xc402980e5024a 0x27401680330016 0xbac0b082ed054e 0x83c00b81410292) (w 0x19b400b886d003a 0x200c3734017828e 0x105c18c83408033 0x1ec02e81f5070e)) (q (w 0x5c03a401d80e6 0xb63bc8316802f 0x1a018c0a50da5 0x25c49a40338172) (w 0x26c1d783f7062e 0x8fc16740498172 0x16e0b181f280a7 0x24ba034c1ff04fd)))))) (q (q (q (q (q (w 0xe6c223406d8562 0x10fc0e6826a80e3 0x3fa039c4d70be6 0x154427b40798b1a) (w 0x226052844a80f7 0x25628d88930c1d 0x9da04bc0f509e5 0x9743d9409b8452)) (q (w 0xb7c34b409d925e 0x21c354409f84c2 0x9dc10f81228173 0x1062066c16b098e) (w 0xb5418140cb8196 0x36636e830a81ab 0x13ca06dc3b10c8d 0xfc0aa40dd92c2))) (q (q (w 0x1fec0c880610276 0x177438d8367071e 0x115c28d80b30dde 0x144426e84df09e2) (w 0x7d430f40df863a 0x153c2bf40e1850a 0x216417d81ba81cf 0x44e155855e820b)) (q (w 0x1a0a04dc0b50135 0x10140654119816a 0x48e4878144823b 0x17fa092c2d91079) (w 0x10a2094c4650aa2 0x1702095c52906fa 0x25420c840700ca 0x187c3c881f504d6)))) (q (q (q (w 0x1bf40e6854d0d22 0x1c6413080fb01ea 0x256273856b01f2 0x19cc097c79104d5) (w 0x139c38c81cd0d22 0x57448481728293 0x3e434086bb02e7 0x9ca0c0c4e70ad6)) (q (w 0x56c34141a98452 0x4ec279812b0d8a 0x2542095c4e70ad6 0x19c403384e70ad6) (w 0xb4c1a5816e82b7 0x218c2be848b0a06 0x15142a4860b0b8e 0x6ee0fd80130aa2))) (q (q (w 0x153c1a780151111 0x7b415f89170b86 0x4ac17a8094802b 0x256296873d05ea) (w 0x254338806712a1 0x1abc03a84e70ad6 0x2d402186a6812b 0x24c06441f3814a)) (q (w 0x24e07480e50052 0x1da2064c1430ce1 0x3a61c880e5883e 0x1da2107c6910d1e) (w 0x3a435542158286 0x3ec0a140e98d5a 0x83c074823f8ed2 0x88c13c40e9812a))))) (q (q (q (q (w 0x8740a485f108d6 0x19cc2a6868f080e 0x152a107c6c30d22 0x10240ae42439212) (w 0xf54020407380e6 0xfdc27e80490612 0x17ac095404182a2 0x83c024c0fb09ce)) (q (w 0x102095c09501d2 0x1a9c21a80a505a2 0x1e1423585f10816 0x143c2de852907fe) (w 0xe442838229051e 0x1ab4355867909ba 0x254074812b0d12 0x1cc33a40418296))) (q (q (w 0x98434b843f042a 0x10dc09040e98d0a 0x5c3538391024e 0x17ac26e86ef015e) (w 0x17542f080170d4e 0x5c353809f09ce 0x1a7c34e80e90d2e 0x10fa020c0950082)) (q (w 0x85433f807380e6 0x135435f86ab0d1e 0x8f420b409f812a 0x175400841218722) (w 0x139c28385290dde 0x461c8821509ba 0x4414f80e50d59 0x101c12482788023)))) (q (q (q (w 0x52410e85f108d6 0x153433986910a0e 0x1a040f9818081cb 0xe6c21586bc824f) (w 0x1bcc353804307ee 0x141c44f83ff024e 0x17cc21f80a50722 0x39427385eb09ae)) (q (w 0x254020809f0022 0x160418c83668083 0x1a9c05282d707f6 0x17541ff8409080e) (w 0x143c294813f0be2 0xa3c34484e70a0e 0x1043568679053e 0x4604f80950022))) (q (q (w 0x4600880e90d3d 0x1f0c1f540418296 0x10dc112813500c2 0xe44202808b0786) (w 0x17ac05784d70be6 0x137437784e70bc2 0x1a7434b80170d4e 0x44020869f012a)) (q (w 0x3cc0dd80148023 0x106427385d501ee 0x7dc0fd84dd0b1e 0x17cc3c8825b0286) (w 0x163c2de823709ae 0x85400ac06709ba 0x1a4c36282f50ce2 0x1084237852d0c4a)))))))))) (q (q (q (q (w 0x10626784a70022 0x1612045c21d0d05 0x51204ac1b10a9e 0x27e2bf89170eb6) (w 0x50c29686250029 0x22740ce8838802b 0x85c486862e81cb 0x6e440180e501d6)) (q (w 0x58c05286a70cda 0x165c42c862102fe 0xc142da81110b52 0x72a072c28f0452) (w 0xb5416988350306 0x27a074c28f099e 0x4c0c181c50a9e 0x16a42cb88590582))) (q (q (w 0x3a416d85b50222 0x129c23780f701e6 0x25204fc28f0452 0x1c8409d862f00c2) (w 0x222c2d2859f0ad6 0x2b405888350306 0x9640cb82d505a6 0x133c25380e5013e)) (q (w 0xa3c1148671041a 0x129c21080150d06 0x133c02086930d8a 0x482020c46f0022) (w 0xe4420f409f8c3a 0x19c4362801501cb 0x1a0a074c46f05ea 0xb4c0914111851e)))) (q (q (q (w 0x44434185f10452 0x22c2d382010406 0x1b041c8841f09ba 0x108423780e90d8a) (w 0x1a4c0208011094e 0xd0c2eb82ca8083 0x3a60ff84bb00fe 0x7dc12788fd0529)) (q (w 0x50c11d80b303f6 0x44620280670196 0x11bc36282f50ce2 0x54c35384cf0d26) (w 0x1b12090c0410022 0x48408ec119023a 0x10400881530d4e 0x1afc1c880e88243))) (q (q (w 0x141c08840e980ce 0x95c23e4111880a 0x1a9a091c27d03aa 0x19c407481230222) (w 0x9f4008846f05ea 0x3a609086930082 0x3562da80d5013d 0x3a4048811d0d4d)) (q (w 0x106020827d0022 0x3a617a804b0ce1 0x402020c0410d41 0x9f422c83b10cee) (w 0x1a840a580408203 0x83 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,579421831705429227799002341408),(1,27202970889757340920266758),(3,1035946121862733938),(8,1117019715812196538),(10,261356964701471421821489153463310457626656),(11,1761313),(12,71032472544650382047158386),(13,9187564034427335008370),(14,61151262665766718341712733174892470352),(15,517972787999858726),(16,72542633564357355266506770),(17,1058472920454586482),(18,8670960626972531286130),(19,71032952232041246404968562),(21,6752269527285920596103),(22,968390482211733654),(24,680106769611423799),(25,1035946122064060530),(29,826975986208353579167042306118),(32,1117021915707867322),(33,1058472920454709362),(34,1044962121572868231),(35,35737349513248),(36,1116992769253400608),(37,62126769430560),(38,126456119214201),(39,14351814613166945730583),(40,9187564045424129581225),(41,465521978768795551508016021619),(42,13873068553793035894840),(43,9187564034427402395801),(45,792729753094307879),(52,508942495175147534),(53,6936868841790956772222886811451407),(54,9187564043225643098265),(56,116006262300722),(57,544985586650767392),(58,1572897),(59,1414163272303001611),(60,12952272918),(61,3283912300070531317766),(63,15975173128199684227086),(66,34456525938062699905761286),(67,4206321569051258912790),(68,986407080079278103),(69,819721656997380128),(72,8338914727845095194738),(73,534854782287988422920432197780),(74,32038231518424478720802822),(75,50029926727699),(76,8523413684433464967307),(77,11437499287489785290790),(78,1121528813870317749),(79,1020098864315165348949819490336),(80,1035949424760160412),(81,1103506163989913714),(85,124258908258418),(87,12766687287315840819219),(91,25993897478173524536410118),(92,69521277921717156292329494),(93,132506654998697),(98,2213875032562933694490),(99,9187455941986816770182),(100,11677204506),(101,48384350355478),(102,886458763679773548573985464342),(103,8670960626972396986483),(104,9187564043223495475315),(105,132506923409601),(106,1020098864315165348950557720608),(107,19109802600150887121537648772040097818),(108,157786093322272),(109,1121520566727778418),(110,119859249938454),(111,517970587902730272),(112,101716704370720),(113,4888642616120845792193195579605106),(114,544997681681260576),(115,162179173138438),(116,100612897775648),(120,50032141525021),(124,157236269940747),(126,2250764014361208225820),(127,1581102),(128,71032915284526946693070962),(129,986403774698618894),(130,52178486666293327997505573863945519126),(132,47832447057934),(134,8117553796211801292946),(135,544751652587908354480348020884),(136,475405548855157008036216037408),(137,75263602079690012673384598),(139,75264524642104469267742834),(140,12214525975),(141,8855473083357954695207),(146,3209985700643714891790),(148,4206335084793312657414),(151,106389936648022556309454871),(152,157240564908046),(159,2398342472750273396758),(161,3154378778),(162,767611684168065468537604784168),(164,74960263824607592638054423),(166,2398324453952643661847),(167,1441187618913443865),(170,56630687907854),(172,222104838832168),(173,119859251101728),(174,409875948293586967),(175,9150643533480057020530),(182,26296313472584309996175378),(185,32342197178946845208141834),(186,1044962122311065775),(187,30830781604984325685723142),(189,252565762649705129088590659594),(190,8892366585803186692230),(197,1612345298024603689),(198,75264524655623515695136942),(199,1121523315976634537),(200,34759827421229969580310534),(201,8523413684433464967302),(202,3210102802481504583694),(204,10552519497145680920598),(205,9187564043225643245683),(212,53175407677990017190723092099476340768),(215,17531343052985563827470346),(217,14905446625006609326090),(218,11806740428032691372064),(221,741813905227145153788513197739785239053280512398101463050),(222,47832447180832),(223,8154429269961918849171),(224,183623811121199),(225,9187559539076192723097),(230,193520154026016),(231,4243016879570935824406),(232,1121525515335147634),(233,1058470170803470504),(234,120410953375858),(235,1121528813870252205),(236,7969862735735947444372),(237,1080993118353334442),(238,1414234190802993194),(242,100617462112370),(243,28110587807869520008265734),(247,986403772484026382),(248,581898015048859899945064489075),(249,1058472913675935767),(258,1121528813870227631),(260,1121528812326477993),(261,8855274924974552252467),(264,132506990575792),(265,8892267487368991449224),(266,12281184282),(270,544971292731113504),(272,17833685210871661313736710),(274,3357699280767576850446),(275,62476170258213150600719049684406378540),(278,1117010367815032890),(279,972895731106128019),(280,91276150149420264703877134),(281,9187564045425672847533),(282,136905640812658),(283,6491118808599484406086204083363854),(284,1017931725836279922),(285,58030837683970552075911182),(287,100611421331488),(288,15705260107),(289,2029376059480614297610),(291,11437499269896189689875),(293,9187577559523090161840),(296,27204041035124439351820316),(297,9187564043225575891120),(298,64684246509222625532379201),(301,5167644686),(305,14315218387336159625248),(308,503677388429974213412066372579163946541100),(310,990912328974418034),(317,616567892599378012461369319538),(318,129208120270962),(320,972895730301067431),(328,30239724142617),(329,11806208973589042167833),(331,1053963273782313099),(333,55315034689386229911437448),(335,131956025802833),(337,136901614297260),(340,842271545871089778),(343,17833574512392270791196678),(346,616566985978867821882864173170),(356,481917599077490714),(357,183626025746446),(365,11806461178467179749408),(366,9150620994039631102016),(371,75264524642091273853288628),(372,15705333875),(377,1531950),(384,9187564043226314358899),(386,1441187618644951072),(387,134705409843314),(391,9150638968851158327395),(405,1053963273782337650),(407,891425031574052344718489354278),(412,136903225057395),(413,136903225057464),(414,1058472920589369458),(415,481918149437308975),(425,69823546729544850863652978),(429,9187446934790850691186),(430,105565599793213),(432,2250768520160596983833),(435,183624683593798),(445,1504258906229702670),(460,132506654941360),(462,1558374128561897564),(465,1058472919313989746),(467,1044962122311319761),(472,120410819158130),(477,193520221159456),(478,990912325082046578),(489,9187460449436949430387),(491,9187564043225978699891),(492,136905641074802),(495,106115221528733),(500,1540279456911474743),(523,1657386792259289136),(524,2147663886),(525,1117020815256895700),(526,1585333595462623264),(530,47834259308566),(533,1558304301049856059),(542,123323420500377219753050141),(543,50031738748950),(547,63779392602162),(548,157242712391702),(549,986407080079573106),(553,2398328957551801188366),(554,15436898419),(555,6174736416),(557,193521630511136),(561,224308023312483),(563,1117016966630621298),(565,30790016974870),(566,396360749821411350),(568,508942495779250208),(570,1121511768218574962),(571,48384350666807),(576,34456636623030742931537938),(579,33853797224871843798065196),(580,13208413748962376736809),(592,463901001343385614),(593,6490532023206920968054703158140934),(600,75264155639667351533183090),(602,1121528812863619241),(613,213311497658440),(614,132505983885488),(616,4464621020978478514208),(617,7464226349789387355817909219360840),(618,1080983769819512859),(619,413),(621,767614100285683728870908674075),(622,432),(623,420),(626,481918149437284378),(627,428),(632,424),(633,2147696662),(634,9187537010630480781426),(635,224306345467980),(636,9187564043225978830963),(639,986407080079966322),(643,7584022560),(644,112443752355270242096021554),(645,1121515066753458290),(647,4464621020428722692128),(648,56630755123222),(650,134704335847539),(653,5906235424),(654,1441187618846343197),(655,972895730301067417),(656,8671014676764995158130),(657,986407080079450226),(662,3408064),(665,66499000721085074328666226),(666,1121522765482598514),(667,414375148330893334),(669,105564793470998),(670,136905372631213),(671,9187464955233519591538),(672,4132358931477682290728),(673,1085496717980836020),(674,213856219643910),(677,213308745809960),(679,222652312666118),(680,224851335921670),(681,224853617901608),(682,3449143),(683,986406527370879090),(685,3547451),(686,986406526230118514),(688,1318502717786347765770225310580742),(689,1017933926738837618),(693,3514655),(694,50031738748942),(695,517946396431958042),(696,981884784526180375),(697,65289115477109534427873415),(698,1598813605334491183),(699,3186983),(700,846853145309220564801958363154),(701,292766415063482400),(704,3431499767861029175324),(707,3383599),(708,9150639005139001606187),(709,8892321555856307388570),(710,3154378774),(711,3547439),(715,11437526296992653131814),(716,213310893555784),(718,132506654941359),(720,35738154827808),(723,3547447),(725,13208332681418425950255),(728,16644751449),(731,102264782405665),(732,126454038577185),(734,3547457),(735,1035945574924869696),(738,333304858486767638),(741,181974812164168),(742,1121528812863414441),(744,1121520564311597170),(745,1121515066619011186),(746,3514703),(748,9187514494833447813320),(750,3449175),(751,26391433527334),(752,3514711),(753,463901001410535438),(755,9150666030035837517881),(757,3514715),(758,1085496717980950733),(760,35738154893344),(763,986403780672577675),(765,1085496717980688557),(768,3449191),(769,3481959),(770,517946946456313882),(774,3416427),(775,66527433523256),(776,12886179873),(777,1017933924591100018),(783,35737886392352),(784,1396163716999209010),(787,3449203),(788,67133519155187911042231414372339908647),(789,3506241),(791,11585073224686030372890),(794,1121515067424546930),(796,75264155635162102235725938),(797,1085496168627806416),(798,1058473471284396146),(799,58830449360938),(800,131954280898624),(804,15090724729618744590346),(809,9150620988537844391975),(810,8670956121169920614514),(812,131953878245434),(815,9150404801458388541468),(816,119859250954267),(817,126456722931745),(818,986362543550120025),(823,517973337956999210),(829,8634112154473641828406),(830,91277847448039477437923375),(849,981902378725490711),(868,14832836817),(872,2941215),(874,119311441690777),(875,193519952724033),(876,7121289988699447361689),(877,1035947773545725979),(879,4243233054552609906714),(880,517963990832963606),(881,7584055384),(882,3154329622),(884,101709188038688),(886,11585073225236054728730),(887,3547423),(888,11142297321521979711530),(893,10551947485561072607287),(894,981886985562406939),(896,1040450275608043655),(897,1121528812863561843),(898,11142315338119512449038),(899,1121528813870227632),(908,3514721),(909,3481935),(911,707150362641645626),(912,3416379),(914,8634112156672665083962),(915,12323411414226354020366),(918,3481903),(922,1121530462063755417),(927,136904835915888),(929,960749673774033640112840310822),(932,1771099121151471960078),(934,1035930179346415643),(940,8486484158686758821927),(945,1918659564040838266886),(946,11142315338119445266446),(948,1499182),(956,118211594494102),(958,120410617782426),(965,1121528813870252208),(968,193522167259168),(978,1288077325875019802),(979,13208413754460270772294),(980,1121523315976364201),(984,1044962122311319752),(985,1121530463808970968),(986,11585037213481465954351),(991,1062978719844090060),(992,1121528814205984976),(1000,120960977158227),(1001,1040449725516931207),(1002,1080993118353596618),(1003,9187564043226314358984),(1014,18438258805648117498970122),(1015,8892371093253520957623),(1017,127008761258150),(1021,1540287703315832914),(1023,1085496168560664777),(1024,120960977158219),(1025,121510733349021),(1027,132506923630797),(1028,1540294300318351379),(1031,136903762043084),(1035,1121523865061171353),(1037,9187564043226314375342),(1039,13577844094016550699079),(1041,7969817691493806317718),(1043,130306826453197),(1049,8670987639222433071242),(1050,4132304886632685076520),(1052,986399382491603098),(1054,1288077325875019790),(1058,1085496168627699915),(1072,224854087524358),(1073,1747432393037717551),(1074,222657211752454),(1075,1819489987075645487),(1078,106115557032093),(1079,119856968712225),(1081,1288079523354746894),(1090,1040449725651321031),(1092,183623408468015),(1093,11437499272096421175334),(1102,1058466873409249419),(1103,193521630543904),(1104,1085494518957547689),(1110,16174973137),(1111,13355929156955920621615),(1116,157233317101590),(1118,119311374590104),(1119,1581110),(1125,136354877808745),(1130,1058466323049701515),(1139,6125438744705404038538038238920710),(1140,869298093987987513),(1144,1121523315305357481),(1145,3506368),(1146,216198623187435542),(1150,213858971246598),(1151,1121530463808970936),(1152,4362567736),(1153,1085496717511073962),(1156,213858702778378),(1157,792729752825872427),(1160,1121528814205984849),(1161,2176950012070290743302),(1162,7504788693721075031186426613301288),(1163,8195009592078595304595239553302568),(1164,222654258888719),(1167,11585037196439035723823),(1168,1639371844329496620),(1171,1010267275345448851108805279782),(1173,157233317150742),(1174,508942496047685664),(1175,1121528813870317752),(1179,66196547657538609962229900),(1187,102265050841121),(1189,1288061931168702478),(1192,1288149352677900302),(1194,12886147105),(1196,1080990361923018823),(1197,1117012566838542363),(1199,16644243545),(1200,14631256091),(1203,128655343083563),(1204,1058470170803527819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568800,get4 s2568800 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568800 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x197c07786ed0d05 0xd7426e85f10ab6 0x39c0b7411d8d26 0x3cc38281830026) (w 0x19c2c6876501ee 0x99c2378015042a 0x1b143b484dd0b1e 0x4434984cf0842)) (q (w 0x560d486828027 0x96c07b80f30375 0x19c2c687650286 0x17cc2da8791002a) (w 0x163c26f855509ae 0x1b14349808b09ba 0x4c267846f0d7a 0x161c0f440138082))) (q (q (w 0x162403381ff01aa 0x5633886910d7e 0x1d9206ac0e50d1d 0x3cc0ff86b90376) (w 0x1e4411d825b01ee 0x11bc03382150b1a 0x135c2f984dd0b1e 0xbd4338801501aa)) (q (w 0x56009804108de 0x15dc47e81430289 0xb4c05881830a96 0xb6c09f888b05aa) (w 0x19fc2f3820b043a 0x137c2aa84d70b6a 0xda440f836681ab 0x47408a858081cb)))) (q (q (q (w 0x227c28383cb01ca 0xba400884210f22 0x175426b861d0be6 0x11bc02080d509ce) (w 0x4c00a86c50d26 0x1472009c6a10296 0x16d407782d7018a 0xa5c005401589ae)) (q (w 0x24aa06ac3bd018b 0xd4c05283ff01b2 0x200c22184450ef2 0x7543e980d5086a) (w 0x157405f864a81ab 0x17c407580ef0532 0x4c008835d042a 0x19c205fc6930d8a))) (q (q (w 0x10405f82f501aa 0x19c2020c0130022 0x1a4c23782f50222 0x10636280410d4e) (w 0x7bc05fc3910d81 0x52c02040d580ce 0xffc243860e8083 0xb4c38c844b0f22)) (q (w 0x240431581c9014a 0x1a0c147808b027e 0x396058813c81b3 0x1014020846f04a9) (w 0x1a9a073c6c50d4e 0xffc04441118aba 0x36414784d1027e 0x143c34140898d06))))) (q (q (q (q (w 0x1a4c04486a701ce 0x1b14009801108de 0x9da008c14b0082 0x443504013857e) (w 0x106025868e8023 0x4ec11b88fd10c5 0x17448586708113 0x3ec2b687b50ade)) (q (w 0x36626e855b0452 0x134a05bc293016d 0x141c44f8791080e 0x8fc35740e78722) (w 0x124357411d8d26 0x2240aa80b68093 0x19c1a180f701e6 0x19c4419858d0286))) (q (q (w 0x139c2b5845505ea 0x1adc00282670b1e 0x16d426e804d001a 0x20d2002c6c509ae) (w 0xb4c16a818302d6 0x1a0c11482db0b2e 0x14362808b0d6e 0x135c2da84cf0d26)) (q (w 0x1600884df0aaa 0x135c2f9861d01cd 0x129c35b86c50d82 0x1302002c0050022) (w 0x23f411d861503ee 0x18fc1b2814300ce 0xbd43388967115e 0x117c267804d001a)))) (q (q (q (w 0x14b430686b70d7a 0x3642ed83a4801b 0x58c05683c90aa6 0x13bc27582d305aa) (w 0x12240fa846b0c42 0x8a414782db1116 0x189c00686830116 0x137c2de85a70c02)) (q (w 0x1b1435e84dd08be 0x4400286930d6e 0x16c428f895e801b 0xfe2026c50707fe) (w 0x154052839b07fe 0xa3c23584ef09a2 0xc6402686830452 0x1b0422f88cb0f4e))) (q (q (w 0x18c435b86c50d7a 0x137c313860109ae 0x140088693001a 0x12b4490863e800b) (w 0x186431685090572 0x189c16982d50aa6 0x60c00f400d89be 0x17c430f800d0312)) (q (w 0x14350400d88be 0x6fc32a800a800b 0x119c4af866508d2 0x1df421a844308ae) (w 0x1fea026c1d504da 0x107421a842f0736 0x3ac02686a70b62 0x139c2f084d70be6)))))) (q (q (q (q (q (w 0x1b14077866d0d6e 0x4400289610d26 0x29405a8110809b 0x80c100856080ab) (w 0x852044c57b00c2 0x1cc357408b809a 0x1a4c362808b0d06 0x11a400c86d480e7)) (q (w 0x754048844b0ef2 0x2a433686a70cba 0x1a4c3418015016a 0x4404584f3014a) (w 0x16039804d000a 0x9200cc1030d7d 0x116c44f83ff086a 0x43448180a0804b))) (q (q (w 0x75400485570caa 0x1600286a08013 0x106c0cf404d8296 0xa840b8882307b6) (w 0xa6c0b0802b0432 0xe2c32080290426 0x4d4341837b05ba 0x144423b85d5014a)) (q (w 0x255434c814109ce 0x16fc353869f080a 0x1340088611002e 0x203c04e4005800a) (w 0x1f0405d84c302c2 0x8340ad401183ae 0x1bc09640298f16 0x66417380eb021e)))) (q (q (q (w 0x29412e83e109e6 0x66c1fb892f0f66 0x22b4273856b081a 0xae002833907ae) (w 0x1404274839f0d5d 0x13626f86270f66 0x117402683ff0a35 0xe2c01586a7074e)) (q (w 0xa600284910052 0x1efc0c784c502c1 0x74413e8543067a 0x13625a81168057) (w 0x58411a86e90a5d 0x75c3c580bb03ea 0x1be00280290922 0x99c17a80010ce1))) (q (q (w 0xf6429780e1056a 0xa4015806f115a 0x623780050922 0xa62b6800f0111) (w 0x1be2f7825b0881 0x13ca039c2030609 0x1abc34189610052 0x474014c6c10d26)) (q (w 0xa2c03940018002 0x22e03280e480e7 0x2762e6850b02c1 0x11d40f283f10505) (w 0x14440381610a56 0x6c0be809d101e 0x14d41c582f50a7a 0x130c24d835a8037))))) (q (q (q (q (w 0x14645684e109c6 0x16a003c0c1000d 0x18bc13881f50342 0x19c411480d70af6) (w 0x3ec02e81430d06 0x156c26f85550ada 0x129c34986af09ba 0x834028405b823a)) (q (w 0x1ec06540518a6a 0x14435380b5015e 0x17ac0e680f90116 0x139c2f9856b0bc2) (w 0x176344867309ae 0x2e203dc6fb0d05 0x139c2b5807b0d46 0xbdc02e80510d4e))) (q (q (w 0x16c002811d0002 0x14604486c08003 0x608e80010051 0x1a0c1ce80f902e5) (w 0x10fc2b585eb0d7a 0x4357869309ce 0x104427c4001823a 0xd44407402987ae)) (q (w 0xa421784310336 0x10b41c5884480b7 0x206c1f7805d83de 0x14541fb407b8922) (w 0x276383824b101e 0x11ec0ba802900f5 0x1eca014c49105d2 0xe9c36481ef060e)))) (q (q (q (w 0x1ee248863b0716 0x134183838b03dd 0x1043b4404d8f66 0xffc140847e8083) (w 0x17e40e086d70632 0xe2c00840a18bae 0x19c09d86ef0142 0x16c17a80eb0ce2)) (q (w 0x19c01440118922 0x4417481750ce2 0x8cc15140118922 0x19c11d81f501a2) (w 0xc0417482f50ce2 0x1434980010022 0xa63ea84308023 0x7fc20b807f0c45))) (q (q (w 0xe443b4805b80ce 0x28600284830e7e 0xd8c1a783cb0b95 0xe1436b83bb065a) (w 0x175c2fc80350382 0x40c1dc807f0016 0xbd4338806703fe 0x28402280bf0d82)) (q (w 0x425380110842 0x28600886c0808b 0x19c4050839100b5 0x11ea02dc48305ea) (w 0x1fc2eb81c10632 0x19c360839103fe 0x16c17481750ce2 0x2452022c011008a))))))) (q (q (q (q (q (q (w 0xb5415d809f0406 0x129c36081b505a6 0x44349846f0a32 0x137c31384d70b6a) (w 0x12ba02dc005042a 0x160435e834706d2 0x227c2008403057a 0x10843608507036a)) (q (w 0x3bc26b85f30b6a 0x183402d86a7042a 0x1a4c00080450a5a 0x24440f740118022) (w 0x19c41ad8067104e 0x1160ea82f50fde 0xd4a02dc0d50ed1 0x27e18883130822))) (q (q (w 0x140ea804500b5 0xc5c1d884b0808b 0x2c0bc83a30fe6 0x74c1a88357067a) (w 0x9f43d486130ba2 0x22f415288fe80b7 0x1ec418b804d060e 0x19c03d805d0656)) (q (w 0x16c24882f50ce2 0x1ffc026881a80bb 0xbd4338806700ba 0x1a4360404d80b6) (w 0xbd4338805b80ce 0x440228005009a 0xeac2ec40118002 0x1362088702808b)))) (q (q (q (w 0x3ac0fa84cd0b15 0x19c403381430476 0x134022831705ea 0x40088693000a) (w 0x1a627b845680bb 0x55203dc4f701bd 0x1a435b84351002 0x3ac07b864900d3)) (q (w 0x19c4033814304b6 0x1a9c273856b05ea 0x44000869300ba 0x28607486b280bb) (w 0x7dc32d80a70945 0x163411d81ff03f6 0x19c40e180670286 0x1426b85b505ea))) (q (q (w 0x29e008805d0082 0x4ec059886100f5 0x139c2b5825b0832 0x4541c68250815f) (w 0xc74404802100f6 0x942010c4e70bc2 0x17cc0108391087a 0x1842a8831d09ae)) (q (w 0xc7440480af00ca 0x1a9c05084e70bc2 0x108402e8041014e 0x13fa010c0110002) (w 0x30c06385c50632 0x15743be8343014a 0xb1a020c1d50866 0x11a4055821f12ce))))) (q (q (q (q (w 0x1c8406a81d50036 0x104075813b0aca 0x19c0ea800703de 0x218403440078d26) (w 0x163412d80eb0166 0x1a4c00386a70286 0x1417a867100ce 0x1e00080210022)) (q (w 0x94c04e82850061 0xbdc341820d01a2 0x412008c693000a 0x129c05a857b1256) (w 0x156c18082e90d06 0x137c26e856b0aaa 0x1a4c00886a709ce 0xe3421e4011800a))) (q (q (w 0x18403585510322 0x22c2018809084a 0xc7405a883d0f4a 0x17cc345867301be) (w 0x139c2f0856b09ae 0x3cc0c2816c8037 0x2d43d2809b0c42 0x1554273856b0452)) (q (w 0x7142d0402189be 0xd340b387ed035e 0x91433784ab003e 0x138c0b084bd0906) (w 0x83410482110a7a 0x1d0a00fc8ad03be 0x11c2c681fb009e 0x19c4033816b0942)))) (q (q (q (w 0x17b43468725003e 0x14643458673062e 0x115426f8601099e 0x69c134401f808a) (w 0x1adc337845f001a 0x1af426f86270c02 0x1a0c1068211097a 0x133c28c83170bda)) (q (w 0x128435b400d88aa 0x1a0c35e80318356 0x7c006867100ce 0x13402283170bda) (w 0x84341400d88aa 0x183400686a70036 0x400280110a5a 0x218409d400d800e))) (q (q (w 0x139c2b5808b0112 0x441e5806e8023 0x17cc283889f0112 0x15ac045801509ae) (w 0x1c341401189ce 0x1a4c00886c0802b 0x400680150842 0x18e410282f68023)) (q (w 0x14ca00ac09f03aa 0x1c7c0478537086a 0xf641a9877d01d6 0x13fc052847904f6) (w 0x754210844b0a46 0x3ac236401b8122 0x203c327877d0152 0x196400d83ff082a)))))) (q (q (q (q (q (w 0x2a00dc68303aa 0x224081401f8a7e 0x139c2b5808b0d82 0x1a0c00a801b03aa) (w 0x1400880070002 0x167429082b4802b 0x1c17b8491041a 0x6e00a80050022)) (q (w 0x106403280510d25 0x1a9c00d8683016a 0x28a00ac007002a 0x76439a83df08f2) (w 0x15c40b082b1102e 0xfdc1fd839b0856 0x17ac176863511e2 0x197200dc0a509ce))) (q (q (w 0x1af400d8041882a 0x1a4c03c81f30152 0x1a9c05a80788037 0xbb4024401b8036) (w 0x1a22024c01b008f 0xbb406e80490292 0x50c07f401b8036 0x6c026c6fd0093)) (q (w 0xac432e401b85da 0xe6c27685010a62 0x137c313804107ee 0x2d405486a7014a) (w 0x10600d822900f2 0xfdc0ec808d07a5 0x1a9c32783ff0562 0x29405a80a902ba)))) (q (q (q (w 0x6c020868900f2 0x98a020c0470037 0x52404b85450996 0x1e440e6808b01f2) (w 0x6c02086910d12 0x135c27385f30ad6 0xbb4026401b85da 0xf2c220401b8036)) (q (w 0x7241038507113e 0xcfc3b2870502ca 0x17bc2c8817b069e 0x218447e80f70b9e) (w 0x19c0a1825b1296 0x17cc2b5858f01fe 0x8a426b84e709ba 0x2d4210846f05f2))) (q (q (w 0x6c34980b1015a 0xfec1d588848083 0x10403c404787ee 0x157407580488083) (w 0x2d435380410036 0x6e45f8079014a 0x6ac31f855108c5 0x124c45080268083)) (q (w 0x11e36a8046804f 0x7a2024c415102d 0x13626e858f055e 0x7d40f081dd0619) (w 0x118412684ea809f 0x17fc0278705009a 0x26c0b4816510c2 0x189c2c7855b050a))))) (q (q (q (q (w 0x11ac09980f30aaa 0x8a437284df09ba 0x1a0c05a814108de 0x6c00b86a705da) (w 0xfa41b181e6809b 0x11dc371831b063e 0x14601f84e70bc2 0x14c41158501088d)) (q (w 0xf9418f82b10006 0x1440e083ff045a 0x139c2ea82cb007e 0xe440a385b70dca) (w 0x2d4026868f00ce 0x5c35382ed0d06 0x100411240038036 0x19c32c86e101ea))) (q (q (w 0x2d402680030dca 0x5c35382ed0d06 0x18a2001c0ff0036 0x21840d1854f0bfe) (w 0x247c03b82c101e6 0x137c31382290c0a 0xfe0b484dd0ab6 0xfc0e781330461)) (q (w 0x26c1778671009e 0x15542c7855b050a 0x50426f84dd08d6 0x8a400b86a7016a) (w 0x21ba01fc2ed0d06 0x3ec0b0886d0db2 0xfc00d404d8282 0x1f441f4403f88de)))) (q (q (q (w 0x178417487d7045a 0x3ac10d83991006 0x139c2b580b51172 0xbb434180170d4e) (w 0xfc4a382ef0ce2 0x15ca027c01b0006 0xf3c1ea893700b2 0x7c421783170016)) (q (w 0x3ac027889d019e 0x2d40a088031172 0xe642db82ef0ce2 0x139c2b580030436) (w 0x5c353803f128e 0x13e176801b0d06 0x1661ff806d0459 0x2d402786e10d11))) (q (q (w 0x16435382ed0d06 0x5c001803f0b6e 0x10042cc40038036 0xe6c18d83e9068e) (w 0xd0c2ed84330af2 0x5a402088fd10c2 0x4cc07b80f30eca 0x178435e80b501d6)) (q (w 0x1a9c26e858f09ce 0x2d43728421002e 0xc23780170d4e 0xbb400d86830ce2) (w 0x2d44b086e4807f 0x1a0c01f80170d4e 0xfe338801b05da 0x58c13b82bf03d9)))))))) (q (q (q (q (q (q (q (w 0xa41a883170fe6 0x155405a80eb0266 0x1a9c26e858f09be 0x19c405a88b9002e) (w 0x1a9c273856b04fa 0x6c0808683002e 0xa61768003007e 0xd0c18c80991065)) (q (w 0x135414f82cb0382 0x22e4338813301f6 0x2d4273856b0baa 0x5c35382ed0d06) (w 0xfc13e86710036 0xa617780290006 0xc5a013c27d004d 0x10613e81010bda))) (q (q (w 0x13406984c50f7d 0x125407188b90cc2 0x104273856b0a42 0x19c401f827d004e) (w 0x1a9c1768683016a 0xa4001801b002e 0x1ada001c69305de 0x8a436f84db02d6)) (q (w 0x15540d586830037 0xbb426e858f09be 0x9da013c6bd0006 0x5ac0fe81f90442) (w 0x1b0407b86b70cfa 0x163c26f85550d7a 0x18c3d280b509ba 0x19c4273856b107a)))) (q (q (q (w 0x7f40fc82208053 0x1a9c01488be807f 0x11a433880270122 0x9d2014c00305da) (w 0x19f40b581f511d2 0x4cc27282d10d6e 0x163c26f85550062 0xbb4341814109ba)) (q (w 0xa4018c683016a 0x11a417680910d4e 0x19c401386bd0006 0x6ac01f85de804f) (w 0x2c4137805f0d82 0x258427982c90276 0x1af445f84e70ad6 0x1a9a013c0270ce2))) (q (q (w 0x19c401380170062 0xbbc35e800305da 0x13ac1e483a4804f 0x71c04a402989de) (w 0x18142b780ad0072 0x10541fd400f801e 0x222416583190cb6 0x96c43085cf069e)) (q (w 0x29409b80b10152 0xc607b84e70baa 0xa2412680710031 0x222c0d181870ec6) (w 0x11840b584a10bc6 0xc42ff85db0052 0x3dc079813710c2 0x2c42108627094e))))) (q (q (q (q (w 0x9c2c680b50d4e 0x19c426f85550452 0xbbc338814305de 0x7d40ed830c8033) (w 0x68414281570bc6 0x136c44581370ae2 0x3ec36d875904ee 0x137c2aa867105da)) (q (w 0xc22a84dd0b1e 0x9c00c81430452 0x1bc200cc2ef0ce2 0x1632018c2bf007e) (w 0xe60a180eb00aa 0x11cc4ad84830091 0x9c448984650512 0xafc0d181fd0bfe))) (q (q (w 0x15c425085e310c2 0x155409b80b10d46 0x1d6436d84df0c02 0xfe07d82ed0006) (w 0x106413b80630061 0x1b6c26a8759007e 0x155417680fb01ee 0xc26e858f09be)) (q (w 0x129c00c80390286 0x661778671004e 0x1bf40338727113d 0x17540a1867101d6) (w 0x19c426b84e70be6 0x6417782ed0cfe 0x101402882ca8033 0x72013c6b30d6a)))) (q (q (q (w 0x24c017833b023e 0x10cc218883907fe 0xe44165834300a2 0x1acc2dc874d0562) (w 0x187434186a70282 0x5c27385d509ae 0x4cc075800305da 0x5ac00984a0803b)) (q (w 0x1a9c00e80268027 0x5c27385d50d06 0x4c099800305da 0x1a0c35380b50266) (w 0xbbc26f85550ce2 0x761768019002e 0x74013c0b50dc9 0x5c35382ef0ce2))) (q (q (w 0x7617680190d06 0x1a9c05a81330025 0x4c07f402f802e 0x1a9c05a81330db6) (w 0x137c2aa801d0d06 0xc1768019002e 0xbbc01386708027 0x1a0c00b86a70026)) (q (w 0x6a009c01905da 0x163c26f85550356 0x1aa200cc00309ba 0x3ac09b80550942) (w 0x6407d858d0037 0x19c40a180030356 0x6635e82ef117e 0xe941e283c708ad)))))) (q (q (q (q (q (w 0x61c0ac824d088e 0x12842f1888b0346 0x176c014846102d6 0x4dc430854f0bfe) (w 0x3dc07d82290162 0x137c313855501e6 0x9e2c68670803b 0x129c01380b50039)) (q (w 0xbbc33881430ce2 0xa24197401d8032 0x1804138818b02b2 0x68c30384df0aaa) (w 0x24242a78129057e 0x1543ac86a90036 0x2b407580fb01ee 0xc17680c90162))) (q (q (w 0x9c33884a7099e 0x4c00c82ef003a 0x1ada009c2ed0d06 0x137c2aa8683005e) (w 0x15ac45c800305da 0x2d4177867109ce 0xbb434180170d4e 0x9d2001c6930026)) (q (w 0x5ac0318277010a 0x153c0d94013806e 0x12842f1803d038a 0x6605680b1026e) (w 0x169c09c80130279 0xc7401d40138dde 0x100c2008391113e 0x761dc822e8037)))) (q (q (q (w 0x64a013c1df05ed 0x77c29d402983be 0xc60ef818c805f 0x1200bc0170d4d) (w 0x6c35340058006 0xc350401b804a 0x460018011004b 0x4401bc00300e9)) (q (w 0x258400784f28023 0x3e26e86ef12a2 0x1adc360801b0a0d 0x175426b85f3094e) (w 0xc000842109ce 0x6e01b80250022 0x36001800d0d09 0x203c3818045062d))) (q (q (w 0xe401086a68073 0x1400684550bda 0x8600180750036 0x84253800f0019) (w 0x3600180750036 0x260048033003d 0x1a9c35b80b5010d 0x6c2108009001f)) (q (w 0x53a002c00d000a 0x16d432e828d06c2 0x94349800509ae 0x140008024800b) (w 0x1600180750006 0x141338003004d 0x260cd83f6800b 0xc00280150d41))))) (q (q (q (q (w 0xc00a4005806e 0x5620a801c801b 0x42108091001d 0x9400882670006) (w 0x94006800508d2 0xc0038683006e 0x60018075004a 0xbcc0004003856e)) (q (w 0x1e0db8000800b 0x2006c2a90001 0x41c000400f8216 0x6e16780008023) (w 0x200ec2f10001 0xbac000401f859a 0x9617080008043 0x2013c5f70001))) (q (q (w 0xc07e403791aa 0xee4b480008073 0x201ec5fb0001 0x1124000403f8472) (w 0x602980008083 0x120200cc0030031 0xc00940458006 0x20c33d84ee8007)) (q (w 0x1ad2009c0ad0102 0x65433a4049861e 0x13635380670b7e 0x6620c80190275) (w 0x2027c04b0ce9 0x1bc447381a100fa 0xa1c03186b702d6 0x11c4039807f05a2)))) (q (q (q (w 0x137435081ff125a 0x13c439684d70b6a 0x8400286c1009e 0x15a000c02100ea) (w 0x195c353804f8566 0x139c2b5801880a3 0x14029c0670033 0x1a0c35b8057894e)) (q (w 0x88c144827080b3 0x153c244815880bb 0x2c40d681a508be 0x106425080190026) (w 0x17431384f10c06 0x19c26f855502d6 0x1544493405d800a 0x4c0588189035a))) (q (q (w 0x189c20c85e30942 0x180c0b5847309be 0x1aec033801389e2 0x14267805d0092) (w 0x16434180498d6e 0x2a4028405d8002 0x139c2b58419107a 0x1402b816100ce)) (q (w 0x1154000805d007a 0x6422f801280a3 0x4e28c84cf00ce 0x17402886b7000a) (w 0x1502028c6830002 0x128417f8187038a 0x88c03384cf0bc6 0x2d40b5827504ee))))))) (q (q (q (q (q (q (w 0x137c2aa80170d06 0x843314017800a 0x60288001002e 0x84360804b0d41) (w 0x1cb40f44017800a 0x2b4123404b89e2 0x6b40b2824280a3 0x12c0f58419034a)) (q (w 0x1403384f10e5a 0x544089404b848a 0x195c07684150cce 0x29405489090d4e) (w 0x15ac20c883d0276 0x14448c405789ce 0x219c431805703c6 0x12402580210d32))) (q (q (w 0x155400b8001048a 0x164358800509be 0x5c00980488003 0x1a0c002800100b2) (w 0x4e01080748003 0x50c00240018002 0x6000804981d6 0x9d2025c0cd07d9)) (q (w 0x5340f5405183c6 0x16608486a680af 0x2202ec0210d41 0x29405a86a7082a) (w 0x2614884190ca2 0x15c0fa82530139 0x137420c858f014a 0x840048059000a)))) (q (q (q (w 0x9bc2774009800a 0x11740d0839b03da 0x163c2f689030efa 0x17e26f862709ba) (w 0x1402f80470cb9 0x88c48b405f814a 0x3c443282db0072 0x7ec02f86af0d8a)) (q (w 0x4ec02b80eb03ee 0x15ac2de858f0c4e 0x137426f80a90162 0x11bc002841909ce) (w 0x1740048059094e 0x1403380170002 0x2c01a89088013 0xffc20387010b32))) (q (q (w 0x19742378791044e 0xd7c3be83b90152 0x197405284cf008e 0x3e40bb40358152) (w 0x9043578889070a 0x8740fb80348073 0x139c38c8005051e 0xe402e84d70c62)) (q (w 0x20f42ea846f0d8a 0x106405880ad000a 0x139c2b5813b01d6 0x20f435380050062) (w 0x19c17484e70ad6 0x240028001002e 0x6009801d0d06 0x1e00380250035))))) (q (q (q (q (w 0x114a004c31d0095 0xbc002401380ce 0x6e2c68004802f 0x96350805b0009) (w 0x240a001c00309b9 0x7542ae802d003e 0x1a0c054865c803f 0x744aa80050b1a)) (q (w 0x140338102805b 0xb6010802c8063 0x4ba004c0090009 0xc002403584b6) (w 0x1df431c40038002 0x11e000809f03aa 0x158c01180370019 0x12e000827d03aa))) (q (q (w 0x12c3538119002d 0x1b442d54017803a 0x19c4ac86b3107a 0x119414385748097) (w 0x40a02bc1250e92 0x14033804d0736 0x1a9c05a801a809b 0x12c05a805680b3)) (q (w 0x434e80670236 0xdc005404b800a 0xb429f81d5002a 0x2435b40578002) (w 0x159c2aa85dd0c02 0x2635380b50082 0x74341801700ae 0x75401886c08083)))) (q (q (q (w 0x194c47a40318002 0x1340ff8013051e 0x12c3538005016a 0x5c25380310d4e) (w 0x7a009c6830082 0x2c29180bd081e 0x40ea8033006e 0x5c0098059005a)) (q (w 0xaa009c01d0d06 0x14c34c40178002 0x14c354401f8cea 0x12400386668057) (w 0x129c00c887302c2 0x19c00288f30ad6 0x2941fb84f50056 0x105402785d30036))) (q (q (w 0x9400b8001005a 0x16400284a70026 0x1c6c44440078d06 0x18f40b182770b46) (w 0xd0c0b0821f092a 0xfcc01d815f0156 0x294014800b0632 0x140218023007e)) (q (w 0x4e000827d007a 0x4c00bc1bd0d4d 0x1a0c0038025000a 0x5ac02285968027) (w 0x7dc0fd86b70033 0x8742f88555015a 0x1b1414784df0036 0x7c3418001000a)))))) (q (q (q (q (w 0x1c00984a7000a 0xe00186b6800f 0x1e03a801d000d 0x54023800f0015) (w 0x2e000802d0a7e 0x3e35380b5005d 0x2e002800b002d 0x314013836d0899)) (q (w 0x75400a8563001a 0x406d802d0a7e 0x2600584690012 0x2400880550005) (w 0x1a0c003800b0002 0xc6412088888007 0x105400d80a507f6 0x14278871b005a))) (q (q (w 0x1a0c02c8003000e 0x19c01a802e8007 0x152004c4d70be6 0x401780670262) (w 0x1a0c00288f30ad6 0x1a7c00486968017 0x2b438d80388013 0xf8c03384f10162)) (q (w 0x14479856b0b1a 0x3c003800b08de 0x12003c683000a 0x2600580030012) (w 0x12005c0510831 0x1adc2aa80010032 0x7dc0fd800b015a 0x1b14147821d05b6)))) (q (w 0x155426b85b50012 0xc003800509be 0x8403a801d0d06 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h62 h72 h79 h95 h97 h103 h112 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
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
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u39 := (R (R (R Z4113 u62 62) u103 103) u126 126)
  have u48 := (R (R (R Z4140 u62 62) u112 112) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2568800 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1197,(R u48 Z2224 48),Z3787⟩,⟨(R u1 Z420 1),(R u95 Z1384 95),(R (R Z2646 u119 119) u123 123),Z4048⟩,⟨Z651,(R Z1629 u31 31),Z2965,Z651⟩,⟨Z970,(R u39 Z1971 39),Z3517,Z970⟩⟩,⟨⟨(R u65 Z127 65),Z1236,Z2276,Z3830⟩,⟨(R Z509 u66 66),Z1428,(R Z2696 u114 114),(R (R Z4078 u62 62) u126 126)⟩,⟨Z716,(R Z1770 u33 33),(R Z3093 u59 59),Z716⟩,⟨Z1023,Z2077,Z3575,Z1023⟩⟩,⟨⟨(R u65 Z225 65),(R Z1286 u81 81),(R Z2354 u62 62),Z3882⟩,⟨Z554,(R (R Z1469 u31 31) u61 61),(R (R Z2779 u50 50) u62 62),(R (R Z4164 u62 62) u126 126)⟩,⟨Z777,Z1850,(R u63 Z3273 63),Z777⟩,⟨(R Z1070 u81 81),(R Z2114 u97 97),Z3632,(R Z1070 u81 81)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u82 Z1332 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3945⟩,⟨Z612,Z1534,(R (R Z2909 u119 119) u128 128),Z612⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1906 34),Z3445,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1130,(R u98 Z2163 98),Z3722,Z1130⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1215,(R u48 Z2240 48),Z3794⟩,⟨(R u65 Z437 65),Z1398,Z2656,Z4055⟩,⟨Z663,(R u95 Z1637 95),(R (R Z2991 u50 50) u62 62),Z663⟩,⟨(R u18 Z983 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3538,(R u18 Z983 18)⟩⟩,⟨⟨(R u72 Z172 72),Z1248,(R (R Z2300 u47 47) u61 61),Z3847⟩,⟨(R u15 Z518 15),Z1433,Z2710,Z4127⟩,⟨Z720,(R (R Z1794 u97 97) u103 103),Z3113,Z720⟩,⟨Z1037,(R Z2089 u33 33),Z3589,Z1037⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1293 18),(R (R Z2378 u112 112) u126 126),Z3886⟩,⟨(R Z564 u79 79),(R u95 Z1475 95),Z2795,(R Z564 u79 79)⟩,⟨(R u48 (R u15 Z784 15) 48),(R u39 Z1866 39),Z3319,(R u48 (R u15 Z784 15) 48)⟩,⟨(R u18 Z1087 18),(R u34 Z2125 34),Z3644,(R u18 Z1087 18)⟩⟩,⟨⟨(R u72 Z329 72),Z1343,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3957⟩,⟨Z617,(R Z1551 u126 126),(R (R Z2933 u59 59) u61 61),Z617⟩,⟨Z934,(R u34 Z1922 34),Z3464,Z934⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2193 u47 47) u59 59),Z3738,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1223,Z2257,Z3806⟩,⟨(R u65 Z446 65),Z1403,Z2678,Z4063⟩,⟨(R Z668 u79 79),(R u98 Z1735 98),Z3007,(R Z668 u79 79)⟩,⟨(R u82 Z999 82),(R u48 (R u39 Z2019 39) 48),Z3545,(R u82 Z999 82)⟩⟩,⟨⟨Z187,Z1265,(R (R Z2326 u111 111) u125 125),Z3858⟩,⟨(R u15 Z529 15),Z1439,(R (R Z2726 u55 55) u61 61),Z4153⟩,⟨(R u15 Z725 15),(R u34 Z1813 34),(R (R Z3120 u123 123) u128 128),(R u15 Z725 15)⟩,⟨(R Z1046 u17 17),Z2096,Z3603,(R Z1046 u17 17)⟩⟩,⟨⟨Z244,(R u82 Z1316 82),(R u48 Z2448 48),Z3925⟩,⟨Z597,Z1500,Z2878,Z597⟩,⟨(R u72 Z814 72),Z1886,Z3327,(R u72 Z814 72)⟩,⟨(R u82 Z1107 82),(R u98 Z2148 98),Z3680,(R u82 Z1107 82)⟩⟩,⟨⟨(R u72 Z400 72),(R (R Z1363 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),(R (R Z4033 u62 62) u126 126)⟩,⟨(R u15 Z622 15),(R u127 (R u95 Z1592 95) 127),Z2946,(R u15 Z622 15)⟩,⟨Z951,(R u98 Z1938 98),Z3489,Z951⟩,⟨(R u95 Z1166 95),Z2200,Z3756,(R u95 Z1166 95)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u72 Z1227 72),Z2269,Z3817⟩,⟨(R u65 Z452 65),Z1413,Z2682,Z4073⟩,⟨Z703,Z1746,Z3071,Z703⟩,⟨(R u82 Z1010 82),(R u72 Z2056 72),Z3559,(R u82 Z1010 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1280,(R u48 Z2331 48),Z3868⟩,⟨Z542,Z1452,(R Z2751 u125 125),Z4158⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1836 98),(R u63 Z3269 63),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1059,Z2103,Z3617,Z1059⟩⟩,⟨⟨(R u72 Z287 72),(R u82 Z1325 82),(R u48 (R Z2459 u47 47) 48),Z3935⟩,⟨Z605,(R Z1525 u62 62),(R Z2884 u55 55),Z605⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1899 u97 97) u103 103),Z3337,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1119 82),(R u98 Z2157 98),Z3697,(R u82 Z1119 82)⟩⟩,⟨⟨(R u72 Z404 72),(R u95 Z1368 95),Z2623,Z4040⟩,⟨(R u15 Z633 15),Z1606,(R (R Z2959 u123 123) u125 125),(R u15 Z633 15)⟩,⟨Z963,(R u98 Z1949 98),Z3496,Z963⟩,⟨Z1186,(R Z2220 u123 123),Z3764,Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1200,(R u48 Z2228 48),Z3789⟩,⟨(R u1 Z421 1),(R Z1391 u123 123),Z2647,(R (R Z4049 u62 62) u126 126)⟩,⟨Z652,(R Z1630 u31 31),Z2968,Z652⟩,⟨(R u18 Z971 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3521,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1239,Z2285,Z3832⟩,⟨(R Z510 u66 66),Z1429,(R Z2697 u114 114),Z4114⟩,⟨Z717,Z1780,(R Z3094 u59 59),Z717⟩,⟨Z1025,Z2080,Z3577,Z1025⟩⟩,⟨⟨(R u65 Z226 65),(R Z1287 u81 81),Z2362,Z3883⟩,⟨Z558,(R (R Z1470 u31 31) u61 61),Z2782,(R (R Z4166 u62 62) u126 126)⟩,⟨(R u15 Z778 15),Z1852,(R u63 (R u48 Z3274 48) 63),(R u15 Z778 15)⟩,⟨(R Z1072 u81 81),(R Z2115 u97 97),Z3635,(R Z1072 u81 81)⟩⟩,⟨⟨(R u15 Z317 15),(R u82 Z1334 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3946⟩,⟨Z613,Z1538,(R (R Z2910 u119 119) u128 128),Z613⟩,⟨Z917,(R u34 Z1910 34),Z3460,Z917⟩,⟨Z1135,Z2170,Z3724,Z1135⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u72 Z1216 72),(R u48 Z2242 48),Z3800⟩,⟨(R u65 Z440 65),Z1399,(R Z2670 u50 50),Z4059⟩,⟨Z664,(R u95 Z1638 95),Z2994,Z664⟩,⟨(R u18 Z985 18),Z2011,Z3539,(R u18 Z985 18)⟩⟩,⟨⟨Z175,Z1251,(R (R Z2302 u47 47) u61 61),Z3848⟩,⟨(R u15 Z519 15),Z1436,(R (R Z2721 u55 55) u61 61),Z4129⟩,⟨Z721,(R (R Z1795 u97 97) u103 103),Z3117,Z721⟩,⟨Z1038,Z2091,Z3591,Z1038⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1299 18),(R (R Z2379 u112 112) u126 126),Z3918⟩,⟨Z593,(R u95 Z1484 95),(R (R Z2804 u114 114) u126 126),Z593⟩,⟨(R u48 (R u15 Z787 15) 48),(R u39 Z1867 39),Z3321,(R u48 (R u15 Z787 15) 48)⟩,⟨(R u18 Z1089 18),(R u34 Z2128 34),Z3661,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1344,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3959⟩,⟨Z618,(R u127 (R u95 Z1583 95) 127),(R (R Z2934 u59 59) u61 61),Z618⟩,⟨Z935,(R u98 Z1932 98),Z3465,Z935⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2195 u47 47) u59 59),Z3739,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u72 Z1224 72),Z2258,Z3809⟩,⟨(R u65 Z447 65),Z1406,Z2679,(R (R Z4064 u62 62) u126 126)⟩,⟨(R Z670 u79 79),(R u98 Z1736 98),(R (R Z3012 u114 114) u126 126),(R Z670 u79 79)⟩,⟨(R u82 Z1000 82),(R u48 Z2025 48),Z3546,(R u82 Z1000 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1268,(R (R Z2328 u111 111) u125 125),Z3860⟩,⟨(R u15 Z530 15),Z1440,(R (R Z2747 u119 119) u125 125),Z4154⟩,⟨(R u15 Z726 15),(R u98 Z1826 98),(R Z3121 u123 123),(R u15 Z726 15)⟩,⟨(R Z1048 u17 17),Z2097,Z3613,(R Z1048 u17 17)⟩⟩,⟨⟨(R u72 Z275 72),(R u82 Z1319 82),(R u48 Z2453 48),Z3929⟩,⟨Z599,Z1501,(R Z2880 u55 55),Z599⟩,⟨Z815,Z1887,Z3328,Z815⟩,⟨(R u82 Z1109 82),(R u98 Z2151 98),Z3684,(R u82 Z1109 82)⟩⟩,⟨⟨(R u72 Z401 72),(R (R Z1364 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z4034⟩,⟨(R u15 Z630 15),(R u127 (R u95 Z1594 95) 127),Z2947,(R u15 Z630 15)⟩,⟨Z952,(R u98 Z1942 98),Z3491,Z952⟩,⟨(R Z1178 u119 119),Z2211,Z3758,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u72 Z1228 72),(R Z2270 u112 112),Z3823⟩,⟨Z486,Z1423,Z2690,Z4074⟩,⟨Z713,(R u39 Z1751 39),Z3085,Z713⟩,⟨(R u82 Z1011 82),Z2064,Z3560,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1282 u81 81),(R u48 Z2333 48),Z3875⟩,⟨Z546,Z1453,(R (R Z2752 u119 119) u125 125),Z4160⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1837 98),(R u63 (R u48 Z3270 48) 63),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1064,Z2106,Z3618,Z1064⟩⟩,⟨⟨(R u72 Z288 72),(R u82 Z1328 82),(R u48 (R Z2460 u47 47) 48),Z3936⟩,⟨Z606,(R Z1526 u62 62),Z2898,Z606⟩,⟨(R u82 Z906 82),(R (R Z1900 u97 97) u103 103),Z3339,(R u82 Z906 82)⟩,⟨(R u82 Z1120 82),(R u98 Z2158 98),Z3706,(R u82 Z1120 82)⟩⟩,⟨⟨(R u72 Z405 72),Z1370,(R (R Z2641 u119 119) u123 123),Z4044⟩,⟨(R u15 Z634 15),Z1617,(R (R Z2960 u123 123) u125 125),(R u15 Z634 15)⟩,⟨(R Z964 u81 81),(R u98 Z1950 98),Z3498,(R Z964 u81 81)⟩,⟨Z1187,(R (R Z2221 u111 111) u123 123),Z3765,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1205 u8 8),(R u48 Z2229 48),Z3792⟩,⟨(R u1 Z423 1),Z1394,Z2652,Z4050⟩,⟨Z653,(R Z1631 u31 31),Z2969,Z653⟩,⟨(R u18 Z972 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3524,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1242,(R (R Z2297 u47 47) u61 61),Z3835⟩,⟨Z512,Z1430,(R Z2699 u114 114),Z4120⟩,⟨Z718,Z1781,(R Z3096 u59 59),Z718⟩,⟨Z1027,(R Z2086 u33 33),Z3578,Z1027⟩⟩,⟨⟨(R u65 Z231 65),Z1288,Z2364,Z3884⟩,⟨(R Z559 u79 79),(R (R Z1471 u31 31) u61 61),Z2783,(R (R Z4167 u62 62) u126 126)⟩,⟨(R u15 Z780 15),(R u39 Z1854 39),Z3317,(R u15 Z780 15)⟩,⟨(R u18 Z1077 18),(R u34 Z2119 34),Z3639,(R u18 Z1077 18)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1337,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3951⟩,⟨Z614,Z1540,Z2912,Z614⟩,⟨Z922,(R u34 Z1911 34),Z3462,Z922⟩,⟨Z1141,Z2172,Z3733,Z1141⟩⟩⟩,⟨⟨⟨Z88,(R u72 Z1218 72),Z2252,Z3803⟩,⟨(R u65 Z441 65),Z1400,(R Z2671 u50 50),Z4060⟩,⟨(R Z665 u79 79),(R Z1658 u128 128),Z2995,(R Z665 u79 79)⟩,⟨(R u82 Z997 82),(R u48 (R u39 Z2013 39) 48),Z3540,(R u82 Z997 82)⟩⟩,⟨⟨(R u72 Z184 72),(R Z1259 u17 17),(R (R Z2323 u111 111) u125 125),Z3849⟩,⟨(R u15 Z524 15),Z1437,(R (R Z2722 u55 55) u61 61),Z4131⟩,⟨Z722,(R u34 Z1801 34),(R (R Z3118 u123 123) u128 128),Z722⟩,⟨Z1039,Z2093,Z3596,Z1039⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1303 18),(R (R Z2381 u112 112) u126 126),Z3923⟩,⟨Z594,(R u95 Z1487 95),(R (R Z2805 u114 114) u126 126),Z594⟩,⟨(R u48 Z793 48),(R u39 Z1868 39),Z3324,(R u48 Z793 48)⟩,⟨(R u18 Z1094 18),(R u34 Z2134 34),Z3668,(R u18 Z1094 18)⟩⟩,⟨⟨(R u72 Z391 72),Z1349,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3960 u62 62) u126 126)⟩,⟨(R u15 Z620 15),(R u127 (R u95 Z1586 95) 127),(R (R Z2935 u59 59) u61 61),(R u15 Z620 15)⟩,⟨(R Z940 u17 17),(R u98 Z1936 98),Z3467,(R Z940 u17 17)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3745,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u72 Z1225 72),Z2259,Z3810⟩,⟨(R u65 Z449 65),Z1407,Z2680,Z4068⟩,⟨Z671,(R u98 Z1739 98),(R (R Z3016 u114 114) u126 126),Z671⟩,⟨(R u82 Z1007 82),(R u48 Z2028 48),Z3547,(R u82 Z1007 82)⟩⟩,⟨⟨Z194,Z1271,Z2329,Z3861⟩,⟨(R u15 Z531 15),Z1441,(R (R Z2748 u119 119) u125 125),Z4156⟩,⟨(R u15 Z729 15),(R u98 Z1827 98),(R (R Z3122 u123 123) u128 128),(R u15 Z729 15)⟩,⟨Z1057,Z2100,Z3614,Z1057⟩⟩,⟨⟨Z281,(R u82 Z1322 82),(R u48 (R Z2456 u47 47) 48),Z3930⟩,⟨Z600,Z1502,(R Z2881 u55 55),Z600⟩,⟨(R u72 Z817 72),Z1888,Z3333,(R u72 Z817 72)⟩,⟨(R u82 Z1113 82),(R u98 Z2152 98),Z3686,(R u82 Z1113 82)⟩⟩,⟨⟨(R u72 Z402 72),(R (R Z1366 u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z4035⟩,⟨(R u15 Z631 15),(R u127 (R u95 Z1597 95) 127),Z2948,(R u15 Z631 15)⟩,⟨Z961,(R u98 Z1943 98),Z3493,Z961⟩,⟨Z1182,(R (R Z2217 u111 111) u123 123),Z3762,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1230,(R Z2271 u112 112),Z3826⟩,⟨Z497,Z1424,Z2691,Z4075⟩,⟨Z714,(R u39 Z1763 39),Z3091,Z714⟩,⟨(R u82 Z1012 82),Z2067,Z3572,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1283 u81 81),(R u48 Z2342 48),Z3880⟩,⟨Z547,Z1455,Z2753,(R (R Z4161 u62 62) u126 126)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1839 98),(R u63 Z3271 63),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1065,Z2109,Z3619,Z1065⟩⟩,⟨⟨Z300,(R u82 Z1329 82),Z2488,(R (R Z3939 u62 62) u126 126)⟩,⟨Z607,Z1529,(R (R Z2906 u119 119) u128 128),Z607⟩,⟨(R u82 Z907 82),(R (R Z1901 u97 97) u103 103),Z3341,(R u82 Z907 82)⟩,⟨(R u82 Z1121 82),(R u98 Z2160 98),Z3719,(R u82 Z1121 82)⟩⟩,⟨⟨Z406,(R u95 Z1372 95),(R (R Z2642 u119 119) u123 123),Z4045⟩,⟨Z643,Z1620,(R (R Z2961 u123 123) u125 125),Z643⟩,⟨(R Z966 u81 81),(R u39 Z1962 39),Z3500,(R Z966 u81 81)⟩,⟨Z1189,(R (R Z2222 u111 111) u123 123),Z3773,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1208 u8 8),(R u48 Z2235 48),Z3793⟩,⟨(R u1 Z424 1),Z1395,Z2655,Z4054⟩,⟨Z654,(R u95 Z1634 95),(R (R Z2990 u50 50) u62 62),Z654⟩,⟨(R u18 Z981 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3536,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1247,(R (R Z2299 u47 47) u61 61),Z3837⟩,⟨(R u15 Z517 15),Z1432,Z2700,(R (R Z4123 u62 62) u126 126)⟩,⟨Z719,Z1792,Z3111,Z719⟩,⟨Z1032,(R Z2088 u33 33),Z3579,Z1032⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1290 18),(R (R Z2376 u112 112) u126 126),Z3885⟩,⟨(R Z560 u79 79),(R (R Z1473 u31 31) u61 61),Z2789,(R Z560 u79 79)⟩,⟨(R u48 (R u15 Z781 15) 48),(R u39 Z1855 39),Z3318,(R u48 (R u15 Z781 15) 48)⟩,⟨(R u18 Z1081 18),(R u34 Z2122 34),Z3641,(R u18 Z1081 18)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1341,Z2525,Z3955⟩,⟨Z616,(R Z1548 u126 126),Z2932,Z616⟩,⟨Z926,(R u34 Z1916 34),Z3463,Z926⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),Z3735,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u72 Z1222 72),Z2253,Z3805⟩,⟨(R u65 Z443 65),Z1401,(R Z2673 u50 50),Z4061⟩,⟨(R Z667 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3001,(R Z667 u79 79)⟩,⟨(R u82 Z998 82),(R u48 (R u39 Z2016 39) 48),Z3543,(R u82 Z998 82)⟩⟩,⟨⟨(R u72 Z185 72),(R Z1260 u17 17),(R (R Z2325 u111 111) u125 125),Z3854⟩,⟨(R u15 Z525 15),Z1438,(R (R Z2724 u55 55) u61 61),(R (R Z4132 u62 62) u126 126)⟩,⟨Z723,(R u34 Z1802 34),(R (R Z3119 u123 123) u128 128),Z723⟩,⟨(R Z1044 u17 17),Z2094,Z3602,(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1306 18),(R u48 Z2446 48),Z3924⟩,⟨Z595,(R Z1498 u125 125),Z2859,Z595⟩,⟨(R u48 Z796 48),(R Z1877 u33 33),Z3325,(R u48 Z796 48)⟩,⟨(R u82 Z1103 82),(R u98 Z2145 98),Z3670,(R u82 Z1103 82)⟩⟩,⟨⟨(R u72 Z394 72),Z1355,Z2594,Z4032⟩,⟨(R u15 Z621 15),(R u127 (R u95 Z1588 95) 127),(R (R Z2938 u59 59) u61 61),(R u15 Z621 15)⟩,⟨(R Z941 u17 17),(R u98 Z1937 98),Z3488,(R Z941 u17 17)⟩,⟨(R u95 Z1157 95),Z2198,Z3749,(R u95 Z1157 95)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1226,Z2265,Z3813⟩,⟨(R u65 Z450 65),Z1412,Z2681,Z4069⟩,⟨Z701,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3017 u114 114) u126 126),Z701⟩,⟨(R u82 Z1009 82),(R u72 Z2053 72),Z3553,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1277,(R u48 Z2330 48),Z3866⟩,⟨Z536,Z1447,(R (R Z2750 u119 119) u125 125),(R (R Z4157 u62 62) u126 126)⟩,⟨(R u15 Z735 15),(R u98 Z1828 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u15 Z735 15)⟩,⟨Z1058,Z2102,Z3616,Z1058⟩⟩,⟨⟨Z282,(R u82 Z1323 82),(R u48 (R Z2458 u47 47) 48),Z3934⟩,⟨Z601,Z1503,(R Z2883 u55 55),Z601⟩,⟨(R u72 Z820 72),Z1898,Z3335,(R u72 Z820 72)⟩,⟨(R u82 Z1115 82),(R u98 Z2154 98),Z3688,(R u82 Z1115 82)⟩⟩,⟨⟨(R u72 Z403 72),(R (R Z1367 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z4039⟩,⟨(R u15 Z632 15),(R u95 (R Z1600 u79 79) 95),Z2958,(R u15 Z632 15)⟩,⟨Z962,(R u98 Z1948 98),Z3495,Z962⟩,⟨Z1184,(R (R Z2219 u111 111) u123 123),Z3763,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1235,(R Z2275 u112 112),Z3829⟩,⟨Z498,Z1427,Z2692,Z4077⟩,⟨Z715,(R u39 Z1764 39),(R Z3092 u59 59),Z715⟩,⟨Z1021,Z2076,Z3574,Z1021⟩⟩,⟨⟨(R u1 Z212 1),(R Z1285 u81 81),(R u48 Z2344 48),Z3881⟩,⟨Z548,Z1464,(R (R Z2778 u50 50) u62 62),Z4163⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1841 98),(R u63 (R u48 Z3272 48) 63),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1069,(R Z2112 u97 97),Z3620,Z1069⟩⟩,⟨⟨(R u15 Z314 15),(R u82 Z1331 82),Z2499,Z3944⟩,⟨Z611,Z1532,(R (R Z2907 u119 119) u128 128),Z611⟩,⟨(R u82 Z910 82),Z1905,Z3424,(R u82 Z910 82)⟩,⟨Z1129,(R u98 Z2161 98),Z3721,Z1129⟩⟩,⟨⟨(R u1 Z417 1),(R u95 Z1379 95),(R (R Z2645 u119 119) u123 123),Z4046⟩,⟨Z650,Z1623,(R (R Z2964 u123 123) u125 125),Z650⟩,⟨(R Z969 u81 81),(R u39 Z1965 39),Z3505,(R Z969 u81 81)⟩,⟨Z1191,Z2223,Z3774,Z1191⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
