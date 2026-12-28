import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2095307 : Store4 := (node (node (node (node (node (lf 155655) (lf 12685107357) (lf 1594329250314862626) (lf 102264782405656)) (node (lf 5570256915) (lf 50033081294923) (lf 1135043461982748884) (lf 15704809578)) (node (lf 86441664369572614550798358) (lf 12470404363979179180050) (lf 3350935) (lf 14362124374)) (node (lf 7315365933) (lf 999920078253801626) (lf 3490139) (lf 7315365933))) (node (node (lf 2617368583) (lf 12617973936) (lf 135255501095078) (lf 95667980976156)) (node (lf 47830836371475) (lf 5436448843) (lf 113643749955258445950943288) (lf 117659958689846)) (node (lf 53328528793617) (lf 48934106587159) (lf 3440927) (lf 16242180192)) (node (lf 32439284441139) (lf 105181121531399715324264476) (lf 3244397) (lf 32439284441139))) (node (node (lf 13624369291) (lf 1679561) (lf 129207784521898) (lf 95668115193886)) (node (lf 84628054252200188107210760) (lf 100949364644900102929465358) (lf 114852675792889672658419804) (lf 15369453626)) (node (lf 319523) (lf 9076798002144061472918) (lf 3506487) (lf 319523)) (node (lf 1107986675685277862) (lf 6510338079) (lf 3416479) (lf 1107986675685277862))) (node (node (lf 113809185431691) (lf 118211393151111) (lf 15839396016) (lf 12214255651)) (node (lf 102815008792731) (lf 53331750363153) (lf 974911) (lf 1982659)) (node (lf 11745419399) (lf 1794139) (lf 3162443) (lf 11745419399)) (node (lf 1531963) (lf 14966972575) (lf 13087408144) (lf 1531963)))) (node (node (node (lf 1335431) (lf 138551150198940) (lf 827491) (lf 117657945423896)) (node (lf 14161207443) (lf 58829174300683) (lf 16712130803) (lf 16912769148)) (node (lf 88521357615255) (lf 5973385299) (lf 3547567) (lf 136353804124246)) (node (lf 91277957943850287122137102) (lf 53332555817037) (lf 3408225) (lf 91277957943850287122137102))) (node (node (lf 11208417415) (lf 581699) (lf 2040041) (lf 13087506460)) (node (lf 100615582834835) (lf 100344827939109294114947084) (lf 136905641238745) (lf 15369420854)) (node (lf 53328528744465) (lf 65426781003847) (lf 3178789) (lf 15705350250)) (node (lf 133603213631667) (lf 139103053766869) (lf 3277173) (lf 133603213631667))) (node (node (lf 42333143965709) (lf 1876173) (lf 13429720636300764741676) (lf 13087522846)) (node (lf 17044376608779) (lf 122609439695047) (lf 139104597409980) (lf 13825065027)) (node (lf 1368227) (lf 66526963769431) (lf 3506491) (lf 1368227)) (node (lf 1515577) (lf 6376054863) (lf 3441023) (lf 1515577))) (node (node (lf 113811198697611) (lf 7047028807) (lf 1108019665061036242) (lf 1597603)) (node (lf 120407194820755) (lf 14027448521) (lf 2023647) (lf 16913031292)) (node (lf 32438747504683) (lf 67626072694811) (lf 3490127) (lf 32438747504683)) (node (lf 94905178124558541550600218) (lf 106390194929471084095537232) (lf 123154966773776) (lf 94905178124558541550600218)))) (node (node (node (lf 1597579) (lf 4228309039) (lf 1876195) (lf 15369175064)) (node (lf 29139004497941) (lf 129207314784459) (lf 2023667) (lf 123156980039726)) (node (lf 999887088878043278) (lf 7852433429) (lf 3490073) (lf 15369715802)) (node (lf 96768768688270) (lf 51133398229021) (lf 3514795) (lf 96768768688270))) (node (node (lf 22541666230281) (lf 1630403) (lf 109412288176133265261609034) (lf 123155772080156)) (node (lf 118209782161559) (lf 14832771277) (lf 1121531562716496056) (lf 138550679928886)) (node (lf 15100813471) (lf 103367511432038939215151126) (lf 3408175) (lf 16913309820)) (node (lf 7852171315) (lf 139103053652125) (lf 3375481) (lf 7852171315))) (node (node (lf 43431850270727) (lf 47834058006599) (lf 16980484301) (lf 123155906297886)) (node (lf 50029725442059) (lf 999912930287337614) (lf 1056887) (lf 14630469699)) (node (lf 335907) (lf 123709622509781) (lf 3547567) (lf 335907)) (node (lf 66524279136281) (lf 15101321431) (lf 83572547584016) (lf 66524279136281))) (node (node (lf 113811198828687) (lf 7047028745) (lf 2007157) (lf 14362632278)) (node (lf 120409073868947) (lf 15101206729) (lf 8658034785) (lf 13825253454)) (node (lf 58827831861259) (lf 104576584825607806998102042) (lf 3391829) (lf 58827831861259)) (node (lf 103366643826858) (lf 123710025212121) (lf 136349106503696) (lf 103366643826858)))) (node (node (node (lf 1006706695) (lf 12685090993) (lf 15637995687) (lf 138548666662936)) (node (lf 30238650343447) (lf 8043708269824413548682) (lf 2023607) (lf 16241770542)) (node (lf 18144022470681) (lf 14832836821) (lf 3391773) (lf 138553095848026)) (node (lf 11879702673) (lf 68725987057741) (lf 3211625) (lf 11879702673))) (node (node (lf 10403045515) (lf 827469) (lf 129207851638955) (lf 16241623068)) (node (lf 7896026202252887867526) (lf 44535523106831) (lf 8255266907) (lf 117660227125306)) (node (lf 10805780625) (lf 122609976631495) (lf 3309875) (lf 16644980856)) (node (lf 1499191) (lf 1826911) (lf 3187075) (lf 1499191))) (node (node (lf 25840603750411) (lf 118211393167559) (lf 7449731119) (lf 136350046027806)) (node (lf 50029859659787) (lf 53331750412361) (lf 1007727) (lf 1876035)) (node (lf 30239724216359) (lf 136904298930389) (lf 3260741) (lf 30239724216359)) (node (lf 16711622839) (lf 14967070927) (lf 95667175669776) (lf 16711622839))) (node (node (lf 1812111379) (lf 14564335817) (lf 139104933028083) (lf 15033720928)) (node (lf 85837127537679366701088780) (lf 50033618231379) (lf 3227907) (lf 136353267253326)) (node (lf 837765199679471754) (lf 121510733439131) (lf 3490135) (lf 837765199679471754)) (node (lf 1548349) (lf 1013431976714764496) (lf 10200834072) (lf 1548349))))) (node (node (node (node (lf 155659) (lf 16980091067) (lf 16309379299) (lf 10201096216)) (node (lf 14161191059) (lf 58829174317131) (lf 8121147479) (lf 1982627)) (node (lf 86441664369572614550798350) (lf 133605361377491) (lf 3449251) (lf 15369683030)) (node (lf 1433647) (lf 990912328639266970) (lf 3244381) (lf 1433647))) (node (node (lf 4764852231) (lf 12617973920) (lf 135255098441894) (lf 100066027552796)) (node (lf 30238650327047) (lf 7315497035) (lf 113643749955258445950812216) (lf 119858981978166)) (node (lf 18143888220177) (lf 65426915254343) (lf 3473695) (lf 136354475212896)) (node (lf 32439284424723) (lf 123709890978005) (lf 3309933) (lf 32439284424723))) (node (node (lf 13624500363) (lf 1745097) (lf 1941613) (lf 100066161770526)) (node (lf 7969822190145161576596) (lf 100949364644900102929432590) (lf 114852675792889672658288700) (lf 128655343566906)) (node (lf 352291) (lf 1777753) (lf 3522871) (lf 352291)) (node (lf 1107986675685277846) (lf 6376087639) (lf 3359103) (lf 1107986675685277846))) (node (node (lf 96217938927759) (lf 13893165191) (lf 15570960560) (lf 12215148598)) (node (lf 102814874558603) (lf 12396644407632368042000) (lf 909375) (lf 16643981379)) (node (lf 819750800901554310) (lf 67626206978131) (lf 3457357) (lf 819750800901554310)) (node (lf 67623924949019) (lf 8265145767599913156766) (lf 113259361976336) (lf 67623924949019)))) (node (node (node (lf 1597575) (lf 4228341815) (lf 860261) (lf 119856968712216)) (node (lf 12013756563) (lf 99740291179273090748661770) (lf 2040055) (lf 100067235512366)) (node (lf 122606352326811) (lf 6241820755) (lf 3383707) (lf 138552827412566)) (node (lf 91277957943849737030778894) (lf 68725987057755) (lf 3440993) (lf 91277957943849737030778894))) (node (node (lf 13355901063) (lf 614467) (lf 1908937) (lf 113260167282716)) (node (lf 87421443301511) (lf 14027432139) (lf 1121531563521933528) (lf 128655075131446)) (node (lf 10805829789) (lf 65426781003799) (lf 3227941) (lf 1982693)) (node (lf 133603213598867) (lf 139103053766861) (lf 3309941) (lf 133603213598867))) (node (node (lf 112160656171146) (lf 1876181) (lf 13429788191944442740780) (lf 113260301500446)) (node (lf 32437673631771) (lf 999913480378728646) (lf 139104597278908) (lf 13826023502)) (node (lf 1400995) (lf 53332287348761) (lf 3522875) (lf 1400995)) (node (lf 66524279136309) (lf 6376054815) (lf 3473791) (lf 66524279136309))) (node (node (lf 96217938911367) (lf 4899528713) (lf 1108019665061036210) (lf 13825064995)) (node (lf 102815008776331) (lf 15101206735) (lf 2015454) (lf 117661569302606)) (node (lf 32438747488267) (lf 104576584825608357357961290) (lf 3244369) (lf 32438747488267)) (node (lf 103916399648939) (lf 106390194929471084095537184) (lf 15369109520) (lf 103916399648939)))) (node (node (node (lf 1335443) (lf 4228309023) (lf 1908965) (lf 128653061865496)) (node (lf 46731190542357) (lf 129207314800843) (lf 16577880279) (lf 11677769774)) (node (lf 999887088878010510) (lf 102762974726248130400632852) (lf 3522841) (lf 128657491050586)) (node (lf 96768768655502) (lf 68725718605853) (lf 3539297) (lf 96768768655502))) (node (node (lf 40133852274697) (lf 1663171) (lf 109412288176133265261412394) (lf 10469810204)) (node (lf 118208171532435) (lf 15906513101) (lf 8389615723) (lf 12482797626)) (node (lf 10805813401) (lf 103367511432038939215052822) (lf 3457327) (lf 16242262122)) (node (lf 4094107701) (lf 8265136760400524181660) (lf 3424633) (lf 4094107701))) (node (node (lf 25840603766799) (lf 47834057990151) (lf 1135037413930598604) (lf 15369224222)) (node (lf 50031738724379) (lf 1712209) (lf 1056879) (lf 14631329882)) (node (lf 10773348927599370633250) (lf 123709622509769) (lf 3178821) (lf 10773348927599370633250)) (node (lf 66524279119897) (lf 15101321423) (lf 85771570872336) (lf 66524279119897))) (node (node (lf 44531361882121) (lf 14027399367) (lf 68727597867093) (lf 14630469667)) (node (lf 120409073868939) (lf 15101206673) (lf 3162371) (lf 15369617486)) (node (lf 102816082649227) (lf 122610379350227) (lf 3359063) (lf 102816082649227)) (node (lf 103366643826842) (lf 123710025212065) (lf 138548129792016) (lf 103366643826842)))) (node (node (node (lf 2617319431) (lf 12685090977) (lf 16577519783) (lf 86871887822876)) (node (lf 47830836387863) (lf 8634004080183119200394) (lf 16577650871) (lf 102266795671606)) (node (lf 53328528793629) (lf 16443482325) (lf 3522845) (lf 15033213024)) (node (lf 1450159) (lf 53332555702301) (lf 3359083) (lf 1450159))) (node (node (lf 11476787339) (lf 11953940565911115726914) (lf 129758144512202) (lf 136349911810076)) (node (lf 1253401) (lf 61028331806735) (lf 8255266875) (lf 119859250413626)) (node (lf 15100813465) (lf 135804116066455) (lf 3326259) (lf 16913416316)) (node (lf 93696104730989123407855638) (lf 6510338139) (lf 3219847) (lf 93696104730989123407855638))) (node (node (lf 25840603750407) (lf 13893181639) (lf 15906709681) (lf 138549069316126)) (node (lf 50031738740763) (lf 44535523123217) (lf 1007711) (lf 1876163)) (node (lf 30239724199943) (lf 136903762026649) (lf 3293509) (lf 30239724199943)) (node (lf 136901614297241) (lf 14967070879) (lf 100065222246416) (lf 136901614297241))) (node (node (lf 3422724115) (lf 15638077641) (lf 136905641320661) (lf 1876003)) (node (lf 85837127663781805736230924) (lf 47834460741651) (lf 3260675) (lf 138552290541646)) (node (lf 1053937981793255562) (lf 122610245001371) (lf 3539287) (lf 1053937981793255562)) (node (lf 68723570860061) (lf 1013431976714764448) (lf 10939990040) (lf 68723570860061))))) (node (node (node (node (lf 9518817198302440800262) (lf 139100906021021) (lf 8929278099347788546210) (lf 13087473688)) (node (lf 10403111059) (lf 58829979639883) (lf 8121147447) (lf 16643981347)) (node (lf 86441664369572614550765582) (lf 8043744303020015894674) (lf 3482023) (lf 128657222615126)) (node (lf 91277957943850287122169894) (lf 999919527894007962) (lf 3318163) (lf 91277957943850287122169894))) (node (node (lf 10134610055) (lf 12617908384) (lf 1908841) (lf 102265050841116)) (node (lf 47830836371463) (lf 6241787981) (lf 113643749955258445145505848) (lf 123157516910646)) (node (lf 53328528777241) (lf 48934106488855) (lf 3490079) (lf 138553498501216)) (node (lf 11289668610479358230546) (lf 123709890977997) (lf 3285391) (lf 11289668610479358230546))) (node (node (lf 15944059559947) (lf 1876169) (lf 68726792478797) (lf 102265185058846)) (node (lf 1269787) (lf 100949364644899552838074382) (lf 114852675792889672121417788) (lf 136351925076026)) (node (lf 417827) (lf 53332287348821) (lf 3391803) (lf 417827)) (node (lf 1107986675685179542) (lf 6376087631) (lf 3383707) (lf 1107986675685179542))) (node (node (lf 113810124972175) (lf 7896134315035445444742) (lf 134706483716307) (lf 12482723875)) (node (lf 120409073885339) (lf 114912858316945) (lf 778303) (lf 16644595832)) (node (lf 7046897705) (lf 51133398278171) (lf 3359055) (lf 7046897705)) (node (lf 94905178124558541550665770) (lf 1843297) (lf 117657408552976) (lf 94905178124558541550665770)))) (node (node (node (lf 1204363) (lf 4228341807) (lf 893029) (lf 123155503644696)) (node (lf 14161436819) (lf 120410416455883) (lf 16712130775) (lf 102266258800686)) (node (lf 720663361889681550) (lf 7852466261) (lf 3457291) (lf 123159932829786)) (node (lf 97318524510351) (lf 53332555816989) (lf 3473761) (lf 97318524510351))) (node (node (lf 13356032135) (lf 680003) (lf 1925227) (lf 117658213859356)) (node (lf 100615985504407) (lf 14832738507) (lf 1121531563521933496) (lf 16241836086)) (node (lf 10805829785) (lf 65426780905495) (lf 3326245) (lf 16643981413)) (node (lf 837769598262853778) (lf 139103053766813) (lf 3342709) (lf 837769598262853778))) (node (node (lf 1171471) (lf 1026937276964864194) (lf 16980484331) (lf 117658348077086)) (node (lf 50029859676187) (lf 999913480378728590) (lf 139104060407996) (lf 14362001475)) (node (lf 1466531) (lf 66526426882073) (lf 3277119) (lf 1466531)) (node (lf 31339772715033) (lf 6375989279) (lf 3506559) (lf 31339772715033))) (node (node (lf 113810124955783) (lf 5973352521) (lf 1108019665060905138) (lf 13825761358)) (node (lf 120407194820747) (lf 14027448465) (lf 8658067577) (lf 119860592590926)) (node (lf 58827831894059) (lf 104576584825608357357961242) (lf 3162451) (lf 58827831894059)) (node (lf 103916399648923) (lf 106390194929471084095471648) (lf 128652524994576) (lf 103916399648923)))) (node (node (node (lf 1597587) (lf 4228243487) (lf 1941733) (lf 16241590296)) (node (lf 1237015) (lf 120410416439435) (lf 16577880247) (lf 15369355310)) (node (lf 999886538786652302) (lf 14832804051) (lf 3244315) (lf 16242131034)) (node (lf 96218677297294) (lf 68725987057749) (lf 3162467) (lf 96218677297294))) (node (node (lf 1812062219) (lf 1728707) (lf 109412288176132714901618730) (lf 15369207836)) (node (lf 118208171532423) (lf 1695823) (lf 8389615707) (lf 13087752250)) (node (lf 10805813393) (lf 103367511432038389123694614) (lf 3506479) (lf 136355146301546)) (node (lf 7852204085) (lf 9298154428528259072156) (lf 3449251) (lf 7852204085))) (node (node (lf 43432789811215) (lf 12027628456416746422278) (lf 7449960527) (lf 128653464518686)) (node (lf 32437673615379) (lf 53331750412365) (lf 1056831) (lf 15033172035)) (node (lf 1867938) (lf 136904298930391) (lf 3195205) (lf 1867938)) (node (lf 66524279021593) (lf 15101321375) (lf 86871082516496) (lf 66524279021593))) (node (node (lf 7674638256168252850316) (lf 14564270279) (lf 13724918087123332661300) (lf 14631067738)) (node (lf 8043492070650799079562) (lf 8265082710607389065360) (lf 3187075) (lf 128656685744206)) (node (lf 129205167055019) (lf 122610379350219) (lf 3408215) (lf 129205167055019)) (node (lf 103366643761306) (lf 123709890961617) (lf 85772107743256) (lf 103366643761306)))) (node (node (node (lf 4764803079) (lf 12685025441) (lf 135255501324486) (lf 10469269532)) (node (lf 47832447000599) (lf 8634058123378647646346) (lf 2039929) (lf 12214362166)) (node (lf 18144022437905) (lf 1761367) (lf 3359007) (lf 15369764960)) (node (lf 1450129) (lf 68725987057693) (lf 3391851) (lf 1450129))) (node (node (lf 13624270987) (lf 1646787) (lf 129758144512170) (lf 138548935098396)) (node (lf 84628054144109948558278664) (lf 61028197523471) (lf 8255135803) (lf 123157785346106)) (node (lf 15100813457) (lf 9076798002144061571270) (lf 3359031) (lf 138555109113976)) (node (lf 93696104730989123407757334) (lf 6510338135) (lf 3375485) (lf 93696104730989123407757334))) (node (node (lf 43432789794823) (lf 14430052551) (lf 15839592656) (lf 11677319203)) (node (lf 85231410240267290920763402) (lf 53331750412305) (lf 1007679) (lf 15704342595)) (node (lf 10846892702916925472774) (lf 136903761928345) (lf 3342661) (lf 10846892702916925472774)) (node (lf 16711622809) (lf 14967038159) (lf 102264245534736) (lf 16711622809))) (node (node (lf 5570207763) (lf 15638143177) (lf 139104664576213) (lf 1876131)) (node (lf 1302559) (lf 50033618214931) (lf 3293443) (lf 119861129461846)) (node (lf 1053944578863022218) (lf 999920078253867210) (lf 3359067) (lf 1053944578863022218)) (node (lf 68723570810909) (lf 1013431976714698912) (lf 95667712540696) (lf 68723570810909))))) (node (node (node (node (lf 1138823) (lf 16980091037) (lf 1876069) (lf 113259898847256)) (node (lf 12013723795) (lf 50033081278475) (lf 7986667575) (lf 16644333688)) (node (lf 86441664369572064459407374) (lf 1744981) (lf 3514795) (lf 16242098262)) (node (lf 91277957943850287122169870) (lf 1810525) (lf 3375457) (lf 91277957943850287122169870))) (node (node (lf 11208351879) (lf 12349472928) (lf 1621353596925313064) (lf 10469531676)) (node (lf 47832447049751) (lf 7315529805) (lf 136905775325369) (lf 12214640694)) (node (lf 53328528777233) (lf 65426915254295) (lf 3522847) (lf 15704342629)) (node (lf 102816619585683) (lf 139103322218715) (lf 3482023) (lf 102816619585683))) (node (node (lf 24740957921293) (lf 1745101) (lf 68726792233005) (lf 10603749406)) (node (lf 17044376608787) (lf 122609573945487) (lf 139104597410012) (lf 138550948364346)) (node (lf 811043) (lf 53332287348809) (lf 3473723) (lf 811043)) (node (lf 1107986125593821334) (lf 6376087583) (lf 3408255) (lf 1107986125593821334))) (node (node (lf 96217938911371) (lf 5436416071) (lf 134706483585203) (lf 12483584058)) (node (lf 102815008776339) (lf 123709085573321) (lf 115457138689183988937637950) (lf 16912449603)) (node (lf 1400875) (lf 67626206978075) (lf 3457359) (lf 1400875)) (node (lf 94905178124558541550665754) (lf 53332555800609) (lf 119856431841296) (lf 94905178124558541550665754)))) (node (node (node (lf 1335435) (lf 4228341791) (lf 958565) (lf 10201374744)) (node (lf 15944596496403) (lf 129206509478091) (lf 16712130743) (lf 11677491246)) (node (lf 999887088878043286) (lf 6241820693) (lf 3424537) (lf 14630559834)) (node (lf 96768768688294) (lf 51133398294557) (lf 3490145) (lf 96768768688294))) (node (node (lf 13745036271623) (lf 811075) (lf 61030211084363) (lf 119857237147676)) (node (lf 100615582834823) (lf 15906480331) (lf 1121531563521802424) (lf 136351656640566)) (node (lf 10805829777) (lf 103367511432038939215151174) (lf 3309863) (lf 16644874360)) (node (lf 1089971177395601554) (lf 139103053717661) (lf 3252619) (lf 1089971177395601554))) (node (node (lf 17043571204103) (lf 1630279) (lf 15906726093) (lf 119857371365406)) (node (lf 50029725442067) (lf 999913480378695822) (lf 1056891) (lf 14362894422)) (node (lf 1859747) (lf 66526963769369) (lf 3350935) (lf 1859747)) (node (lf 66524279136297) (lf 15101321435) (lf 3539327) (lf 66524279136297))) (node (node (lf 113811198697607) (lf 5436416009) (lf 1108019114164240562) (lf 14362001443)) (node (lf 120409073901723) (lf 15101206733) (lf 8658067553) (lf 123159127523406)) (node (lf 58827026554891) (lf 104576584825608357357895706) (lf 3342675) (lf 58827026554891)) (node (lf 103916399583387) (lf 106390194929471083827036192) (lf 16241524752) (lf 103916399583387)))) (node (node (node (lf 873787397950750854) (lf 11732412989545260630046) (lf 2007269) (lf 136349643374616)) (node (lf 17044108140563) (lf 129206509461643) (lf 2023639) (lf 128654538260526)) (node (lf 1318945) (lf 16443416787) (lf 3326235) (lf 136354072559706)) (node (lf 1450033) (lf 53332555767837) (lf 3309923) (lf 1450033))) (node (node (lf 80396297311661228071944203) (lf 1859779) (lf 130307900137643) (lf 128653330300956)) (node (lf 7895918115861830975622) (lf 61028331806791) (lf 8389615675) (lf 113262180548666)) (node (lf 15100813469) (lf 119311441748167) (lf 3522863) (lf 138554169589866)) (node (lf 7852236853) (lf 9298167940976408625308) (lf 3539321) (lf 7852236853))) (node (node (lf 43433863553039) (lf 12027664485213765386246) (lf 7449960495) (lf 16241639454)) (node (lf 32437673615371) (lf 44535523155985) (lf 1007735) (lf 15033983072)) (node (lf 1368103) (lf 136903762043033) (lf 3227973) (lf 1368103)) (node (lf 12416639129) (lf 14967070935) (lf 10939924496) (lf 12416639129))) (node (node (lf 1204243) (lf 15638012103) (lf 13724936101521842143284) (lf 15033172003)) (node (lf 51129237069845) (lf 1728595) (lf 3195139) (lf 16242032718)) (node (lf 129205167022219) (lf 121510733439179) (lf 3424599) (lf 129205167022219)) (node (lf 102816283967642) (lf 123709890961569) (lf 86871619387416) (lf 102816283967642)))) (node (node (node (lf 1543626759) (lf 12416589985) (lf 135255501324454) (lf 10940022812)) (node (lf 30238650327059) (lf 1679437) (lf 113643749955258445950943320) (lf 113261912113206)) (node (lf 53328528793625) (lf 65426915254355) (lf 3408159) (lf 128657893703776)) (node (lf 1466419) (lf 105181121531399715726983244) (lf 3457387) (lf 1466419))) (node (node (lf 11476885643) (lf 1745091) (lf 129758144315562) (lf 10940039198)) (node (lf 84628054252200188107210772) (lf 100949364644900102929465414) (lf 2072701) (lf 12483076154)) (node (lf 8264866511433774596240) (lf 8191327264458147414166) (lf 3424567) (lf 8264866511433774596240)) (node (lf 93696104730988573316399126) (lf 6510338127) (lf 3391869) (lf 93696104730988573316399126))) (node (node (lf 43433863667727) (lf 14430101703) (lf 15839592624) (lf 11678277678)) (node (lf 85232590957988797898440714) (lf 53331750395921) (lf 974959) (lf 15705071722)) (node (lf 12282355879) (lf 8265118743802991411352) (lf 3211591) (lf 12282355879)) (node (lf 136351858475160) (lf 14967038111) (lf 9664225296) (lf 136351858475160))) (node (node (lf 3422773267) (lf 1663051) (lf 1117027414004498644) (lf 15704342563)) (node (lf 86441664234464075638292494) (lf 12470386349580669698066) (lf 3326211) (lf 123159664394326)) (node (lf 7315234859) (lf 999920078253867162) (lf 3391835) (lf 7315234859)) (node (lf 68723570745373) (lf 1013431976446263456) (lf 100065759117336) (lf 68723570745373))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb3228ec5c50a39 0x16d42d942e585ca 0x1d06201841c8e7f 0x16ce2d985b50b15) (w 0x161a3a1c4a307de 0x170c27347458a3a 0x17142d8450b8a16 0x170e2e285c28e8f)) (q (w 0xfbc3a4c4e70b0e 0x170e2e185b08e97 0xb3a3a3c7470a79 0x1424293474d804a) (w 0x1d460ba81948e9f 0x139a3a9c1a903e1 0x14242e747558b9a 0x148a293c52709ce))) (q (q (w 0x1aea3abc5330b4e 0x40a3acc4b90976 0x121c357475b81b6 0x1214350475d8906) (w 0x61a3afc75d0e12 0x1904322876182da 0x1d963ab81028ec7 0x84c08f80990209)) (q (w 0xf5409881128ecf 0xd5e1ab84b08ed3 0x1dae2df85c10b11 0x4423b6c2eb07fd) (w 0x16442c7476f80e2 0x159e2d385668ee3 0x14d42b4c5910ad1 0x140e281853e8a6b)))) (q (q (q (w 0x193a29fc74507d9 0x17142be47738786 0x1b1a3bac5870afb 0x15223bbc6bb096a) (w 0x17042a245498a0e 0x16023bdc51f0ef3 0x19d400b45498a92 0x1ba400b46758da6)) (q (w 0x1b5c00b46d38d12 0x199c00b46e98cf2 0x14042ae46b58d6a 0x932280c52d0476) (w 0x97c16542e785ce 0xb9e1d282e68a5b 0x63a2e4c5c909cd 0xcf23bec19b02be))) (q (q (w 0x1bf23bfc3030926 0x14ca3c0c3c50792 0xf2c37545058a0a 0xf2432645338c96) (w 0x5a299c533079a 0x171429e467d8cfa 0x1e0e24d81c28a7b 0x10c23c2c19f03cd)) (q (w 0x131a3c3c409081a 0x15da3c4c415082e 0x1e2e29085778b6a 0x17142b9478d8666) (w 0x1c2c241873c8ae7 0x1e4628185208f1f 0x1e4e32184870c99 0x93229bc5090a6d))))) (q (q (q (q (w 0xd2435747958756 0x161a3cbc6a50d42 0x17042df47998ae6 0x1e6e28385248b7f) (w 0x141e283858f07d9 0x163e354866302a9 0x198e398868902a9 0x1c40c846898406)) (q (w 0x199c36081548f3b 0x1c0c33881548ccf 0x1e7e2a9823a8ce3 0x1e860a5814d03e1) (w 0x1e8e20a84170991 0x198c3d0c7a102aa 0x1ae424186c48f4b 0x1ea601c81948f4f))) (q (q (w 0x5523d5c479095d 0x1eb60a484af082e 0x1ebe208841708d5 0x4523d8c20303e5) (w 0x4523d9c0eb00ce 0x8823dac07107c2 0x11e423547b78336 0x1eee201843c8f73)) (q (w 0x64a3dec3d309d5 0x15923dfc19b02be 0x1f062c385658b8a 0x17042bf47c38586) (w 0x11ba2bac5750f8b 0x159c29147c78806 0x1c8a3e5c2c30f93 0x19623e6c4ef09da)))) (q (q (q (w 0x5523e7c65109e2 0x41233cc6790e3a 0xf2c38147cb8f96 0xab412647d18ca6) (w 0x1f4e1fe82cb0466 0x1c4a3eac78d0209 0x1d663ac86c3097a 0x1f5e320820f0d19)) (q (w 0x1f5c10a820d0c89 0x1cbc24187028faf 0x1dce3b9864c8fb3 0x1dcc1e583c70df9) (w 0x19241e586ce8ee7 0x5cc3d481f48fb7 0x1b2c33680168f53 0x104420b84688cdb))) (q (q (w 0x1a40b981908fbb 0x6243ab810480d3 0x16442e647df842a 0x412292c5250b9b) (w 0x105c25647e18a4e 0x69c0e147e38826 0xe4c38647e58152 0x166a3f3c6310e4a)) (q (w 0x1244390459b8b8a 0x105422945c5877a 0x125c248870688a7 0x16e427945c58b8a) (w 0x54c00285290e43 0x13d427980048fd3 0x13d60cd819289e7 0x1d1c25247eb8052)))))) (q (q (q (q (q (w 0x17042984747837a 0x82411045458a8a 0x1426284854a8fdb 0x44a2a5c1d10945) (w 0x113421e406d80da 0x1fc622684c68fdf 0x43a3cac3a90f29 0x11c426547f38112)) (q (w 0x3c41bf47f5870e 0x167e2d3859e8fef 0x1672219c16d0865 0x14240f2459d8b82) (w 0x1fee215845c8ff3 0x154c2b6c5b90ad9 0x15862dc85608ffb 0x132a173c3a305cd))) (q (q (w 0xe9412647ff8406 0x200e03882cc9003 0x932402c2590595 0x20021a8c35106a6) (w 0xd3425148078746 0x202e17582ca9013 0x5a406c07105a1 0x154a2fdc6050bf6)) (q (w 0x154e11d80050e42 0x24c0478033005e 0xbe09180bf0182 0xce0d081a30fd1) (w 0x23e10182010769 0x9320d0c1df0445 0xf0c37541a385e2 0x1da2178c7810dda)))) (q (q (q (w 0x1bca1dac111010a 0x7da302c7030792 0x14040a946eb8352 0x1b3c1e486ca8a03) (w 0x1b3e24487aa8d97 0xb2a381c20303e9 0x14c2ed42938526 0x1e2c19847218d16)) (q (w 0x136e26d84d70202 0x4043c0c74507d5 0xe14156837e8f57 0xf2c04d8100901f) (w 0x204e0d4846e9023 0x128a40ac5c10a3d 0xfaa2e1c4e70b86 0x75406048178e92))) (q (q (w 0xa1c2a941d58062 0x9cc21048198502 0x1dec0f4442184f6 0x41240dc0cb1022) (w 0x11fa40ec1bb0f22 0x3bc0f9446788ce 0x202e1e9880a903f 0x1e66199879907dd)) (q (w 0x208606d820f0201 0x15fa411c1330445 0xbe42a9457f902a 0xbbc0d1481585fa) (w 0xa14066836e8347 0x1d141f742ef8972 0x209602a82dd0206 0x209e10780cb0201))))) (q (q (q (q (w 0x20a625a838b06dd 0x10602080390599 0x20ae1b6877507d5 0x17c27385250205) (w 0x20b60d4846a8a4b 0x197e34a865f02a9 0xafa34ac20103e9 0x6ea417c3ef0f82)) (q (w 0x1e2c08248318f22 0x1e3408048338662 0x1baa3c6c213014e 0x81c111483582ee) (w 0x139c2e68578906f 0x171c27345cd8666 0x20e61c588168b8f 0x8ea41dc2011045))) (q (q (w 0x81c411455d8aba 0x20fe109868a907b 0x20e2420c02d083d 0x7442524839896a) (w 0x15e62c885789087 0x173605382130b99 0x402422c5090b9d 0x15442a148478e8a)) (q (w 0x139c0dd85cf0a87 0x212e09d82229093 0xfb2426c35507f1 0x29c08047758eea) (w 0x162c2bb8330909f 0x155e2ab823a90a3 0x107420f802d04c9 0x215621484aa90a7)))) (q (q (q (w 0x11a22adc55b0475 0x1f041f648578902 0x216e02a88598582 0xc043fec7fd0475) (w 0x1f0e3e183ee90bb 0x139a2c0c5910b01 0x29c0dd4845908a 0xea61d484c690bf)) (q (w 0x10f421d80430531 0x211642281e690c3 0x7ca320c83f0c81 0x13aa41fc0e10402) (w 0x12442754863879e 0x219e12f833c90cb 0x40a434c0c503ed 0x5240b1486b80aa))) (q (q (w 0xc1611a830482c7 0x101223fc41708fd 0x8c41324405829e 0x6be0a681ae84cb) (w 0x5f20bcc14b02f1 0x52c0bd417d8296 0xa66119829882f7 0x12020d6c14d0359)) (q (w 0x8cc14e4481882e 0xa6e119829a853b 0x14b2401c3e11005 0xf84406452d87ba) (w 0x204e24a8812901b 0x2152233c41708cd 0xf4442648558916 0x102e2058426909b))))))) (q (q (q (q (q (q (w 0x95a213c40f08ed 0x8ac14542578452 0x103e20784748517 0x112a0d2c1450349) (w 0x1034224444b881a 0xc061168300881b 0x57217fc22d05fd 0x8a412a41418282)) (q (w 0x9560a3840082bb 0x1d9a200c1d70b1d 0xf1c41043c18782 0x11d61dd88288893) (w 0x1eb223bc6890f49 0x84c42746898912 0x1d8e3eb87628ecf 0x1e623d2c2131039))) (q (q (w 0x8ac40c4799877a 0x2066107881a8f5b 0x20921dfc3bf105d 0xeec41c481b879a) (w 0x20561168814903b 0x17321ddc3bb1055 0xf4c3e945cd890e 0x2600481548fa7)) (q (w 0x1227ec4fd0009 0x13dc00244ff89fe 0x13e627c800489ef 0xda002c4fb0009) (w 0x14a40a940378a1a 0x54e295815289f7 0x8ea10bc54d042d 0x156411d450d8aaa)))) (q (q (q (w 0xaa62b182a88477 0x139a189c5710625 0x172c27345298b9e 0x14662e0851889cf) (w 0x143a189c5c10625 0x169c01b450f8b6a 0xaa62d382a8806f 0x144a288c5910a21)) (q (w 0x154428d45138aa2 0x14ae2dc85948a37 0x143227bc5bb09ed 0x16bc27c450d8b76) (w 0x54e2d7815289f3 0x122a6c5af0aad 0x169411d40058b4a 0x13f62c284fc8477))) (q (q (w 0x145a2a8c5850ab5 0x153c29d45178a9e 0x13fe2a784fe8a77 0x5a0a4c149002d) (w 0x52c00b414f829e 0x5360a680168297 0x5a2a7c63f002d 0x187c00b45558d06)) (q (w 0x156634380168aaf 0x5a2adc681002d 0x3c0aa40178bae 0x4e0098154801f) (w 0x9520aac66902a9 0x19f212ac409045e 0x104420244098db6 0x119e18b8466880b))))) (q (q (q (q (w 0x5520a7c237029d 0x19242a741558db6 0x155637085548a9f 0x15622abc6290aad) (w 0x1b7c2ad45598dca 0x5e2f080168ab7 0x1d9a2b1c2030f41 0x46440c45718796)) (q (w 0x1646090881a8b0b 0x17322cac4ef1039 0x240a645a58796 0xe1c1fe45a7801e) (w 0x7c401f817a8b5f 0x13f429c45b583e6 0x16e606685708a73 0xc5e235831708dd))) (q (q (w 0x16ee16287c90205 0x117201ec03d0539 0x28427f45c188a6 0x2152050c105014a) (w 0xe4c17740a588f6 0x172e046830488f7 0x20422e6c2f708d9 0x80c26645cf819a)) (q (w 0x204426d85268baf 0xd6405245278136 0x1d543cd8100814b 0x17862bf836c86b3) (w 0x52230fc09d0661 0x4744194027804e 0x13aa314c34d0136 0x15442d1463f8932)))) (q (q (q (w 0x16642054649881a 0x3341c9836c8817 0x19a623f84c68b33 0xbfa205c50d0815) (w 0xec4126467d8ffa 0x10321d7c4cd075e 0x10ac20e43b18b42 0x9dc139845c881b)) (q (w 0x118413d845e8b43 0xccc00f82c484f7 0x674230401f84a6 0x1a0e201843a8d03) (w 0x127c25281b5084d 0x113c148843a836b 0x113e1eb84ea8523 0xfaa340c44d0d01))) (q (q (w 0x107a343c4c30ed6 0x1a6213bc42304ee 0x6a43d846df90ca 0x1b9642883ea8dc3) (w 0x100c34182ad10c1 0x1dae0d781f68ecf 0x7d23d8c19f0375 0xff2071c17701c6)) (q (w 0x10ac2e041778346 0x1d0624887408ffb 0x1ff2408c52b04a9 0x11c42e142418482) (w 0x12540d481c08ffb 0x206e3e482c09033 0xfb22f0c5e10201 0x674113481d873a)))))) (q (q (q (q (q (w 0x141e28387549043 0x107c20e802d02c5 0x20a61a184ae904b 0x214a415c48b09d5) (w 0x932417c41d04ea 0x12c21adc35d06b6 0x22c0d7435d83ba 0x1e62419c1f103ea)) (q (w 0x118a41cc11f0136 0x9e4120484f85a6 0xac6158824c90a3 0x11aa42ac1a903e5) (w 0xd022e5c4690b96 0xa2a3a6c2610e9a 0x187a145c79f0ac2 0x76c41245618696))) (q (q (w 0x32405041db8962 0x16cc1f5461f8206 0x218605381048b67 0x103e2a885ab081d) (w 0xda619883690201 0x21b63aa858106dd 0x6de0db830d081d 0x1302207c2970599)) (q (w 0xb920dbc4c5036e 0xba440242e5851e 0x14b401e82ce85d3 0x29c224403d84be) (w 0x100c21481da900b 0x67c23541db89d2 0x21c61a483ee90df 0x219a0b8c1710869)))) (q (q (q (w 0x125c1ee83410112 0x1144334486784be 0xf642754247848e 0xdac2ba833488a3) (w 0x15262a481e88cd3 0x21ce18182590679 0x7a243ac19f0381 0x65c11048778a12)) (q (w 0xe74093868690f3 0xa404481488d0f 0x5860b0819290f7 0x1ab243ec167030d) (w 0x5d40fb487f88da 0x21fe238887e9103 0x13fa441c4b70d35 0x112a06ac0d501ae))) (q (q (w 0x3bc1c2444b854e 0x221e07281f4910b 0xeea444c4910d59 0x106c0c9488b871a) (w 0x200618c88008837 0xa723eac09b0fa9 0x15d4197429d8556 0xabc14c432f86e2)) (q (w 0x2e2157c441087a 0xfaa19dc02b0676 0xf1c08145758b0e 0x49c30d488d819a) (w 0x22460fc81e8911f 0x224e29b81570311 0xd0619e887b0681 0x108c21281570e8d))))) (q (q (q (q (w 0xaac17a4747883a 0xee42e284ea8557 0x22561dc84ea8b8b 0xac20a6c0870299) (w 0x9cc1c28381062a 0xc560d6846e8563 0x203414ec29d059d 0x1dae0b9876a912f)) (q (w 0x6560a581490329 0x226611882331019 0x43a44dc1790881 0x97c211489d8166) (w 0xb4415882cc913f 0xb363f1872e8563 0x1176209841508b9 0x228607480890229))) (q (q (w 0x228e003800d0171 0x79443ac15710e9 0x61629b8509030a 0x1c52284c429083d) (w 0x229644a83c30922 0x1fa602280470fd1 0x229e02b805f0ba9 0x229c32580530bc5)) (q (w 0x8541088642914f 0x22ae02f87e09153 0x22b605384870661 0x1adc32580cb0c55) (w 0x22c61ce83ea915f 0x22ce35184870df9 0x14a245ac0a70f49 0x1dd41b747f98ff2)))) (q (q (q (w 0x139426e84d5071a 0x3c00485548eeb 0x52c0c745558e56 0x5240aa800f0012) (w 0x22de0aa800f0012 0x3c0c880670ca5 0x7bc0c848b982e6 0x1ac0558225021a)) (q (w 0x2ae0048653025a 0x22e4204c409116d 0x2ae2c782130156 0x22e6209841508bd) (w 0x9a055c0ab0026 0x9e0c8818f0072 0x197a01cc1d70155 0x22ee2c780ab8422))) (q (q (w 0x199a01cc1d70072 0xe601c84010416 0x104420b824b0b95 0x7cc2d381af0417) (w 0x55427483df07b6 0xe60cd8038835f 0x1b2320c8a90c81 0xe445d406d87c2)) (q (w 0x4c45b403983ae 0x24007854e9153 0x22de32980130ca6 0x1334264831b08fd) (w 0x11ac18b84808637 0x118c159845288ff 0x16cc25142b388be 0xb74142885888a7)))))))) (q (q (q (q (q (q (q (w 0x120627284e309aa 0x107a13bc27704c9 0xe3424045b38806 0xe2c1c6863c90b3) (w 0x3ac07386e8917b 0x135444548bf8d7a 0x1064231488b89ba 0x18ec1a785f48833)) (q (w 0x1c5c1a7860a9183 0x135416e87c29187 0x176a3e1c4e509c6 0x1aac34f86a50902) (w 0x1af41c68624918b 0x23261ef84ea918f 0x2322465c5650581 0xa1415f48c9892e))) (q (q (w 0x233614282c0857f 0x22720f7c1ef0449 0x5a44ec3df01ce 0x233e035806300ce) (w 0xa6e1c2880f0535 0x203e2b287ad0581 0x1ac4352839d1189 0x1a92462c6230d46)) (q (w 0x1b7a348c6910422 0xe7438c46df87be 0x1b92468c8bd0c5e 0x234e27284e109aa) (w 0x23562ec82110bb5 0x205246bc19b1175 0x58246cc2870502 0x236e45d88d700d6)))) (q (q (q (w 0xe446ec19b044d 0x237e2c782130bee 0x22ea46dc8bb11b6 0x82c2d348df91be) (w 0xf6c1ef876b03ee 0x3ac0b9811109d2 0x22ea105c8bb0022 0x120246ec03911ba)) (q (w 0x49c42c48e1824e 0x17ec308801290b3 0x237c46e88bb00ce 0x82c2fd48e391b6) (w 0x238c46d88df11ba 0x82e46e86110026 0x4340f98087035d 0x4c2fd41af8222))) (q (q (w 0x22dc109858e8bf7 0x8940c681f491b7 0x38410081af11bb 0x5d415741af9176) (w 0x19d41c688e10ab6 0x53c1ea83db0dd2 0x232405c48df8cda 0x233c2ab88df021e)) (q (w 0x134035806700e2 0x6bc10580bb1176 0xf7c3f580b880cf 0x22ec0338111021a) (w 0x1732033c20b0176 0x2743cc406b88e2 0x235c0f780268173 0x43645d800b00ce))))) (q (q (q (q (w 0x43446b80eb0811 0x214a033c8bb00ce 0x4c20882450826 0x13a4075c89d002a) (w 0x19c073811107c2 0xf6c3f9829a821b 0x6341124111801a 0x23720d7c2030e06)) (q (w 0x23443f341ef81ce 0x102638880128537 0x4a424086f30025 0x944129880e8903) (w 0xfac3e182f90b0e 0x2741a582dd11a6 0x1c1437a867f0e4e 0x135409488c50902))) (q (q (w 0xf9403b84e509c6 0x1dc2f5801280ef 0x129c1fd40778812 0x77c04783d509d6) (w 0x2ec124824b0e3a 0x5d408881ef0416 0x89c03380e700e2 0x4c45d810d031a)) (q (w 0x22741058077011f 0x8040d78063009a 0x1c40ba811103de 0x22ec086806701ce) (w 0x18c468808e80c7 0x6bc03881750222 0x4340f7820101ce 0x3aa031c8bb00ce)))) (q (q (q (w 0x13a445d810d00e2 0x18c0fb8087021e 0x11b2031c06701ce 0xf4427540678922) (w 0x18e03188da80ef 0x9601280290325 0xee0c9803b02f9 0x902047c205110d)) (q (w 0x3ae121823d0346 0xdba086c1a307f1 0x12dc32d410f850a 0x1cf20c6c6450223) (w 0x6be3e6872509e2 0x21b20f7c13107fd 0x1802105c20d01a6 0xb32120c6c5069a))) (q (q (w 0x18321fdc71d0692 0x1c8a1ffc349069a 0xffe1ff86170696 0x1c2437f834f0c11) (w 0xd2c309440987fe 0x87445444818e3e 0x19322e6c7b7094f 0x4c2ad46ff8692)) (q (w 0x1c0e3948009001e 0x19b23e1c4111151 0x5323e6c1491132 0x1f9e0f981f502e6) (w 0x1fae0ee82010445 0x10123b0c4570ec1 0x8d443d4405846e 0x1dfe1eb877e8fe7)))))) (q (q (q (q (q (w 0x1faa3dcc4890f71 0x11f41d447eb8266 0xba61ee82e88753 0x228223ec0130b4d) (w 0xf2c456480f87b6 0xbbe1e282ee90db 0x21aa2ccc3c70b31 0xf1423d486b879a)) (q (w 0x1586243856088f7 0x1d323adc3c70eb5 0x4642e7474d87ba 0x173e1ee88728233) (w 0x136a430c3cb10c1 0x1f7442b44db89ba 0x19f6116867c90af 0x20e201ec3dd0079))) (q (q (w 0x8ac14548398696 0x76e0ed882a8517 0x18a200fc3c9003d 0x122c41246298796) (w 0xcbe1e1832e90e7 0x1a1a1e1c3c30cd1 0xf8444b466989de 0xac61ec82b08d0f)) (q (w 0x2823eac3cb0fa9 0x12f410540a18796 0x149e1e585268417 0x1d1a0c2c20d0309) (w 0x10c14c4747890a 0xa4a14cc43b087a 0x55423e429387b2 0x21ee24b889e88fb)))) (q (q (q (w 0x15822ccc4b50b31 0x83c3ad43bd877a 0x158624985ce841f 0x1daa2e7c21310c1) (w 0x120c314475b801a 0x1a1e03886868c53 0x191434687d70a49 0xed61ea83b48a4b)) (q (w 0x138c02882530585 0x210413244e589ca 0x9963a084910806 0xb3a3a0c3e109d5) (w 0x22a2167c2d30832 0x22a432f44198336 0x17ca231c4630826 0x18aa3b5c6fb05ba))) (q (q (w 0x5f23ebc5d305ba 0x63a0bec4370086 0xa6201dc15f0076 0x10440c7c249082a) (w 0x836106865e9083 0x834430c8b91151 0x225e0aa8148910f 0x10ec44ec04302f1)) (q (w 0x2274341443b887a 0x4ac41b46838f76 0x3c00981948f77 0x156241bc1550012) (w 0x2276004800f0026 0x9dc211472f8e5e 0x227e142843484ef 0x836106819b110d))))) (q (q (q (q (w 0x206a443c19b10c1 0x58207fc0ff050a 0x85432f406f80de 0x2140f94161916e) (w 0x175e22685d69037 0x1e0a450c40308fd 0x221c0b040b18162 0x1e0e0d4847e82c3)) (q (w 0xcf224dc49b089d 0x4c2aa48ad86ee 0x53a462c72b1177 0x1044004800f0026) (w 0x23460098148919f 0x234e249830308d1 0x13fe06480c709fd 0x6a440c80290385))) (q (q (w 0x126423e81c291af 0xdb403584c28933 0x142c2c085bd00d7 0x21ca2dec4b50eaa) (w 0x3c2fd48738852 0x17ee30880090c22 0xcb6270832d0209 0x237600980090295)) (q (w 0x76446fc8cf08fd 0x3c004866c91c3 0x18ba379c6f30026 0x40c10788e38196) (w 0x239e214882491cb 0x233c23e87b90aa9 0x127416685558026 0x12ec0f447b98916)))) (q (q (q (w 0x834108869a91d3 0x238e06d88e291d7 0x239a476c20303e1 0x233c24581d90306) (w 0x221c32f48ef8f72 0x1822477c8ef11e3 0x141a304c0a70132 0xe3433a48f389e2)) (q (w 0x4c00485570dd2 0x49c00b46e9801e 0x3c00980090aae 0x49c09285d091eb) (w 0x23de278874a824f 0x23e61e283c70c95 0x1a8215fc455057d 0x182630485ff0136))) (q (q (w 0x233635588cd0d3d 0x8340c38757041d 0x23ee00780168eaf 0x61e0c385350581) (w 0x48429ac0530ead 0x17bc32b845702da 0x9e43bf47578e66 0xf342dd427384e6)) (q (w 0x11641e6852484f3 0x6f2292c6450d1a 0x83442245bb814e 0x14ee29d85ac8d1b) (w 0x130c1f584711051 0x105c20984aa8b5b 0x116422b86f48957 0x21161ea81609053))))))) (q (q (q (q (q (q (w 0x8dc11a823f10ad 0x215e24887bc847f 0x152625e854906dd 0x14d622b816d0a69) (w 0xe561cc83950ab9 0x1bf21ccc47110dd 0xb8432448fd896a 0x54e0a983b091ff)) (q (w 0xc121d8c8770a51 0x6fa182c46f062e 0x1f14035431782ae 0x13441b406b8b7e) (w 0x24061dc886490ef 0x8340f4877b020d 0x28e05184f2820f 0xbba0d6c08d0359))) (q (q (w 0x116c412477b8afe 0x1a0e20186831207 0xca04fc09f0145 0x5a40b5815b02b2) (w 0x28e1e9876c8067 0x56621488cf1049 0x83422b816d0ff1 0x5a62d4842682b7)) (q (w 0x16a602d805909f9 0x19323b6c44d08c1 0x36c03547f98c12 0x36c3c284b70716) (w 0x83a3c2c4b7041a 0xa14219490580be 0x23a2219c459097a 0x15160b687610a8a)))) (q (q (q (w 0x241e25984b50e25 0x692484c4830e71 0x11543a545398a72 0x1a7c35582dd0966) (w 0x243602a85ce9217 0x243e38b83d90df1 0x240078149038d 0x13a423e81550026)) (q (w 0x233c3c188c49223 0x1be248ac4e91227 0xfac1f6834905ba 0x24661ec869e922f) (w 0x246e27c851501bd 0x173c2dc805f121d 0x37c28b856e921f 0x246206fc0810602))) (q (q (w 0x145e2ed86a305ba 0x147c2df84e90b59 0xcd22d6c51d0b0e 0x14e248cc229045a) (w 0x179a03fc14500fe 0x14e602988a707b2 0x1c4c02a83d90de9 0x14e432f81750bda)) (q (w 0x15d61a18574923b 0x211a324c42f0c91 0x135c1dd83eb0656 0xc7c19385e08657) (w 0xcb4161432b8656 0x164c2c3874f0aca 0xc8c3e5432d89be 0x15419683ef064e))))) (q (q (q (q (w 0xd841ec85170d3e 0xc8e24385db09be 0x1c52193c36309b5 0xd0c334432d896a) (w 0x13a425684b108e2 0x186c1ed862e86c7 0x178645e839d0963 0x1e62334c7810b9d)) (q (w 0x1f2e128834705b2 0x1541f687450b9d 0x140c18b48bd85ba 0x22ae22c88aa862f) (w 0x77448fc7e308f9 0x1f142cc492189d2 0x15d41ae431f863e 0x173c2bac4290a3a))) (q (q (w 0x18ac34f839d1247 0x145c40e492588b2 0x1f842c380a70c46 0x207627489250a16) (w 0x1ac437d80a71155 0xf641918539103a 0xc5c290481d86c2 0x7b407a81010f52)) (q (w 0x22e0cf80c50116 0x7b60fa821d0321 0x1340f681eb0f6d 0x14e41a4866883d7) (w 0x1e042dc41f58e2e 0xfec44e43178692 0x14742c383eb0692 0x14c2e943fb89d2)))) (q (q (q (w 0xfec334c5b90b9e 0x1ea614d81af03ea 0x1a8c1f587451119 0x1ede3cb86230e42) (w 0x1ea433481c91061 0x197c3db80a703ea 0x1d740d7819f063a 0x7ac2e747a98536)) (q (w 0xd241f541eb822e 0x6bc1fd81ea9063 0x45c053808b0536 0x1dc4418872e8117) (w 0x22c0e481bb0a82 0x67c0968117014e 0x163c099829b035e 0x4e409981170f52))) (q (q (w 0x22e490875d025a 0x178c2c3839d122d 0x22ac28e862b0df6 0x23ca0f5c0a70b9e) (w 0x145c34f839d08b2 0x7ac31186af0d62 0x17c20f5c75d114e 0xfee48b83eb0692)) (q (w 0x6fc026815709e9 0x164c3a785430b9e 0x21c2418c0a7022e 0x21c2479c63b0fae) (w 0x23cc1ce873d0ed6 0x20c42c743fb87f6 0xf640f5865f07f6 0x4cc08b808b06c2)))))) (q (q (q (q (q (w 0x6bc0cf812d0272 0x4b445b89210eba 0x10a41a1835c8117 0x248a418c3eb06bb) (w 0x15d2438c4e90a72 0x15d433448f389d2 0x15d632f84e910e2 0x1c8435188f31119)) (q (w 0x207414d85750c46 0xb3420c45758cbe 0x45c2ba84e9093a 0x77409681390266) (w 0x1c8627786628aeb 0x15d609688b70aea 0x166417b87c70e71 0xd2439a873d0c76))) (q (q (w 0x161c3aa83eb08ae 0x147c28e879b0f8a 0xa6c3db81f50cd2 0x1d740d784e9063a) (w 0xf640f546698cbe 0x6bc32f866906c2 0x130c239830083d7 0x13fc0f9856f03f2)) (q (w 0xcc402780c5018e 0x15cc2df85cf0ae2 0x164c2c385890e9e 0x19cc368834907d6) (w 0x29c38b862f0bce 0x1ac0c086488603 0xb7c23a8739036e 0x1cb431d85f1019a)))) (q (q (q (w 0xfac1a48347068a 0x161c3aa891907da 0x1e6c3e285bf0aee 0x13a428f85210a3a) (w 0x18e43e1847e80d7 0x15c406281f3043a 0x29c180806b0b72 0x54a0dbc4e9022e)) (q (w 0x5940c0842f0546 0x127c26084c30366 0xbdc23a887f0946 0xeec2be85bf0e7e) (w 0x3342c385890b16 0x1abc35183eb102e 0x1a9c33087970c46 0x13a408b831d036e))) (q (q (w 0x54e14d875d035e 0x18f435883170e31 0xa6c0a981818e7a 0x1bca0a9c1af022e) (w 0x3140fb891d08aa 0x6ce08b85cf0ae2 0x7dc35881751215 0x176c34f8591018a)) (q (w 0x1d3c28581b30f2e 0xf641fd85930b0e 0xc740f5815306c2 0x22dc3ae81af022e) (w 0x4e4099808b0aea 0xd0c0ed408b825a 0x173c28e858707d6 0x6ce166847c82a7))))) (q (q (q (q (w 0x1c4c32f853902a5 0x129c0f841538e2a 0x1c4c351815302ea 0x4e408b84b3096a) (w 0x127416684cf025a 0xa6c33181dd09d2 0x54e099808b1242 0x14e42c784e91245)) (q (w 0xb4c0cd8462836f 0x247443441db87da 0x21a2151c5cf0ae2 0x1a7c355886b02ea) (w 0x164c3a782a30bb6 0x12cc0db865f03b6 0x22f437d41b7899e 0x133c0db86b10be6))) (q (q (w 0x100c344842283b7 0xb0c1f7824f0686 0x148c28e85670b0e 0x18dc31c82a300aa) (w 0x188c2e987d70c56 0x133c27484b3073a 0xd741f7430189b2 0x1542e7851d0b0e)) (q (w 0x1ac42f986fb0ed6 0xd841ec81db0602 0x13a408b892102a6 0x133c09681390266) (w 0x4b445b81dd0116 0x8fc0d585a682a7 0x13a425a87110e2a 0xa8c1a487808357)))) (q (q (q (w 0x12d40d587170d46 0x45c14d81810966 0x7b432f41ab899e 0x134453891d018a) (w 0x76e08b85cf0ae2 0x12cc0ed86a908f9 0x17cc48686fa83db 0x228435642a38d62)) (q (w 0x12cc0f681db0d56 0xfec2c9874f0546 0x45c0d5836107b2 0x54c45b84cf09d2) (w 0x4b409c81330116 0x247a0a9c12d11b6 0x225a0d5c4e903ae 0x70c0e080af001e))) (q (q (w 0x13a40eb87e30fca 0xb0a0d5c1530356 0x1d2c3f08569064a 0xcb439d41db8eaa) (w 0x41404a849883db 0xfac1a487388547 0x14c41b865e8603 0xa8e1518317809a)) (q (w 0x6a418085930e9e 0x6bc14d85ef0e56 0x1b6c42943018352 0xc9620882450826) (w 0x1d3c19282a30bdd 0xc041ec83fb0b26 0x6a40d784e9063a 0x147c18f806a8547))))))))) (q (q (q (q (q (q (q (q (w 0x18ec38b80cd0202 0x233c182406b8692 0xc5c2f7430189d2 0x1d3c08283010e56) (w 0xc7403583eb0b26 0x1ae27481c3012a 0x20d41f580c5108d 0x1c5c33a87130692)) (q (w 0x1ac0f684b3096a 0x70c04a81af0536 0x225a035c4e90546 0x31432f81f702e6) (w 0x1d3c0828101114e 0x2540e083fb0b26 0x1eaa0b9c4e90386 0x1cf438c8349019a))) (q (q (w 0xf6414d806b0c7a 0x70c04a80af02e6 0x45c0d581af0546 0x1f9409681390266) (w 0x22dc0a984e903ae 0x19e40968161025a 0xc6413e835e80d7 0x2122057c4af095a)) (q (w 0x2742fb41538966 0x179a0b9c31d0c12 0x11642ca874b05ba 0x17c08241ab8dee) (w 0x116437b427d8136 0xa8e0f6865f102e 0xc060aa800f11b9 0xc5e2dc838d0f01)))) (q (q (q (w 0xc662c0832106d9 0x3d6009800f01e9 0x1e7a18fc4b90e65 0xc241508059013e) (w 0x1d3c1b6836f111a 0x14a440b87c504da 0xe341ac85c70a0e 0xd2418b409f819a)) (q (w 0xa860d8807e84db 0x205c3aa831906b1 0xc6426b832a8633 0x15e41b283308633) (w 0xc863aa881706b2 0x1334238838708a5 0x21f40f8432b8992 0x233c180843c865b))) (q (q (w 0xd762268828868f 0xe0c021843702f5 0x132c0f984cd08ce 0x23c1d6820501ca) (w 0x1964487863a811f 0x1fd440b42058d5e 0x1094427435f8b86 0xe5c30f855c86cb)) (q (w 0x1d2c40b874f05aa 0x5240e0436d8a52 0x7ca1ddc009001e 0xecc3c4442f88fa) (w 0x179a1d9c2490496 0x7da21bc5f30716 0x12d404f443d8602 0xe343bd888c88c7))))) (q (q (q (q (w 0xc0407a81f688cf 0x71644981c481eb 0x11ce06d84bd0631 0x1b1c312848708c5) (w 0x199435986bf0d76 0xf8445b44638d36 0x14a404a81c488eb 0x15720e2c4e90fc2)) (q (w 0x1e6c050836d068a 0x1d5406482d905aa 0x1acc332852503b6 0x191402f84590d7e) (w 0x10dc23940a18cbe 0xb6607e80530a72 0x1c621a2c19f0d19 0xb24211436d896e))) (q (q (w 0x1db413d82aa8593 0x1a8a155c44d087e 0x107221bc6fd014e 0xc9a24cc2370462) (w 0x15cc1b4432786ce 0xd9e2c985870e9e 0xc9e1b3832707d5 0x165218cc38b0631)) (q (w 0x11f407a43678692 0x2400988fa81eb 0x22cc18c86b086d3 0x56218cc4d7090e) (w 0x36c34d415989d2 0xc6624388b30632 0x239a256c2331135 0xeea257c4e90822)))) (q (q (q (w 0xdb21ddc4e908fa 0xd9c362436d897a 0xd9e36386bb0f4e 0x1c5c39e838b08e5) (w 0x8a411582788983 0x67c282832c8993 0x121c2e787a50a46 0x15ac171432d814e)) (q (w 0x21d40c542e38a9a 0x13320c5c4e903ca 0x145406e41e58ece 0x1a8a06ec08109f2) (w 0x1c1a27cc64307b6 0x1ff426544ff9212 0xfa228ac38707ce 0x16c428a84a506ca))) (q (q (w 0x1d54285835f0ee2 0x1c6425c873686cb 0xd241b24515920e 0x3c46782ae86cb) (w 0x14961ed83e10602 0x3c00480130aad 0x19cc36885008a73 0x6b423545018e1e)) (q (w 0x12b20d6c4e908d2 0xa62256c2370022 0x79418d42998806 0xd0c06141e58dae) (w 0xbdc04180890662 0xc74274846f060a 0xfa41c581b48107 0x157c0ae826704d2)))))) (q (q (q (q (q (w 0x1642d484f70b56 0xcc417e82f900b6 0x16942bc87710b62 0xd2405387550a16) (w 0x16e1c682ee80b3 0x14e40b680d311d1 0x1c0a061c6670e06 0x22ea0aec6670976)) (q (w 0x101427488250826 0x19141c6820a836b 0x284338420b8c36 0x191435d811b07ae) (w 0x32c08140a18c4a 0x1bfc47b431b8236 0x175432c83d705ba 0xc02202c64b0c9e))) (q (q (w 0x13a441288330826 0x104c00444f78402 0x6240ab841f04ee 0x1cd22abc4e9032e) (w 0xc122aec73711de 0x105c2b5c47d0026 0xf6c1ef84e9035a 0x30e0fc80c28adf)) (q (w 0x119a2bac3490b85 0x1bcc29c88a711ea 0x8940ce88b70e06 0x119c3eb40c38186) (w 0x229c142820b0582 0x18dc02f831a8417 0xc6e36186f50caa 0x18bc02f811b11c9)))) (q (q (q (w 0x119e35d86ed0c9e 0x23dc28b85cf0809 0xf5c33882050692 0x229c294874f08ce) (w 0x1adc25d86f4880b 0x27e08d809e8a2f 0x15be0da88cf0add 0x554215845b075d)) (q (w 0x6b41128417104a 0xebe2748133040e 0x89c0ce88a70aad 0x11c42ba872e8857) (w 0x19c421581c9035a 0x14a429b88ef0cbe 0x119c1d980c28857 0x1de43a7842b07ae))) (q (q (w 0x197c41485c70a52 0x30e0da83af0ade 0x23bc2c784850e5d 0x192a061c0c30857) (w 0xc6c10586b711ca 0x10143a7856706c2 0x229c414852909ce 0x30c08b81390856)) (q (w 0x15bc0da865f075e 0x2232061c8cf11de 0x1cd2105c38d0a7e 0x191218dc6c50976) (w 0x174a1d7c6550976 0x30a215c11b0242 0x23bc39740c382ba 0x1c5a061c0c309e2))))) (q (q (q (q (w 0x16d229fc7350972 0x158c061455788fa 0xc1623e83048187 0xf6c1ef84e90ad5) (w 0x104c23e847e8adf 0x30c46784e9104a 0x11f2061c1b502b2 0x233c23f81ad082e)) (q (w 0x12dc361415989d2 0x16064468466836b 0x165625d84b30d8d 0x169e34d84bb0d55) (w 0x1702191c3230f25 0x914124841305ea 0x15be467856e8493 0x19c22d4c47d11bd))) (q (q (w 0x16a22d5c0f507ae 0x29c0a945a989d2 0x67c45b87030ce2 0x16d40e484770802) (w 0x196a0a9c2011076 0x19e223bc6550966 0xecc23e40c38186 0x19c4058c3d70162)) (q (w 0x5b40c285290906 0x1cbc381866709e2 0x20f427488ef02ba 0x89c0cb822303f2) (w 0x32c2c8418583ae 0x17b438286370692 0x1b0c37a87350caa 0x61641481848b23)))) (q (q (q (w 0x82c2c883d70e25 0x17b431b84f105ba 0x164637a87350caa 0x16e60aa80130775) (w 0x30c2e0c1d71172 0x71428287628bdf 0x1d920e2c65f09ce 0x1b1431d87610196)) (q (w 0x16e230fc4f10f9e 0x5740e246398fb2 0x65c30f80b10c72 0x20a447785910bde) (w 0x229c08b81d7107a 0x30c0c28139025a 0x4e441040b18cbe 0x10ac44785d4830b))) (q (q (w 0x164612485b8838b 0x30c2f7c1d7030a 0x5b40c540b18162 0x148c282851f0ef2) (w 0x158c12489108317 0x2b60eb8185015a 0x17bc10187a30aad 0x1d82058c0b10186)) (q (w 0x62c28281f910f2 0x21aa061c4bb0a46 0x4b431886510196 0x19e20c5c1170266) (w 0x23ac32f40b18162 0x190409685ef80c6 0x83436085b88c3f 0x2b40b040398072))))))) (q (q (q (q (q (q (w 0xe6058861f0072 0x233c056c4150875 0x1a0c37b40b18a4a 0x233c481843a8c73) (w 0x12dc3f0463d89d2 0x19062ed85f3014e 0x76c25b86830e75 0x22f20edc64105ba)) (q (w 0x18f41134641873a 0xdb43bb463d8072 0x192608d882686db 0x91c01f84650705) (w 0x1e5417a81790fe2 0xaac3b6827b0872 0x10ec20888ef095a 0x58c2104247889a))) (q (q (w 0x10fc0bc87fb000e 0x87426683750f2a 0x104425684e9048e 0x1752003c44d0876) (w 0x233c21d4179911a 0x4cc1044247889a 0x196c2f088308413 0x2843aa81db0ee2)) (q (w 0x45c0998639080a 0x187c32f8139114e 0xd8433884e90072 0x442050c12d07c6) (w 0x1904322411183b6 0x1a6c2ee86250d8e 0x76c08880a083b7 0x197c45386390ce2)))) (q (q (q (w 0x4b427480390c3e 0xc8c08b81330272 0x45c30f83e30ce2 0x119a050c12d0272) (w 0x1e6c3eb82dd02f2 0x44645387550a0e 0x16b42ed84850be1 0x1f5c3b582dd03f6)) (q (w 0x239428e858707da 0x1aec16e820a82f3 0x22dc0bc85dd0c4a 0xf5c1b6829b0222) (w 0x82411086390142 0x197c453811709d2 0x4cc09c812d048e 0x1c8401c861f0c7a))) (q (q (w 0x1892050c039048e 0x193a088c8e50b02 0x1bda0bcc645097a 0x76e226843b0806) (w 0xc34153817f11fd 0x13140f483ed07d6 0x1bec0fd839d0986 0x1de42df858703b6)) (q (w 0x178c081851f0a3a 0x1bc4325862b115e 0x136422c86b70d92 0xe421680a109a6) (w 0x4e44538133022e 0x187c32f863d025a 0x8840b388908143 0x8740f241db8556))))) (q (q (q (q (w 0x1c38684bd03b6 0x1e35e88ef089a 0xcc0c481970fd9 0x12dc0fd81e903ce) (w 0x19dc38d80070e4a 0x18c435e86a50daa 0x1de428286ef08b2 0x62c065851f0a46)) (q (w 0x1af431885e90ca2 0x4b445380a10dde 0xe431e81330272 0x1492003c61f0cbe) (w 0x56446240339172 0x12dc33140a183ba 0x91c05041898cce 0x1bca003c039000e))) (q (q (w 0xdec21e40a188b2 0xc0423e80f50882 0x22e446782010a4a 0x62e09c819d044a) (w 0x76e10081330449 0x16aa0f2c4b50bcd 0xcc45c822700d6 0x22ea019c56303b6)) (q (w 0xcc0ee81db8b52 0x1492019c8b90ac6 0xd5a13dc3db1082 0xa9e27483e30852) (w 0x5c1ce81b706c5 0x14e4331842b08b6 0x11f400786790ce2 0x22dc1a380090026)))) (q (q (q (w 0x1f8c41d818b03f2 0xf5c1b088ef09d2 0x19c200bc27b054e 0xf5c00b822300d6) (w 0xcc13d88ef054e 0x11343d18346802f 0x1ae01c80070406 0x6de467818f01e9)) (q (w 0x19c42e7874507f5 0x19e421581b707ae 0xa9e0d788b70b1e 0x1e7c001856d05fd) (w 0xe1f583090516 0x20ec00b806b054d 0x1c0c5827b114e 0x5e30f865f0072))) (q (q (w 0x233c157818f0601 0x63e09085ea80d7 0x19c40f9832d08fa 0x38c03583d701ca) (w 0x19c2145c6f308b2 0x6dc0e283d7065a 0x19e445b84590516 0x72410c84010de6)) (q (w 0x65c13d88a7002e 0x197c01c818b0066 0x17ca003c0070c3e 0x23f4385401783ca) (w 0x233c056847c8067 0x7962e08006815b 0x75c45b818f0775 0x2843ef88b6831f)))))) (q (q (q (q (q (w 0x75c0c288a7031e 0x55c0f281970cf2 0x70c0e080950152 0x75c27484ad015a) (w 0xe400380b10cbe 0x10ec20a85b88153 0x126c42940ad919e 0x5540db82450826)) (q (w 0x9ec27485b9119e 0x75c01c80a91076 0x32c1d84007800e 0x5b422b853909e2) (w 0x1c0c1d9875f0e5e 0x23bc33c88b70cce 0xe60fc8759040e 0x22ea054c209044d))) (q (q (w 0x22e405481dd02b2 0xf8430f865f0072 0x2a600383d907ba 0x5b402980db020d) (w 0x19442f4870d014e 0x41e38f86a50d7a 0x15e406d80830e29 0x56c3aa83b1033e)) (q (w 0x121c277816d08ae 0x199c38188cf014e 0x1d642c788b70cc6 0x197c01c867103f2) (w 0xf741ec83e10c3e 0x2a410c821d000e 0xf84054819d020e 0x1d641ee86710cbe)))) (q (q (q (w 0xe60fc800707b2 0x18da041c8b91139 0x1c4c32a86ab062e 0x13c41a4836508ae) (w 0x72408b81330106 0xf841ec8221044a 0x20e1ee88ef0ebe 0x1d840d680590e29)) (q (w 0x14dc23881450452 0x14a42e188490b4a 0x13c41a480a708ae 0x199c38188cf0392) (w 0x20f439788b70b1e 0x1660cb88ef0eb2 0x8141a486e9102d 0x19c432f87550f36))) (q (q (w 0xecc1ee875f0eb2 0x2a61f081c507b2 0x1cd438b85350be1 0x41e27887cf0d8a) (w 0x1aac2ae826d0c6d 0x2a422b87130caa 0x67402c81c5020e 0xf8415a8083032e)) (q (w 0x1d64338861f0cbe 0x1d7c25f803907b2 0x19e400383dd11de 0x5643ab871480b3) (w 0x7740cb819d0cce 0x20e0998823044a 0x205c23a83490981 0x45c3af81af06ce))))) (q (q (q (q (w 0xf64110822503ba 0x1f82054c3dd0ce2 0x118c16c8473086e 0x7141ec83dd0632) (w 0x41e1f088b707c2 0x196c38c85350be5 0x13c4277855d0d8e 0x65c0ce81c5020e)) (q (w 0x20c14d87590152 0xf641f083dd0ce2 0x1de43c287328153 0x29c0fd86490a3e) (w 0x1aac36187370c6e 0x134c22b87130caa 0xf6427480830152 0x19e41ee867107c2))) (q (q (w 0x1c30f865f00b2 0x58c16440398072 0x105418080090882 0xe427488cf0876) (w 0x46c18b4039800e 0x179c09081f480b3 0x20e1f083d90d46 0x1bf2054c5630071)) (q (w 0x19bc3668701013e 0x18b432686a1020f 0x1c4404f8634828b 0x13bc203867b0db2) (w 0x3d4338848708ae 0x22dc2c787030cc6 0x54a04fc5150402 0x1d7c0d7870308ae)))) (q (q (q (w 0x1c1f083dd0fd6 0x2a401c861f0cbe 0x7743f1855682a7 0xe4054809f09d2) (w 0xf641f0861f0cbe 0x1ec20acc00707ba 0x22dc2da81c9014e 0x145404582230b1e)) (q (w 0x197c01c80a9013e 0x1d7c1ec83e10c3e 0x51400383dd02b2 0x197c1f085c90a06) (w 0x54c1ec85150c3e 0x6bc00383dd0ebe 0x162045c0a902b2 0x1aac31b87350692))) (q (q (w 0x115c38286550e26 0x54c0ac81af0116 0x1c1f083d907ba 0x231202cc0a90cbe) (w 0x15d4424847110de 0x22e39788cf09d2 0x12d40f687110b51 0x198c33880a70116)) (q (w 0x22dc3af81af0392 0x22e3f5883b0b1e 0x13a40ee87e301e9 0xe400383e107b2) (w 0x11d43d481ea813f 0x714054861f07b2 0x19320a2c00707c2 0x1e5c0a2862d020e)))))))) (q (q (q (q (q (q (q (w 0xa6c30f865f102e 0xf840e283d90152 0x41e00383dd0ebe 0x11d40c084b50105) (w 0xf840e283d90536 0x197c04f81070066 0xf6430f80a90116 0x16401c818b07ba)) (q (w 0x3d2019c00707c2 0x22c01984ef0e62 0x1c1f083d907ba 0xce05480390c3e) (w 0x1fac2f585a909ed 0x1cac1804083919e 0x22d40cf81f108fe 0x19c4041812100a6))) (q (q (w 0x163c45b81c9119e 0x13a410087eb1076 0x12bc07a40838cbe 0xcc26f808307b2) (w 0xe40c583dd0152 0x22e00383e100b2 0x161c2cc800306dd 0xb8428f851d0f8a)) (q (w 0x14c105888d05be 0x1c0437e85e5019a 0x18b4326870b0d9a 0xa6c0e2808b028a) (w 0x134c26c84df0106 0xf7415a818b0066 0x197c00383e107b2 0x10b405480390c3e)))) (q (q (q (w 0x12d4388400380b2 0xce0f686630b52 0x1caa001c0030cf1 0x233c20b824b0b96) (w 0xf640eb84e90b72 0xe003800307ba 0x1c0c33384330de5 0x1e2668443089a)) (q (w 0x26c190834b064d 0x7643dc40398696 0x20e241872e80b3 0x233c182408b8ce2) (w 0x2a6274809f8026 0x4c00780090ce9 0x58401c81078e22 0x2a201cc08b0ce2))) (q (q (w 0xf940c180030c22 0xc02c80390c2a 0xf741ec83e50306 0x47c2fd4039916e) (w 0xe40a9c8b7028b 0xe61f281830006 0x185a0acc4830ce1 0x46c2fa415b8136)) (q (w 0x49430d411b823e 0x1c0a08dc11b0bee 0x115c46783010fde 0x4fa0b1c3e50766) (w 0x4fe1118221033a 0x58e01c83d902c5 0x60610387a30b71 0x1cbc381844d0655))))) (q (q (q (q (w 0xc2048207030b 0x6040e483dd07ca 0xe422b84df0306 0xc0a9805902c6) (w 0x9f201cc3e50306 0x17ec02f87030186 0x1bcc33880ad0cce 0x5840c180030406)) (q (w 0x60c001813f07ca 0x91c0ae40ad87ca 0x17ec241809b1156 0x80c39786710de6) (w 0x4fe1f281830006 0x56a0b1c42d02b9 0x6120adc7e106be 0x17c041815b02c6))) (q (q (w 0xf940c180030de6 0x10240e487a102c2 0x4fc1f281830006 0x19c40b080ad03b2) (w 0x181c1a786f88107 0xf5c1d980f4815b 0x44207ac3e50106 0x1ba41f5411182c2)) (q (w 0x17c088851d0b0e 0xf941eb83b30de6 0x184c34085d0827f 0xb4c16e872f069e) (w 0x1f14461805b0416 0x2b402f81110a3e 0xc07a813f1182 0xf5c0b083e50306)))) (q (q (q (w 0x43a02cc0590106 0x16445b405b8972 0x60c001811b0142 0x5742ba405987ca) (w 0x113439786710906 0x23c26684cb08e2 0xf940c183e3075a 0x1e82041c20702c2)) (q (w 0xe1c003408f840e 0x14742ce858707d6 0x199c083820f0a3e 0xf5c10386f300be) (w 0xd3c39740078106 0x76404780070bf6 0xf940c180030392 0x28402c818100b2))) (q (q (w 0xf940c18003028a 0x1aa003c039116e 0x12f4381866701c6 0x1cbc241850b0972) (w 0x1eec0ec81070ce2 0xf841ef83db040e 0x15bc45d40398b0e 0xf9401c83b300b3)) (q (w 0x13fc1af403987b6 0x81c39781c9063e 0x23bc2dc85250ade 0xe1c1c687890a72) (w 0x41c338834b07d6 0x60c00180390bf6 0xe61ef83db07ca 0x20e10685630ccd)))))) (q (q (q (q (q (w 0x20c1f080a10071 0x23e2f583688073 0xc2fd80a18252 0x8940ce83e50306) (w 0x2b601c8117040e 0x49c2fa81290ba5 0x17ec092853881c7 0x60c00180ad0766)) (q (w 0x1c01c83db07ca 0xfac1c58662800f 0x2b622c87490073 0xe628e85870071) (w 0x13a407ac7e30b71 0xf5c13e8670821f 0x41c45b85fb0de6 0x1c0c061820f0223))) (q (q (w 0x105402f84590876 0x22dc46786670de6 0x60c00181830b72 0xe422440c387ca) (w 0x19c42fd86670136 0x11d408383e50812 0xf641ee810f0073 0xf940c180030186)) (q (w 0x105c416872a8187 0x13a406185b9119e 0xf5c0ac87548187 0x116408881070f36) (w 0x1e04482410f8de6 0x1bcc1a7810f0716 0x17ec333872f0312 0x60c00188b70cc6)))) (q (q (q (w 0xf7401c410f87ca 0x60c001810f07b2 0x30c0ec891307ca 0x60c001815309d2) (w 0x76407a403987ca 0x2c42c840c389d2 0x88c1138201033a 0x41a07ac12b07c2)) (q (w 0x120c056410f87b6 0x1024338872f0de6 0x43c1f281830006 0xf7c1f083db06da) (w 0x67427f81aa815b 0x8940d480330cc6 0x10240568201107e 0xf940c180030186))) (q (q (w 0x4ac1f083df07b6 0x13fc15140338072 0xc942d440ad8306 0x120c37e410f89d2) (w 0x120c31641118e2e 0x43c056411b8c76 0x60c00180c30812 0xcc14d83e107be)) (q (w 0xce01c83db07ca 0x3d2056c19d01c5 0x49431540e387ca 0x38c05640f58c0e) (w 0xc0198117044e 0x2b601c83e50306 0x674058824903b5 0x45c112818307c2))))) (q (q (q (q (w 0x22e40ed40b187ca 0x30c05680b10432 0x244a019c0330072 0xce27480330186) (w 0xcc01cc20d0ccd 0x2b606189148067 0x2082003c0070066 0x16540da4033826a)) (q (w 0x1e003863e8163 0x1cda071c44d0875 0x2382058c5950162 0x2382087c49508fa) (w 0xb744654127892a 0x2446841358b0e 0x1aea09fc00f02aa 0x18d429c4145918e))) (q (q (w 0x566241870482a7 0x1ae20adc4810e09 0xa0b1c6010696 0x6e40b940038772) (w 0x60610681e682e7 0x85a0c2c20d03d1 0x914075418b841a 0x63e106876081d7)) (q (w 0x206a0d4c3c5057d 0x121c2dd4087810e 0x6b624188088357 0x217a0d7c20d0a89) (w 0x8342a441b5890e 0x7161e4827c836f 0x1d0a0edc3cb0f19 0x11640c341e589e2)))) (q (q (q (w 0x79e10683b0830f 0xed20f4c49511ad 0x84c0d541eb8262 0x6d610981b48357) (w 0x1e0a02dc3c500b5 0x8540e241ed892a 0x76e24381da838b 0x3ea0f8c2dd0581)) (q (w 0x56439a40fb8122 0x179424185f082b3 0x8061d385ca83eb 0x81630984bb0c01) (w 0x1ae2104c23508d1 0x2464366420b8482 0x4c0a48276841f 0x233c0aa8009001e))) (q (q (w 0x1c141a686128427 0x92c1008788842b 0x33407f4201882e 0xc6c25d821481ff) (w 0x12ec38f420b8416 0xe1c37242158d7a 0x85e1c2838105ee 0x1861768061081d)) (q (w 0x23e432783cd0dd9 0x194c1e387108443 0x153c1e6866c8483 0x153c1e38674848f) (w 0x195c1e686f68493 0x1c541e3865684db 0x8c411982ca84ef 0x8d4118833c84f7))))))) (q (q (q (q (q (q (w 0x4400a824884fb 0x202c19b837c8493 0x22b2145c5c50772 0x96612682e904b2) (w 0x10614a80410701 0xee414ac13107f9 0xd040a7887a8547 0x91a153c25f10ce)) (q (w 0x9b2008c011002a 0x42123c5c505d6 0xa341a840118016 0xf2c32b42ab8466) (w 0x117415542af8ce2 0xfe413685c50516 0xbac15783b90b8a 0xd42145c5c504da))) (q (q (w 0x8ce2968233051e 0x922145c28b04ed 0x2404145400b8016 0x5ce0b987f88493) (w 0x1d342968297054d 0xd4411887d28517 0xe8c1d283f706a6 0x9f412c423188ba)) (q (w 0xe941dc845d0462 0x9b412485c50746 0x9743bf4231892e 0xe8c0088351049a) (w 0x1f7412485c5074a 0x4611884930606 0x1f741a885610499 0x9f212cc4930606)))) (q (q (q (w 0x4412c823f06aa 0xe9c1dc82310926 0x171412483a3074a 0x932118c2470023) (w 0xc0c139827d0fba 0x441fa82310926 0x9241d183a50772 0xa4c07540118b8a)) (q (w 0x14cc17383a704b6 0xe8c1d287d1049a 0x443ed85c50492 0x9d414988508023) (w 0xab401e40eb874e 0x1714175803d8a5a 0x4411087730492 0x8fe156852c8463))) (q (q (w 0xa2a123c01104ed 0x91c24983b907ee 0x2c11082310ee6 0x8c600885c50492) (w 0x8c411f83510145 0x2c12082490b8a 0xbac00882210ee6 0x2e00882210b8a)) (q (w 0x2a008c5c50262 0x125c44a42218546 0x17141dc81ee8463 0x201c11041ef8016) (w 0xbc42e286050d96 0xa5401e82218462 0xf600585c50772 0x882118c3b904f5))))) (q (q (q (q (w 0x7bc22e85c50466 0x441fe403d807a 0x8c42e283b91002 0x8c60f7803d0442) (w 0x104420b88d30e55 0x171201ec03d0462 0x2294383822110ae 0x201c14a403d807a)) (q (w 0x2c2e283b904f6 0x2e22e803d0442 0x2c2e2835303dd 0x7be4528671007b) (w 0x88638383c90ded 0x28a01ec03d1202 0x17141dc817701d6 0x2c1228243047a))) (q (q (w 0x2e008803d03de 0xc52008c429105d 0x5611b8235002a 0x225448084970441) (w 0x2e00585c505d6 0xfc006819b004d 0x197c0b3877c804f 0x28e0e88746807b)) (q (w 0x2c10683450b79 0x15c09a83ec81d7 0x16a09ac00b05ba 0x66c01d41778afe) (w 0xe64261403b8cbe 0x34c07541818302 0xce420e40eb83f6 0x124c20884130fba)))) (q (q (q (w 0x19e4278872e83df 0x8c616e885a8443 0x16c01a805101b9 0x15942be82c106d6) (w 0x115416e83ed0b0e 0x8c2028c00b050a 0x5dc08140dd8016 0x1f241e041038016)) (q (w 0x37609080dc82ef 0x8c630984b90c15 0x8ce42a803f0ea5 0x8f637c84550e69) (w 0x40211fc00b08a5 0x2c08241018016 0x90600583ee820b 0xdaa122c00b07d5))) (q (q (w 0x2c1f642478016 0x96600583e88493 0xcd212dc00b0665 0x2c198425d8016) (w 0x9ce005837084db 0xb0a13ac00b0581 0x2c16242778016 0x9f600587e084f7)) (q (w 0x205a145c00b0f49 0x2c413428f8016 0xa5600588488527 0x170a14bc00b0a15) (w 0x2c29442a38016 0xaae00585c6854f 0x139a156c00b0ea9 0x2c1ac42af8016)))))) (q (q (q (q (q (w 0xb06005874a857f 0x23320f2c00b03c9 0x2c0c342c38016 0x6de00581b6830f) (w 0x24620f3c00b03cd 0x2c00342c58016 0x3fe00580fe800f 0x22c20f8c00b03e1)) (q (w 0x2c10742c98016 0x2e0058216841f 0x8220d7c0d3035d 0x233c2344209846e) (w 0x5cc32142178912 0x98c0a441738c12 0x107c20e82eb0082 0xf3c1aa84290022))) (q (q (w 0x233c23585cb011a 0xd542448209042e 0xf4c467882e8023 0x12a41aa848910ca) (w 0x12a424484990022 0x12242b540118022 0x43442683cf119e 0x122425581550346)) (q (w 0x4646280a50022 0x972020c0d3036d 0x1dc04f408d8f16 0x218c46284890956) (w 0x20aa03bc8c50912 0x46008807707e2 0x61a03bc0550209 0x18fa052c28502da)))) (q (q (q (w 0x1f2413b410d87a2 0xc2c04085528293 0xc3c03c85528103 0x2fc03c810082ab) (w 0x14ec0d24079812e 0x75c4254097884e 0x69c04281f6830f 0x6963e282728347)) (q (w 0x7c20d3c29d05a1 0x135416e82490f82 0x1d3c08c41b789c6 0x7c62bf82728233) (w 0x134c02a814900ed 0x236413a414989aa 0x9442bb856704da 0x524290852304a6))) (q (q (w 0x135426984d1020a 0xe1c02d414980aa 0x9d43e4886a83ef 0x85e16982748413) (w 0x9b211bc34b0015 0x3aa12ec34d0136 0x26c03b40eb8726 0x4f409d85d30bea)) (q (w 0xf5431f4263822e 0xb2e1c58244853b 0x376142845501b9 0x1b3a157c59f055d) (w 0x100c0c042d186b6 0x154104418183f6 0x2204014814c83f7 0x116409a40298ea2))))) (q (q (q (q (w 0x536248875a826b 0x82616f82e10f3d 0x13cc12a816f113d 0x5be26984cf0a56) (w 0xb66049830b01f1 0x7f60fe81ff09f5 0xb6418480730179 0xabc21a40738126)) (q (w 0x7fe24885b2817b 0x8ac11784310db9 0xaf615e825a855f 0x159c10bc21707f9) (w 0xb862b983bc85bf 0xa173c05f04f5 0x2342e742e987a6 0x13c4003408d814e))) (q (q (w 0x1e33c872f0cbe 0x105445482190b71 0x6660cc88608433 0x22a2175c05504f9) (w 0x1a10fc5b9043e 0x13d2003c0c3110e 0x3a435a802d805a 0x8341c2888501da)) (q (w 0x30e1f08071101a 0x1af430081630171 0x1b43b48117025a 0x1ad4130802b0ce2) (w 0x83436082b101da 0x1b612784e109aa 0x4b43da833b09d5 0x203c036806301de)))) (q (q (q (w 0xf8444c81b90186 0x1c440182d3101a 0xac013819480db 0x22643b78113010a) (w 0x9e40683e100e2 0x2e61a5809d04b5 0x15cc05c825f0ce1 0x1af430082490b0e)) (q (w 0x4ac098812d028a 0x13541068027022e 0xb4c406824f09c2 0x9e0b0806d1006) (w 0xffa036c25f1145 0x2cc33887991056 0x254015806d032a 0xf8444c84e109aa))) (q (q (w 0x4c408b824f00e2 0x5840dc8063025a 0x39c016819480db 0x226403681150f66) (w 0xb4c40683e100e2 0x22fa036c1611006 0x2034038820d005a 0x87420d40c38262)) (q (w 0xae01587e709d6 0x18c03680c30f6a 0x22640dc880d004e 0x9e0b0807107c2) (w 0x64c03480250f99 0x1a1a012c19b00e2 0x42401483e10056 0x22a2014c89900e2)))))))))) (q (w 0xa343fb83b70496 0x21c10e82030052 0xf84012800d0112 0x6e403181310256) (w 0x5d40cd879c801b 0x39c0ca802d034e 0x3408a87b301de 0x3603883e11132)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,123160269013145),(2,14794586003383372562438),(3,15034212535),(4,1867911),(5,302207133539606031787214812046776286314518),(6,512568536149363377157425324087),(7,1867915),(8,2040033),(9,1867923),(10,1108019112083669174),(11,1135026962529476624),(15,6937411064062484277705970576605191),(19,932356185284665399),(23,3122240455364105195389349438561857214248787978),(25,12349317265),(27,128451098641342737766514699),(28,1523775),(29,128655344197678),(30,12281298987),(32,27808651491857247890653213),(40,95792116447324614749869500904668966060104678631505937),(44,15302647967),(45,12765628834750780792858),(48,1058467972115472523),(49,102816552321087),(51,134156727763122),(53,129207247683722),(55,113811266068615),(57,386607293526248905388787115886390836117521),(59,86441110967250403264217105),(60,5801462419665033234209012604674067),(63,19949416080169151672434694),(64,16617236416925606785221221818539524102),(65,2072639),(67,103366643605651),(69,16644751479),(70,292180146433507673361743077390),(71,1179664),(75,37481017324501010477375506),(79,1108019114298523862),(80,79171347030041),(81,40878345185219534017054552869526773782),(82,2170443156859309931684232843091982),(84,1094500068743659734),(85,11677458487),(86,138553431908535),(87,616568497505045712391198146712),(88,138554170097787),(92,103367511445549187200376857),(94,2596450522304369891319141471076394),(106,123615100291544634567647238),(110,316944992401814773203051208721),(111,27203930368164196423786506),(113,1139539913509126318),(117,40878689812870283938162433041975697437),(122,7600761203479598972961),(125,703177749821795129833250037772),(127,18279055385199452562223907928438652942),(128,10551816850933027127318),(129,2170445636063934506370168323784718),(130,10551816850933027094542),(131,1785946),(134,15101255863),(135,1135040712062476471),(136,1117012568717582426),(140,130869577672552277822644249),(141,1117010365802012700),(147,1135040709176778930),(154,316941969902739739749866799121),(159,1867943),(160,1324083581899038726),(164,1438534193373747087538726846494068736870498321),(165,873792345753075846),(166,9113533845610140221579),(167,124804368777350),(169,1277980),(170,16617236399593237087901235419493253126),(172,1117021364810604650),(173,8634085150470546735193),(174,15704998011),(176,1294399),(177,7896044216647773003834),(180,1801508028521545780),(183,529539513112485302137709621561208896372742),(184,896305464738879200474060775435),(185,963870386419859479),(187,12359755408787904864270),(188,981886983952359454),(189,128654538793098),(190,130305752514731),(192,4237569023252361173392255620607114772293591066),(194,11585104750433446215706),(195,123707676090521),(196,16912957563),(197,1801474489188728862),(198,1135009371282956318),(199,11142315338119512449038),(204,1433745),(208,1116996073896018072),(209,842273747041968275),(210,15385134046661587845146),(212,12322906976431257542726),(213,11437373169657520111647),(214,113643749955257344492765209),(215,264946673683342639256731623438),(217,135252279713912),(218,11437373169657520209951),(219,240188175830133774456746811406),(226,86441406191725022686732313),(234,693282995252667918627511648273),(237,26599578080272879938953242),(242,299617157098822180734593597472),(243,316949526648482626907777875994),(244,1094477526137757831),(245,123705729638542),(246,9298276039463032807607),(247,133606032531671),(248,10588980587497104424986),(250,1117010364996706320),(251,12766142253354638237722),(253,2231263150686984742230787879026705),(254,117270416639030957860732957),(255,133606435258534),(256,76473634983210179100418262),(258,1053944577587634200),(260,117269494288329120636485649),(261,74962034856206089942163545),(262,516155),(263,1540348728224276502),(265,135255232790734),(266,1053965470590263392),(267,6774881947740836619362856755347470),(268,1067475719918379183),(271,1026943322869325985),(272,16644833409),(280,1053962169773678616),(281,1094478076094898315),(283,302207133539606031787214812046222839455766),(285,14794739153262386675778),(286,1117021364273741935),(287,2596448046424512636448182318333984),(288,12987084341976047943712),(290,12987084341976316444704),(291,12765696388745191374922),(292,12987084341976316379168),(298,2900067),(299,1468220762355195910),(300,12987084341976316444752),(301,12618104419557713690646),(302,103367622220589222437576729),(305,5801326268327076177869042587263004),(306,8966176093292985958600),(310,12618104419557713788950),(313,12765696388194831515674),(314,12322920481182758551566),(315,12322920481182758518798),(316,2231260673295601322999361935982606),(317,12322920480632667160590),(318,2596450522304369688620871469678606),(325,292170776262191395368325005326),(327,2596450522304369846279847602012192),(328,129207784661197),(329,10551803340134145040406),(330,2596450522304369688634067220054038),(331,15237587132714522099774),(332,8966180598542149206220),(333,1135030266030686301),(334,15100993695),(336,35363515455182450766987270),(337,2596450523211359444474287360557112),(339,15938563407515485061182),(340,128452353245149422426865676),(341,15348267597156779409470),(342,15790989454925808648254),(343,13356496618756112220227),(345,138554170474672),(350,846786654278452288556441452559),(351,2596450522304369688620871469711382),(352,2596450522304369846277648041885728),(353,6774904225824438300009259652792334),(354,1540295949585768470),(356,106390195055573522660458525),(357,106390195055573522862243872),(358,135255299653752),(359,8191286710618138198097),(360,626472924476817982466171535513),(364,703175635050066454381190127628),(367,8620581221673138627942056622374926),(368,15237447501882203758617),(369,247617025176164643819313709072),(370,8670969627573977489550),(371,100949364577342809379823647),(372,122609439457433),(373,21270122678717397116506586124912869393),(375,104576031414278396255133725),(384,1867947),(393,126034796753829742013726740),(394,74357904041848494076903570),(397,1117021362931589240),(402,135255299899598),(407,2474746153001084556514479980462106),(419,15839617252),(430,1139541011677962287),(458,123315045737123898500644930),(468,1139544312226996437),(471,1053944577990287390),(478,12618009843415447429145),(479,2596420805395754710868862205214752),(480,10551974489564368805902),(481,2474746153303426691882579531448342),(517,31737992492042912719716392),(518,135255098466502),(524,1867951),(535,125356943564954),(542,125356876382362),(548,10551947470165694996502),(549,1639378441399312428),(551,16510574807),(552,16510574799),(558,1876176),(571,1135035759562022942),(573,104576695564619044209549341),(574,1867955),(575,9298276041113441419442),(595,125357010575521),(600,1004388484850630684),(612,272370687399863996052251295758),(621,304559849242337851056201089046),(626,100948516031621766676881415),(633,14351864145614343323654),(636,1004402778501988382),(637,14315123789751604543522),(638,14942159955973048975366),(639,136355683942519),(640,539769061058762446553242501160),(641,3449143),(644,136905708290214),(646,14499591248083033849922),(647,3449113),(648,3514649),(649,3547417),(650,138554170359931),(651,1053955574985613390),(652,3416349),(653,3547421),(654,3383583),(658,129207918911647),(659,174244180207741280948133225608828426600473),(666,264946673646399610962649014289),(670,3383607),(671,1117021365079072888),(673,3547447),(677,930969599633477189229053665305),(678,14647165200672710262850),(680,14942313105852063088706),(682,16980582628),(684,1116972981198831736),(685,1053922586415644778),(689,2072763),(690,3383631),(691,3481935),(692,3514703),(696,10551929453568162258970),(697,3383639),(699,3449175),(700,3514711),(702,3383643),(706,302083665936084429574922018841),(711,1490998),(716,12765709898993713274909),(717,3383659),(718,3416427),(720,15839338695),(722,316949526353235657380768178207),(723,1053944579600900150),(727,1013431975908999261),(732,125359292350647),(735,3416445),(741,74357941011906633402073300),(742,125356675031201),(743,10551929453568162258958),(747,139103993299131),(759,100067236380735),(765,1245208),(783,100067236323391),(788,299607786669183913019509448718),(799,1818807),(815,1425454),(817,2064508),(819,1523770),(824,1753174),(828,1835104),(830,30226318708694410943070226),(840,1008906383766847551),(842,102815746990234),(858,837749804301860922),(873,1134987379708313724),(879,118209178230830),(880,1139544308938367130),(885,1094477526070542490),(889,1687630),(897,1917034),(912,16912490593),(919,2031736),(927,3449209),(928,16510476447),(931,40878345185219534017054552869594128406),(935,3547423),(936,1058448728514674830),(937,1094478076094898346),(940,128657491705979),(942,136351656632407),(951,8191286710067912761498),(952,3514721),(954,240187873635572358946872336410),(956,3416379),(963,13355992209000575574090),(964,16980418780),(967,1135043459901522039),(968,2547999),(973,3514655),(975,14315123807345938333762),(979,1117010367815278650),(982,2028466290842674116885172300431366),(983,135256239546546),(986,932341340804694166),(990,16510623951),(991,12282355854),(994,3416411),(997,316948316947796188837672386582),(1002,2393542236974530736983432948293646),(1012,16616688715103144019930474951534026758),(1017,116009685147786),(1023,139104597278907),(1026,86441553801713007995387935),(1032,3186787),(1033,1094498968359362743),(1034,2028466291749516060052333485178886),(1036,1094477526137757862),(1039,986391685037965471),(1042,1108013066850058414),(1044,128656685785135),(1051,15302254734),(1052,316948316947796189387226865689),(1056,129207985979598),(1057,930969599633477182631983898649),(1058,15101321279),(1068,264948488215860274008162443278),(1070,247615211787444229074806390802),(1072,1441967),(1074,1990878),(1078,12617969311018801094687),(1081,136904365752494),(1083,15302254607),(1089,837769594638655542),(1091,175),(1092,16577380406),(1093,240187873930756292923244126234),(1094,86441553689108172293513230),(1103,896305464738879200475201789994),(1115,1294366),(1116,1876144),(1122,242),(1124,1761439),(1127,227),(1130,819750799357239312),(1132,2028466291749516073564784185065478),(1137,981870484633411611),(1142,139100771729578),(1143,2072825),(1144,46),(1165,1825580289944514897476308764278790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2095307,get4 s2095307 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2095307 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xf843b780850225 0x1dd435d402580e2 0xa610680c501d2 0x10c106806f0d69) (w 0xae038819b0322 0x109421488430d89 0x138426a820d08be 0x9042c5873f02fa)) (q (w 0xa43da80b302c6 0x4b43128601059e 0x9435e81170256 0x64c0c8802b03d6) (w 0x9c13f800d0336 0x135410683e100e2 0x3605586f302c2 0x58434f88890e81))) (q (q (w 0x5841f0863f001a 0x13a431f400d8de6 0x1cbc2768662804b 0x1c1e986f2804f) (w 0x1ebc18040298c7e 0x53c11a88128057 0xb63a980870296 0x6b2021c3cf000d)) (q (w 0x49a034c5210e7e 0x80c28a406d8406 0xb6119802c80df 0x53c0af817b0345) (w 0x1c646287f31026 0x21646284950055 0x21437580f300dd 0x20640e1802d00e2)))) (q (q (q (w 0xb6462849503d2 0x1d4c016806d1189 0x231424a802b118a 0x10e021863e805b) (w 0x17b2016c02d0eb2 0x18da036c5dd0976 0x5ea037c6250976 0x8940f9803f0336)) (q (w 0x45c01fc20311da 0x12cc381407182ba 0x1b4a038c0710cc6 0x32042c55b0966) (w 0x13bc164408789ca 0x2ae241825c8113 0xb9a061c4ef0595 0x121c05c40e788b2))) (q (q (w 0x3a642c800c8173 0x227a076c4110401 0x6dc00640ef8972 0x236243808c8213) (w 0x292089c4f1047d 0x115407f40a5841a 0x206116808081ff 0x1ca075c4b501d5)) (q (w 0x12e402840738246 0x3be22a80ee80a3 0x102a028c0dd00a1 0x9a4122839b0616) (w 0x12cc394800881bb 0x3cc07880850cc6 0xa82042c0b10a2a 0x6ac0da84a30042))))) (q (q (q (q (w 0xd42e74021806a 0x10f405840f19236 0x198c2598729010a 0x135c267854a810b) (w 0x3ce43288c48163 0x12cc39e412787b6 0x1ec04b41458e6a 0x2fc0dd81b10622)) (q (w 0x137404e81d10162 0x150c289834d09ae 0x25e2b985b10af6 0x23b446284910055) (w 0x80c40f402b810a 0x12e4083414b810a 0x52e0a5814f8e06 0x57e39384bb0d7d))) (q (q (w 0x58e36e84bb0d65 0x5d604287890aa9 0x2e4135807b10b9 0x15cc06080bf0376) (w 0x16dc2d885130a86 0x44c25182a50616 0x19c0e8847103ca 0x135c26e84cf0636)) (q (w 0x1d641b08071118a 0x169c04e816302be 0x1ee17b834b005a 0x543d783ab05a1) (w 0x231424481dd02ea 0x5ee3ac8085005a 0x6d20a5c14b02b9 0x15ec04b81e30a86)))) (q (q (q (w 0x133c03d886d0a4e 0x1c426b84d909ba 0xb42d38085097e 0x5f624e814b075e) (w 0x132c1bc83770015 0x231426b84cf00ce 0x2e1a4808500e2 0x11e40ba817b015d)) (q (w 0x5f2057c085118a 0xfc0ae417b83a2 0xd24089403f810a 0x2c1b980668227) (w 0x135c18d811308e2 0xebc0538071118a 0xe1c01685a70296 0x2143ac83a7042a))) (q (q (w 0xfc10d81c90056 0xddc1b982368017 0x774236820506f2 0x133c005848908f2) (w 0x29c03888c509ae 0xb42d3814b075e 0x2143ac83a7042a 0x1224057400b8056)) (q (w 0x14c0a040af918a 0x4e429781bf00da 0x73c10284fd00fe 0x199403d80230396) (w 0x96c06480c70042 0x15c42e7829310da 0x1d3c2a185730e7e 0x9142c985870b16)))))) (q (q (q (q (q (w 0x2c057831b0692 0xe9c1d6821500de 0x135c26e84cf070e 0xfc18e808500e2) (w 0xebc05381630eb2 0xb401585a70296 0x145c1ec837e8017 0x13742b88077018a)) (q (w 0x372010c0a70eb2 0x21b412d84a302ca 0x1cfc2bb8587093e 0x1bc01085210a3a) (w 0x133c09c813300da 0x29c0b1815f09ae 0x5ec2d340538692 0x5d418d8349005a))) (q (q (w 0x82203bc02b0016 0x904027839709e6 0x1d3c2c385cf048a 0x31c2bd85730cca) (w 0x136c13680cb0192 0x13e05384d7099e 0xbdc033847100a5 0x4cc036806f009e)) (q (w 0xd2403b82050272 0x169c01f8071118a 0xebc0b1815f005a 0x2c0ba831b0296) (w 0x11c4034404f8056 0x231426780670042 0x1b40a583af00e2 0x4ec10281d1027a)))) (q (q (q (w 0xc6c01f804f042a 0xac2d3800b02ea 0x32c04b4021805a 0x8417b84db04da) (w 0x4dc102820b00de 0xc6c02782150276 0xebc053800b02ea 0x135c01f802b0b4e)) (q (w 0x21425f8071005a 0x1d62005c14b063a 0x124c22780850ac6 0x2e462800b0ce2) (w 0x22da003c0070c7d 0x18b2010c0070262 0x21141e8813704c6 0x7d408c82a68057))) (q (q (w 0x5c2e885e50ba6 0x44404d82ea802f 0xb637e860b0bce 0x211408b888d0055) (w 0x60440987a68057 0xbdc0ac84ff0806 0xe4c066847b0b32 0x16fc156878f0236)) (q (w 0x147c3cd87790f8a 0xb400b80550056 0x4ec08b80430052 0x94010813d026e) (w 0x1c31f884507a2 0x210408785b8802f 0xad400b88c50a2a 0x5e31f80430052))))) (q (q (q (q (w 0xad40128325043d 0x5c22c865f07a2 0x9c003863f0052 0xe441c78550802f) (w 0x157c0008256805b 0x112a000c50d0cfa 0x10d401fc43102fe 0x15442cb85a304aa)) (q (w 0x133c0fd82d700e6 0x3e2027c4d509a6 0x13cc023839f00fa 0x15343cf85010b06) (w 0x11e38786d10ce6 0x11c16c82fb0fd1 0xa24141802f03a6 0x1c3c3688673009e))) (q (q (w 0x11e1a6809b03aa 0x31447186e10d75 0x14642ce850f008e 0x944129851f0a42) (w 0x26c31487d5020a 0x179c3898715069a 0xa437e860b0c5e 0x4ec08b804307ca)) (q (w 0x84003813d026e 0x13542688017097e 0x134c2678786808f 0x14c02782e280a7) (w 0xa1417780ff0722 0x147c2ce87c50a32 0x33426485210a1e 0x1d4a027c4d509a6)))) (q (q (q (w 0x5ac01d40538406 0xdc0b380530d86 0x52416b8815008a 0x1c9c2f6873311b2) (w 0x944129804f0cfe 0x26c05587d505f2 0x12fc08b8029069a 0x15dc29184d509a2)) (q (w 0xda01dc0cd0a42 0x1e7c022816f007a 0xb6c12982fd102a 0x9e41398391071e) (w 0x174414282ef03f6 0xec2fc86130c1e 0x16743e28523099e 0x134c06684c90a3e))) (q (q (w 0xde08b802909aa 0xe441c782db0001 0xbbc0fd827904e6 0x17943808705050a) (w 0xf9406684c9006e 0x1f1426a84d3099e 0x18fc023802b0a3e 0x45c09d813d002e)) (q (w 0x601480070042 0x3642c183a10205 0x94416b88150a9a 0xbe43ea8149003e) (w 0x18a41a6809b050a 0x18b42e985f50c6e 0x4313861d0c66 0x148429185770ace))))))) (q (q (q (q (q (q (w 0xf94014863f0056 0x4f409b813b022e 0x5c25f8021000e 0x11c26a84d309a2) (w 0x113442083468003 0x5c0218029056a 0x1a000c001006f 0xb2000c001021a)) (q (w 0xa1408181fb05b6 0x4397402d819a 0x6b40e485b88003 0x184c22a82ac8077) (w 0x1e6c39f803b0462 0xee24180290a42 0x414015809b0c15 0xf6422813b022e))) (q (q (w 0x864156835d0cbd 0x131c3ff84cb0eb2 0xf43cd803b08e2 0x10c01482b50906) (w 0x1e2442280210276 0x18fc00b800707e6 0x3ba01dc0370002 0x168c2ce8255007e)) (q (w 0xb428f81fb0b2e 0x33425c8455050a 0x1c0431687050056 0xec36686fd0bca) (w 0x4dc08b80430052 0x5c25f8021027a 0x1c31f884507a2 0xca40d24017806e)))) (q (q (q (w 0xa1415f851f04f2 0x1cd404d80cd111a 0x14fc38b823d0e12 0x5c15a86170c76) (w 0x18fc1e88845006e 0x4ec09b80210002 0xa40218117000e 0x1543df85d88003)) (q (w 0x84000804d00be 0x60038029027a 0x221c32f805f116d 0x1c014863f07aa) (w 0x11f405b81c6802f 0x1174009813f0012 0xbcc31f84e907a2 0x67411381d7000e))) (q (q (w 0x26003829d0002 0x22c33380eb1189 0x10c08381530cc6 0x9401488f108b2) (w 0x2b4003863f07a2 0x1c0a010c0270c7e 0x38c0cb8667035e 0x88c11381f90406)) (q (w 0x85a012c8cf0306 0xe1c45b856707aa 0x61402085850a8e 0x16a015c0d3097a) (w 0x22dc3e283d50b5e 0x63c29a82d30a62 0x7e41128197014a 0x1c0c142816d0056))))) (q (q (q (q (w 0x60c33380e301a6 0xae09188cf08b2 0x14c41fe87c503ed 0xb6052818f05a6) (w 0x1042a3838705bd 0x65c11281f9030a 0xa140b683d1005a 0x12f406987030ce2)) (q (w 0x158c33380e30056 0x54c01281d70bf6 0x840478107119e 0x2400b8043000e) (w 0x447884590306 0x9c0f340178052 0x14d2010c1f9040e 0x61c0cb85fb023a))) (q (q (w 0x22c45b8021044a 0x5b431f83d107aa 0x23c01488f108b2 0x5c08384bd0012) (w 0x60008043000e 0x260358841001d 0x3e0218029056a 0x406d829d116d)) (q (w 0x41c333800f0e06 0x2312000c043000e 0x233c000856303da 0x6cc09f81c08003) (w 0x123c0ec849d059a 0x7bc23e40018002 0xce409f8422800f 0x7bc249800708de)))) (q (q (q (w 0x12d432d4007919e 0x1c275400f8c9e 0x220c35840178926 0x9647781888043) (w 0x9436284bd0e2d 0xa61428274804b 0xf441e780ed013d 0x682015c8c509d2)) (q (w 0x552016c001040e 0x1c462403784de 0xf62bc826c8077 0x156201fc24f0171) (w 0x19c2020c0b50166 0x5e4628487002e 0x10e09f88cf0a11 0x1ab424884030b95))) (q (q (w 0xc1c049831308e2 0x205444580cf0f5a 0xc741a5808704a2 0x17fc33086a70b12) (w 0xa1c14086230c3e 0x15c1618277026a 0x9242c385650422 0x13541b0812b0536)) (q (w 0xb7427182b5022e 0x1a44006812f11aa 0x12fc0b085ef0262 0x232433840458002) (w 0x1160b08045008f 0x58402286df0ce1 0x111414c8696809f 0xa7c02482a90886)))))) (q (q (q (q (q (w 0x23643ba80d1102a 0x2e41de82510d32 0x17f4310804f010e 0x11434586930cba) (w 0x161c2c685650ae6 0xa6c46a82dd0492 0x4c4095812f0d22 0xd8430f85ef022e)) (q (w 0xad425f816109aa 0x22022c001001a 0x13e00682b506c2 0x1062029c19b0565) (w 0x156022820d0d82 0x1dd202bc8c902b5 0x1a6006828701a2 0x1ae39481c90b99))) (q (q (w 0x1ac017809d008d 0x18c09787270bda 0x20da017c1610002 0x11e022819b1172) (w 0x27408a83df0ce1 0x134023406b812a 0x1a40178029008f 0x13c022800d09c6)) (q (w 0x161c2b285930a26 0x15403181170186 0x4bc047402f8002 0x584000805500c6) (w 0xbc02382c280db 0x138c06185870aca 0x1b416e804f056a 0x1540318117001a)))) (q (q (q (w 0x534020402f8002 0xbdc19e833f091a 0x16c123824f018a 0x15c1ef82850352) (w 0xd0c1a7834b0ce2 0x15940968131001a 0x135412485870afa 0x1060008063022e)) (q (w 0x13cc27d81fd01f5 0xaa40678023088e 0x1243ba83bf0212 0x138c01782390502) (w 0x164c28d858d00d2 0x10408b84d50492 0xa6c006806d05ba 0x403181310256))) (q (q (w 0x114027805506c2 0xbe25a84bf02c2 0x50c0a380ef0cfd 0x8a40d486dc808f) (w 0x166c023802f0093 0xb7412485870aca 0x13c00684d500da 0x4c4095829b022e)) (q (w 0x584000805500c6 0x18da017c361097e 0x187431385d300a2 0x1ac0e680c0808f) (w 0x31406780050316 0xa402d804d0046 0x3f400684e30352 0x1ca420c400582a2))))) (q (q (q (q (w 0x1a40188183000a 0x144c106812f008e 0x161c2be85650b26 0xa6c00682dd0492) (w 0xd840b081310256 0x4031811709aa 0x1042c385650092 0x1b401782dd0492)) (q (w 0x135410684b5008e 0x45c0278045001a 0x4c4095829b025e 0x584000805500c6) (w 0x1062002c361097e 0x403181310e3a 0x11402a800502c2 0x17d443b80e8800b))) (q (q (w 0x183430886130ba2 0x4c40278045000a 0x18c096812f0256 0x160b0800100aa) (w 0x1a52006c3490111 0x3c408040298602 0xe2416a8258805f 0x1061f080f28063)) (q (w 0x19e2022c4f10481 0x23bc11040478e42 0x13e46788728093 0x460138011008d) (w 0x42013c4911189 0xac43240478092 0x464628011008e 0x2312015c2f70079)))) (q (q (q (w 0x19c462403d84ca 0x15cc15e85ce808f 0x29c2c985870e9e 0x1e00380a88093) (w 0x84a028c0f701bd 0x1561e883d309d2 0x231202bc46b1189 0x100c462405b88da)) (q (w 0x1a6008824080cf 0x1292035c0110489 0x44250406d8022 0x1c6008827c80df) (w 0xa52039c011051d 0x442d240778022 0x1f6008829680f7 0xa9a03fc0110545))) (q (q (w 0x4415540858022 0x22e00882ac810f 0xafa047c3a91189 0x4441c40958022) (w 0x27e2e588c48137 0x1d1a052c0110581 0x11fc46240a98022 0x2b618a88c48157)) (q (w 0x28a057c0110f95 0x5446240a38022 0x2ce0ff88c4802b 0xc205ac0110179) (w 0x1c46240118022 0x1a8c00286b0800f 0xc622b865e800b 0xd2c28e858700d1)))))))) (q (q (q (q (q (q (q (w 0x67c02d40b7838a 0x1be238806e80b7 0x16a05ec5a10819 0x2f4126405b88e2) (w 0xa44013844d011e 0x844002408f80ce 0x22e40cd8824800b 0x401384130822)) (q (w 0x112406d81f0817b 0xa605e8028818b 0x1492009c0bd0025 0x2f402c40c7817a) (w 0x32605e842e80b3 0x10a065c0bd027d 0x2f42534043817a 0x1e05e8006819b))) (q (q (w 0x23a02ac0bd00a9 0xdc060408f817a 0x5e201bc2a5017e 0x3ca05ec00f0ac6) (w 0x29c10740cf87ba 0x39c36480cf0d9a 0x3ca067c22b0452 0x15e4067864700b2)) (q (w 0x844259808b0ad2 0x1660c18031090a 0x1b9c02c88870d1d 0x14c02740598ac6) (w 0x16437188ef0852 0x2d2027c42d0372 0x8ac32f803102da 0x8342168163045e)))) (q (q (q (w 0xb1c36440538d66 0x110c026846104f6 0x16740b382af0322 0x22c04380b50ad2) (w 0x10b4117822b0452 0xf0c1f3832e80b3 0x1b3405380db018a 0xf7432386d50da2)) (q (w 0x1b241f087bd08a2 0x8a4274805908aa 0x10b40b1822d0456 0x5c029819b041a) (w 0x5e079804f0d66 0x13e243803b0d99 0x175a029c0cb0ea1 0x30c03586e7070e))) (q (q (w 0x14c17486030696 0x234402804d0d66 0x5c36e822d0452 0x15ec3a783d90da2) (w 0x29c16285730b0e 0x1361ee86cd009e 0x180c0ce886105d1 0x134090811f0bbe)) (q (w 0x39c0bb8602809b 0x221c347800300be 0x8a436a804d0d92 0xf3c004404d8456) (w 0x5c36e804d07a6 0x31c079400981e6 0x5c36e80090c8e 0x5e212806e8013))))) (q (q (q (q (w 0x2600480010d39 0x136013800709d5 0xf3c32d811f0e49 0x13602680f307b6) (w 0x19c059801700ad 0x6f40cf81570016 0x140c39f84850376 0x32408580f2802f)) (q (w 0x401c8063019a 0x1432f403982c2 0x5840008039024e 0x221c00140058106) (w 0x13e27480428073 0x212029c34b00d1 0x1d3c24380b9056e 0x15e00285210aee))) (q (q (w 0x140dd87910201 0x18e00281ba80b3 0x1c2034c0050379 0x14039406f800a) (w 0x1ce002807680e3 0x1fa03bc00500f9 0x14043407d800a 0x20e002808a80ff)) (q (w 0x1e7a042c0090475 0x1404a40878012 0x23600480d48117 0x1f5204ac0050149) (w 0x1405440a5800a 0x2ce00483948153 0x28a05ac0091235 0x1403c40a3800a)))) (q (q (q (w 0x24002802e80f3 0x260048036805f 0x18a002c005002d 0x16c0394017833e) (w 0x42c7403780fa 0x10e245804280b7 0x2da039c4830225 0x9c002407d823e)) (q (w 0x9e15c825a800b 0x1f4290800500ad 0x17c30c83c103a2 0x29c392865f0006) (w 0x1bec32d870b110e 0xf5c027873d07b2 0xf6c1e780010d62 0x260e880088007))) (q (q (w 0x8c13382a50101 0x15c40298071006a 0x1dc2c3811f0782 0x15e404e826d0f36) (w 0xa240b840238106 0x15e0708028809f 0x1e412d801d005d 0x14443cd85790182)) (q (w 0x121c04c81b50a82 0x1e400c80b4803b 0x28200cc0350182 0x10c0ef402f8332) (w 0xce00080bb0066 0x184172804b00e9 0xf8403282ed033a 0x45c01980f50c6e)))))) (q (q (q (q (q (w 0x116401881250176 0x47c01788b70cbe 0xc402085e28063 0xbc32f8459116e) (w 0x2b2017c129023e 0x26402c403180ce 0x47c32c403383a2 0x39401440418c2e)) (q (w 0x232007c18d001e 0x5c023402980ba 0x1cc2c984710a86 0xaec052401780d6) (w 0x11e0248053056e 0x18a011c02300f5 0x2140b440498a86 0x24c0488271054a))) (q (q (w 0x1ac04480b100da 0x16c405f80c1008a 0x150429e85110ee2 0x744005819f00c6) (w 0xd2c3384045869e 0x15433c803b0bf6 0x14e02087228097 0x1abc32c80470df1)) (q (w 0xf4121809e80b3 0xf8401d84e900ce 0x1242bd403d87b6 0x15c405c81e30093) (w 0x140518521049e 0x74404e84e900ce 0x17e03380a880bb 0x27427480b9049e)))) (q (q (q (w 0xbdc170406183a2 0x5e03580170b0e 0x1a4035801b0011 0x144c2a185870182) (w 0x26c2bd857301ae 0x17a004c0b903b6 0x17e127801b89d2 0x2e2032c82911e1)) (q (w 0x2ac127819f0092 0x27427480670036 0xac01b404983a2 0x23a015c4e90106) (w 0x2ca01bc4e9002a 0x1c4037808b0052 0x1a9c33080030042 0x2bc1b084f90d36))) (q (q (w 0xec33883d90d3e 0x1c1ed8173006e 0x401d86710eba 0x15e401340218096) (w 0x169c04a808300de 0x12c27c869f0042 0xf641b086710eba 0xec00383db02e6)) (q (w 0x23c00140218002 0xf6c32c8023096e 0x9e36286850e5a 0x17400d8097007d) (w 0x12fc0e8802b03a2 0x62014c3db116e 0x294006857b0a26 0x14842c580b903b6))))) (q (q (q (q (w 0x74400d8005049e 0x63425b8665096e 0x74401580290006 0x19c43ae804b004e) (w 0x1c1ed817306c2 0x427480150076 0x8c32c40038042 0x1639686850636)) (q (w 0x67c25d86650039 0x2c0af80450e06 0x140e8802b075e 0x1d7402580210006) (w 0xf6c0b983610ce2 0xe000803b000e 0x12439740058ac6 0x19c43ae804b000a))) (q (q (w 0x1602d80010076 0x1a1401185630289 0x36338875d0e5a 0xef4058831100a1) (w 0x14442bc85b1017e 0x18c01a85410a7a 0x2c0cf80330516 0x340e8802b002e)) (q (w 0xd84338875d0096 0xec00383db02e6 0x16c00181e10002 0x158c23b400b800a) (w 0x2c32c81d10056 0x12c001805b000a 0xf6c0b986710eba 0xe000803b000e)))) (q (q (q (w 0x1aa002c1d100bd 0x161c05f801901ee 0x15ec2b9874f0a26 0x2e40ed80a50012) (w 0x14032400983a2 0xd84378866b0012 0xf6402c88b7008e 0xf6c0b980030b1e)) (q (w 0x4338875d000e 0xe33c804b0076 0xef417b80130061 0x15c01280830af2) (w 0x1d7427480410c76 0xec00086710b1e 0x160018125005e 0x1b423884250079))) (q (q (w 0x1842b985b10162 0x12c2003c1d102f2 0x49402684b500ae 0x158c001811f017a) (w 0x140e8802b000e 0x163c04e875d0096 0xbc01d80010ce2 0x3a002c003023e)) (q (w 0x14c0e8802b005a 0x12c1b083db0962 0x163c04e81170eba 0xbc01d80010ce2) (w 0x1e0018125023e 0x20540438811009d 0x4400f825105f2 0x1b1414280b9077a))))))) (q (q (w 0x15a42bc87710b3a 0x20c03f80570df2 0x1a1429f863b07c2 0x12c02087170e5a) (w 0x4338858f0eba 0x1c0c092802f0076 0x260018007000a 0x240e8814f0055)) (q (w 0x12c0178007000a 0xc2c7809d0eba 0x19e401d80010ce2 0xe402185fb00aa) (w 0xf300aa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h84 h86 h90 h95 h96 h115 h120 h125
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u119 := (R u127 (R u120 (R u115 Z2837 115) 120) 127)
  have good : Claims4 f s2095307 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u96 Z1529 96),(R (R Z2512 u51 51) u57 57),Z3924⟩,⟨(R u1 Z424 1),Z1854,(R Z3017 u90 90),Z4008⟩,⟨Z747,(R Z2089 u57 57),Z3328,Z4116⟩,⟨(R u18 Z1094 18),(R Z2326 u125 125),Z3739,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z100 1),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u115 Z2645 115) u119 119),Z3943⟩,⟨Z525,(R u34 Z1906 34),Z3093,Z4039⟩,⟨Z786,Z2174,Z3463,(R Z4138 u57 57)⟩,⟨Z1236,Z2355,Z3813,Z1236⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),Z3963⟩,⟨Z590,Z1982,Z3198,Z4058⟩,⟨(R u18 (R u1 Z833 1) 18),Z2221,Z3578,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1389 u95 95),(R u63 Z2392 63),Z3875,(R Z1389 u95 95)⟩⟩,⟨⟨Z330,Z1790,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z3983⟩,⟨Z647,Z2029,(R u63 Z3243 63),(R Z4098 u57 57)⟩,⟨(R u115 Z962 115),Z2276,Z3661,(R u115 Z962 115)⟩,⟨Z1447,(R u127 Z2428 127),Z3905,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1551 u86 86) u90 90),(R u34 (R u18 Z2551 18) 34),Z3929⟩,⟨(R u65 Z447 65),Z1868,(R u127 Z3045 127),Z4016⟩,⟨Z751,(R u34 Z2119 34),Z3339,Z4122⟩,⟨Z1154,Z2331,Z3759,Z1154⟩⟩,⟨⟨(R u65 Z128 65),(R u34 (R u1 Z1663 1) 34),(R u120 (R u115 Z2678 115) 120),Z3948⟩,⟨Z541,Z1929,Z3111,Z4043⟩,⟨Z795,Z2184,Z3488,Z4144⟩,⟨Z1274,Z2361,Z3847,Z1274⟩⟩,⟨⟨Z262,(R u98 Z1740 98),(R Z2776 u56 56),Z3968⟩,⟨Z620,Z1995,(R (R Z3225 u125 125) u128 128),Z4079⟩,⟨(R u82 (R u65 Z859 65) 82),Z2229,Z3595,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1394,(R u63 Z2399 63),Z3883,Z1394⟩⟩,⟨⟨Z342,(R u34 Z1802 34),(R Z2959 u125 125),Z3992⟩,⟨Z657,(R u120 Z2043 120),(R u127 Z3258 127),Z4102⟩,⟨Z1025,Z2295,Z3686,Z1025⟩,⟨Z1471,Z2456,Z3909,Z1471⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z1571 63),(R u98 (R u82 Z2577 82) 98),Z3933⟩,⟨Z471,Z1886,(R u127 (R u115 Z3055 115) 127),Z4025⟩,⟨(R Z774 u95 95),(R u34 Z2137 34),Z3437,Z4126⟩,⟨(R (R Z1179 u95 95) u119 119),Z2338,Z3763,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z158,(R u98 (R u65 Z1689 65) 98),Z2721,Z3952⟩,⟨Z548,(R u98 Z1942 98),(R Z3122 u128 128),Z4049⟩,⟨(R u96 Z813 96),Z2193,Z3538,Z4152⟩,⟨(R u18 Z1297 18),Z2375,Z3858,(R u18 Z1297 18)⟩⟩,⟨⟨Z307,Z1751,(R u120 Z2793 120),Z3972⟩,⟨Z627,(R Z2010 u119 119),(R u63 Z3233 63),Z4083⟩,⟨(R u18 Z885 18),Z2250,Z3620,(R u18 Z885 18)⟩,⟨Z1404,(R u127 Z2414 127),Z3895,Z1404⟩⟩,⟨⟨Z346,(R u34 Z1815 34),Z2965,Z3996⟩,⟨Z663,(R u120 Z2054 120),(R u63 Z3270 63),Z4106⟩,⟨Z1043,Z2302,Z3708,Z1043⟩,⟨(R (R Z1495 u95 95) u125 125),Z2462,Z3916,(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u96 Z1643 96),(R u115 Z2630 115),Z3939⟩,⟨Z518,Z1900,(R u127 (R u115 Z3062 115) 127),(R Z4031 u57 57)⟩,⟨Z778,(R u98 Z2154 98),Z3452,Z4132⟩,⟨(R u96 Z1216 96),Z2343,Z3794,(R u96 Z1216 96)⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1724 34),Z2745,(R Z3958 u57 57)⟩,⟨Z562,Z1965,(R u63 Z3138 63),Z4054⟩,⟨(R u96 Z820 96),Z2207,Z3560,(R Z4165 u57 57)⟩,⟨Z1341,Z2382,Z3866,Z1341⟩⟩,⟨⟨Z314,Z1777,(R u63 Z2826 63),Z3979⟩,⟨Z633,Z2016,(R u63 Z3238 63),Z4088⟩,⟨Z922,Z2261,Z3637,Z922⟩,⟨(R u96 Z1427 96),(R u127 Z2422 127),Z3900,(R u96 Z1427 96)⟩⟩,⟨⟨(R u1 Z411 1),(R u98 Z1836 98),Z2992,Z4000⟩,⟨Z693,Z2065,Z3321,Z4112⟩,⟨(R Z1070 u86 86),Z2309,Z3722,(R Z1070 u86 86)⟩,⟨Z1500,(R Z2482 u128 128),Z3920,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u96 Z1530 96),(R u115 Z2525 115),Z3926⟩,⟨(R u65 Z441 65),Z1855,(R u63 Z3024 63),(R Z4012 u57 57)⟩,⟨Z748,Z2102,Z3333,Z4117⟩,⟨Z1129,(R Z2327 u125 125),Z3745,Z1129⟩⟩,⟨⟨(R u1 Z101 1),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u115 Z2646 115) u119 119),Z3944⟩,⟨Z529,(R u34 Z1911 34),Z3094,Z4040⟩,⟨Z788,Z2178,Z3464,Z4139⟩,⟨Z1247,Z2356,Z3816,Z1247⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1736 98),Z2753,Z3964⟩,⟨Z614,Z1983,Z3200,Z4060⟩,⟨(R u18 (R u1 Z836 1) 18),Z2223,Z3579,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1390 u95 95),(R u63 Z2394 63),Z3880,(R Z1390 u95 95)⟩⟩,⟨⟨Z334,(R u115 Z1791 115),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z3984⟩,⟨Z652,(R Z2037 u56 56),(R u63 Z3245 63),Z4099⟩,⟨(R Z964 u84 84),Z2282,Z3675,(R Z964 u84 84)⟩,⟨Z1466,Z2430,Z3906,Z1466⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z1566 63),(R u34 (R u18 Z2557 18) 34),Z3930⟩,⟨(R u65 Z449 65),Z1875,(R u127 (R u115 Z3049 115) 127),Z4017⟩,⟨Z754,(R u34 Z2122 34),Z3341,Z4123⟩,⟨Z1155,Z2332,Z3760,Z1155⟩⟩,⟨⟨(R u65 Z129 65),(R u34 (R u1 Z1666 1) 34),(R u120 (R u115 Z2679 115) 120),Z3949⟩,⟨Z543,(R u98 Z1932 98),(R Z3118 u128 128),Z4045⟩,⟨(R u96 Z806 96),Z2186,Z3491,(R Z4148 u57 57)⟩,⟨Z1280,Z2363,Z3848,Z1280⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u98 Z1742 98),(R Z2779 u56 56),Z3969⟩,⟨Z621,(R Z2005 u119 119),(R (R Z3226 u125 125) u128 128),Z4080⟩,⟨(R u82 (R u65 Z862 65) 82),Z2230,Z3596,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1398,(R u63 Z2401 63),Z3884,Z1398⟩⟩,⟨⟨Z343,(R u34 Z1803 34),(R Z2960 u125 125),Z3993⟩,⟨Z658,(R u120 Z2045 120),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z4103⟩,⟨Z1037,Z2297,Z3691,Z1037⟩,⟨Z1478,Z2458,Z3911,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z1572 63),(R u98 (R u82 Z2583 82) 98),Z3935⟩,⟨Z472,Z1892,(R u127 Z3056 127),Z4026⟩,⟨(R Z775 u95 95),Z2140,Z3439,Z4128⟩,⟨(R (R Z1180 u95 95) u119 119),Z2339,Z3764,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z159,(R u98 (R u65 Z1692 65) 98),Z2724,Z3953⟩,⟨Z551,(R u98 Z1943 98),(R u63 Z3126 63),Z4051⟩,⟨(R u96 Z815 96),Z2195,Z3540,(R Z4159 u57 57)⟩,⟨(R u18 Z1299 18),Z2377,Z3860,(R u18 Z1299 18)⟩⟩,⟨⟨Z308,Z1764,(R Z2804 u86 86),Z3974⟩,⟨Z628,Z2011,(R u63 Z3234 63),Z4084⟩,⟨(R u18 (R Z900 u2 2) 18),Z2254,Z3632,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1410,(R u127 Z2416 127),Z3896,Z1410⟩⟩,⟨⟨Z366,(R u98 Z1826 98),Z2977,Z3997⟩,⟨Z664,(R u120 Z2057 120),Z3317,Z4107⟩,⟨Z1063,Z2303,Z3716,Z1063⟩,⟨(R (R Z1496 u95 95) u125 125),Z2465,Z3917,(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u96 Z1644 96),(R u115 Z2640 115),Z3940⟩,⟨Z519,Z1901,(R u127 Z3063 127),Z4034⟩,⟨Z781,(R u98 Z2160 98),Z3458,Z4133⟩,⟨(R u120 (R u96 Z1217 96) 120),Z2344,Z3801,(R u120 (R u96 Z1217 96) 120)⟩⟩,⟨⟨(R u65 Z232 65),(R u34 (R Z1729 u2 2) 34),(R (R Z2747 u119 119) u125 125),Z3959⟩,⟨Z565,Z1968,(R u63 Z3139 63),Z4055⟩,⟨(R u96 Z822 96),Z2216,Z3561,(R Z4166 u57 57)⟩,⟨Z1364,(R u63 Z2385 63),Z3868,Z1364⟩⟩,⟨⟨Z317,(R u115 Z1778 115),(R u120 Z2898 120),Z3980⟩,⟨Z634,Z2018,(R u63 Z3239 63),Z4090⟩,⟨Z934,Z2265,Z3639,Z934⟩,⟨Z1430,(R u127 Z2424 127),Z3901,Z1430⟩⟩,⟨⟨(R u1 Z414 1),(R u98 Z1837 98),Z2994,Z4002⟩,⟨Z697,Z2068,Z3323,Z4113⟩,⟨(R Z1072 u86 86),Z2317,Z3724,(R Z1072 u86 86)⟩,⟨Z1510,(R Z2484 u128 128),Z3921,Z1510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1536,Z2539,Z3927⟩,⟨(R u65 Z443 65),Z1866,(R u63 Z3025 63),Z4013⟩,⟨Z749,Z2112,Z3335,Z4119⟩,⟨Z1151,(R Z2328 u125 125),Z3756,Z1151⟩⟩,⟨⟨(R u65 Z125 65),(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2647,Z3945⟩,⟨Z530,(R u34 Z1916 34),Z3096,Z4041⟩,⟨Z790,Z2179,Z3465,Z4140⟩,⟨(R Z1260 u57 57),Z2357,Z3823,(R Z1260 u57 57)⟩⟩,⟨⟨Z249,(R u98 Z1737 98),Z2761,Z3965⟩,⟨Z618,Z1984,Z3201,Z4063⟩,⟨(R u18 (R u1 Z838 1) 18),Z2224,Z3591,(R u18 (R u1 Z838 1) 18)⟩,⟨(R Z1392 u95 95),(R u63 Z2396 63),Z3881,(R Z1392 u95 95)⟩⟩,⟨⟨Z335,Z1794,Z2946,Z3985⟩,⟨Z654,Z2041,(R u63 Z3246 63),Z4100⟩,⟨(R u18 Z985 18),Z2283,Z3680,(R u18 Z985 18)⟩,⟨Z1469,Z2435,Z3907,Z1469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z1568 63),(R u34 (R u18 Z2560 18) 34),Z3931⟩,⟨(R u65 Z452 65),Z1880,(R u127 Z3050 127),Z4018⟩,⟨(R Z771 u95 95),(R u34 Z2131 34),Z3366,Z4124⟩,⟨Z1158,Z2333,Z3761,Z1158⟩⟩,⟨⟨(R u65 Z130 65),(R u34 (R u1 Z1668 1) 34),Z2700,Z3950⟩,⟨Z544,(R u98 Z1936 98),(R Z3119 u128 128),(R Z4047 u57 57)⟩,⟨(R u96 Z809 96),Z2190,Z3496,Z4149⟩,⟨(R Z1282 u90 90),Z2365,Z3849,(R Z1282 u90 90)⟩⟩,⟨⟨Z300,(R u98 (R Z1745 u66 66) 98),(R u120 Z2781 120),Z3970⟩,⟨Z622,(R Z2008 u119 119),(R (R Z3227 u125 125) u128 128),Z4081⟩,⟨(R u82 (R u65 Z864 65) 82),Z2233,Z3610,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1402,(R u63 Z2402 63),Z3885,Z1402⟩⟩,⟨⟨Z344,(R u34 Z1810 34),(R Z2961 u125 125),Z3994⟩,⟨Z659,(R u120 Z2047 120),(R u63 Z3265 63),Z4104⟩,⟨Z1038,Z2299,Z3697,Z1038⟩,⟨Z1479,Z2459,Z3913,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z1573 63),(R u98 (R u82 Z2586 82) 98),(R Z3937 u57 57)⟩,⟨Z512,Z1893,(R u127 Z3057 127),Z4027⟩,⟨(R Z776 u95 95),(R u98 Z2148 98),Z3445,(R Z4130 u57 57)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2341,Z3765,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 (R u65 Z1694 65) 98),Z2726,Z3954⟩,⟨Z556,Z1958,(R u63 Z3127 63),Z4052⟩,⟨(R u96 Z817 96),Z2196,Z3542,Z4160⟩,⟨(R u18 Z1303 18),Z2380,Z3861,(R u18 Z1303 18)⟩⟩,⟨⟨Z309,(R Z1769 u51 51),(R u63 Z2820 63),Z3976⟩,⟨Z630,Z2013,(R u63 Z3236 63),Z4085⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90),Z2255,Z3633,(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u90 90)⟩,⟨Z1414,(R u127 Z2418 127),Z3897,Z1414⟩⟩,⟨⟨Z403,(R u98 Z1827 98),(R Z2989 u57 57),Z3998⟩,⟨Z666,Z2059,Z3318,Z4109⟩,⟨Z1064,Z2304,Z3718,Z1064⟩,⟨(R (R Z1497 u95 95) u125 125),Z2472,Z3918,(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u96 Z1646 96),(R (R u115 Z2641 115) u119 119),Z3941⟩,⟨Z522,Z1903,Z3071,Z4036⟩,⟨Z782,Z2170,Z3460,Z4134⟩,⟨(R u120 (R u96 Z1228 96) 120),Z2345,Z3803,(R u120 (R u96 Z1228 96) 120)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1730 98),(R (R Z2748 u119 119) u125 125),Z3960⟩,⟨Z587,Z1977,(R u63 Z3140 63),Z4056⟩,⟨(R u96 Z823 96),Z2217,Z3572,Z4167⟩,⟨Z1366,(R u63 Z2388 63),Z3873,Z1366⟩⟩,⟨⟨Z318,(R u115 Z1780 115),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3981⟩,⟨Z639,Z2020,(R u63 Z3240 63),Z4093⟩,⟨(R Z940 u51 51),Z2269,Z3641,(R Z940 u51 51)⟩,⟨(R u96 Z1439 96),(R u127 Z2425 127),Z3902,(R u96 Z1439 96)⟩⟩,⟨⟨(R u1 Z415 1),(R u98 Z1839 98),Z2997,Z4004⟩,⟨Z724,Z2077,Z3325,Z4114⟩,⟨(R Z1074 u86 86),(R Z2323 u125 125),Z3733,(R Z1074 u86 86)⟩,⟨Z1519,(R Z2485 u128 128),Z3922,Z1519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1542 96),Z2541,Z3928⟩,⟨(R u65 Z446 65),Z1867,(R u63 Z3037 63),Z4014⟩,⟨Z750,Z2117,Z3337,(R Z4121 u57 57)⟩,⟨Z1153,Z2329,Z3758,Z1153⟩⟩,⟨⟨(R u65 Z126 65),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z2670 u51 51) u56 56),Z3947⟩,⟨Z531,(R u34 Z1917 34),Z3107,Z4042⟩,⟨Z792,Z2180,Z3467,Z4143⟩,⟨Z1273,Z2358,Z3830,Z1273⟩⟩,⟨⟨Z261,(R u98 Z1739 98),Z2773,Z3967⟩,⟨Z619,Z1993,(R (R Z3224 u125 125) u128 128),Z4064⟩,⟨(R u18 (R u1 Z840 1) 18),Z2228,Z3594,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1393 u95 95),(R u63 Z2398 63),Z3882,(R Z1393 u95 95)⟩⟩,⟨⟨Z340,(R u34 Z1800 34),Z2948,Z3986⟩,⟨Z656,Z2042,(R u63 Z3247 63),Z4101⟩,⟨Z1023,Z2286,Z3684,Z1023⟩,⟨Z1470,Z2448,Z3908,Z1470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z1569 63),(R u34 (R u18 Z2561 18) 34),Z3932⟩,⟨Z460,Z1881,(R u127 Z3051 127),Z4020⟩,⟨(R Z773 u95 95),(R u34 Z2135 34),Z3434,Z4125⟩,⟨(R (R Z1177 u95 95) u119 119),Z2336,Z3762,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z146,(R u34 (R u1 Z1669 1) 34),Z2703,Z3951⟩,⟨Z546,(R u98 Z1937 98),(R Z3120 u128 128),Z4048⟩,⟨(R u96 Z811 96),Z2191,Z3505,Z4150⟩,⟨(R Z1285 u90 90),Z2374,Z3854,(R Z1285 u90 90)⟩⟩,⟨⟨Z305,Z1746,(R u120 Z2782 120),Z3971⟩,⟨Z625,(R Z2009 u119 119),(R u63 Z3232 63),Z4082⟩,⟨(R u82 (R u65 Z866 65) 82),Z2242,Z3613,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1403,(R u127 Z2411 127),Z3886,Z1403⟩⟩,⟨⟨Z345,(R u34 Z1812 34),(R Z2964 u125 125),Z3995⟩,⟨Z660,(R u120 Z2051 120),(R u63 Z3267 63),Z4105⟩,⟨Z1039,Z2300,Z3706,Z1039⟩,⟨Z1481,Z2460,(R Z3915 u57 57),Z1481⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1574 u32 32),(R u98 (R u82 Z2587 82) 98),Z3938⟩,⟨Z513,Z1894,(R u127 (R u115 Z3061 115) 127),Z4029⟩,⟨Z777,(R u98 Z2151 98),Z3449,Z4131⟩,⟨Z1182,Z2342,Z3773,Z1182⟩⟩,⟨⟨Z218,(R u98 (R u65 Z1695 65) 98),Z2736,Z3956⟩,⟨Z560,Z1964,(R u63 Z3128 63),Z4053⟩,⟨(R u96 Z819 96),Z2198,Z3543,Z4161⟩,⟨(R u18 Z1306 18),Z2381,Z3864,(R u18 Z1306 18)⟩⟩,⟨⟨Z310,(R Z1770 u51 51),(R u63 Z2821 63),(R Z3978 u57 57)⟩,⟨Z632,Z2015,(R u63 Z3237 63),Z4086⟩,⟨Z917,Z2259,Z3635,Z917⟩,⟨(R u96 Z1426 96),(R u127 Z2420 127),Z3899,(R u96 Z1426 96)⟩⟩,⟨⟨Z406,(R u98 Z1828 98),(R Z2990 u57 57),Z3999⟩,⟨Z678,Z2064,Z3319,(R Z4111 u57 57)⟩,⟨Z1069,Z2307,Z3719,Z1069⟩,⟨(R (R Z1499 u95 95) u125 125),Z2474,Z3919,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1649 96),(R (R u115 Z2642 115) u119 119),Z3942⟩,⟨Z524,Z1905,Z3092,Z4038⟩,⟨Z784,Z2173,Z3462,Z4136⟩,⟨Z1235,Z2350,Z3806,Z1235⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1732 98),(R (R Z2750 u119 119) u125 125),Z3962⟩,⟨Z588,Z1979,Z3177,Z4057⟩,⟨Z825,Z2218,Z3575,Z825⟩,⟨Z1367,(R u63 Z2390 63),Z3874,Z1367⟩⟩,⟨⟨Z320,(R u115 Z1789 115),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3982⟩,⟨Z643,Z2026,(R u63 Z3241 63),Z4094⟩,⟨(R u115 Z961 115),Z2271,Z3644,(R u115 Z961 115)⟩,⟨(R (R Z1444 u84 84) u90 90),(R u127 Z2427 127),Z3904,(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨(R u1 Z423 1),Z1852,(R Z3015 u90 90),Z4007⟩,⟨Z746,(R Z2088 u57 57),Z3327,Z4115⟩,⟨(R u18 Z1083 18),(R Z2325 u125 125),Z3735,(R u18 Z1083 18)⟩,⟨Z1520,(R Z2486 u128 128),Z3923,Z1520⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
