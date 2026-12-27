import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2075306 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131956831289446) (lf 90119) (lf 90119)) (lf 1482925) (lf 1504246261309063238) (lf 136905574121688)) (node (lf 25840603766799) (lf 96218677297294) (lf 5839052823) (lf 3522871)) (node (lf 47830836387863) (lf 12282290327) (lf 139103322218701) (lf 3416479)) (node (lf 103914386186381) (lf 9298010295745849426076) (lf 139104396091565) (lf 102266795671606))) (node (node (lf 10134610055) (lf 1035923583082487942) (lf 132505178595533) (lf 3162371)) (node (lf 7600842271574581174410) (lf 132503030849705) (lf 66526426882073) (lf 3260741)) (node (lf 7896026205551489900678) (lf 16711688361) (lf 1761487) (lf 131951059927056)) (node (lf 1288047087694594070) (lf 1745101) (lf 132506990543024) (lf 123157785346106))) (node (node (lf 900812294115631238) (lf 1342104577746755594) (lf 63228026216531) (lf 3244301)) (node (lf 7674638247921714299016) (lf 11289920813158069854226) (lf 136903762026649) (lf 3277145)) (node (lf 7969714099905612644488) (lf 103366643826858) (lf 1982691) (lf 136349643374616)) (node (lf 35736342749201) (lf 14564270279) (lf 68727597867093) (lf 138551351017536))) (node (node (lf 11476885643) (lf 15906250925) (lf 14832804051) (lf 3490079)) (node (lf 12013756563) (lf 7852171285) (lf 1810525) (lf 3309933)) (node (lf 102814874558603) (lf 106115557187741) (lf 136905372803303) (lf 100066161770526)) (node (lf 88521223381137) (lf 6241755211) (lf 991335) (lf 136353804124246)))) (node (node (node (node (lf 1204363) (lf 1966192) (lf 1204363) (lf 1204363)) (lf 10847144912192706764806) (lf 936862535504150670) (lf 1711436585663037500)) (node (lf 43432789794827) (lf 35737416622097) (lf 14564384919) (lf 3522875)) (node (lf 47830836371463) (lf 12282405017) (lf 139103053652125) (lf 85771570872336)) (node (lf 121508719763613) (lf 175926223011872) (lf 131957301805228) (lf 119858981978166))) (node (node (lf 13355901063) (lf 7046766601) (lf 132505178579089) (lf 3260675)) (node (lf 82209907429036952849072140) (lf 106114751766673) (lf 53332287234073) (lf 3211591)) (node (lf 48929945346057) (lf 1116998272919437480) (lf 1843297) (lf 85772107743256)) (node (lf 10805829787) (lf 113812943986823) (lf 7852679251) (lf 133053390143546))) (node (node (lf 1006739467) (lf 102816082649227) (lf 133605361361107) (lf 3522833)) (node (lf 1543675923) (lf 102816485367955) (lf 136903761928345) (lf 3244381)) (node (lf 32437673631771) (lf 102816283967642) (lf 128108608643271) (lf 102265050841116)) (node (lf 53328528777241) (lf 15638077641) (lf 136905641320661) (lf 126457662455886))) (node (node (lf 9887797121271134789642) (lf 8707709976289488486540) (lf 16443449557) (lf 3309861)) (node (lf 1220629) (lf 16443154611) (lf 53332555816989) (lf 3482023)) (node (lf 120409073868939) (lf 103916399599773) (lf 136904835915945) (lf 117658348077086)) (node (lf 123705863938193) (lf 6241755149) (lf 942167) (lf 1785946)))) (node (node (node (node (lf 1543626759) (lf 133057014022256) (lf 1543626759) (lf 1543626759)) (lf 127005875314855) (lf 62128917192783) (lf 139104664527037)) (node (lf 43433863536647) (lf 62126769446957) (lf 972895731106496662) (lf 3440961)) (node (lf 118207768879239) (lf 16711688375) (lf 9298167940976811278492) (lf 102264245534736)) (node (lf 8117288054694580748428) (lf 106115557105825) (lf 1657386792527921200) (lf 131953610063926))) (node (node (lf 13745036271623) (lf 1450153) (lf 132506252353681) (lf 3350935)) (node (lf 114908697059469) (lf 132503030800529) (lf 119311441764505) (lf 3490127)) (node (lf 10268893333) (lf 33539064422427) (lf 1585320401054597152) (lf 105563317338136)) (node (lf 1318945) (lf 1035945575865450695) (lf 134706483716275) (lf 117660629778496))) (node (node (lf 5033385995) (lf 1417261) (lf 5973385299) (lf 3244315)) (node (lf 3422773267) (lf 133603213631667) (lf 1558296054712647706) (lf 3440993)) (node (lf 32437673615379) (lf 68723839311931) (lf 127558852821158) (lf 119857237147676)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 139104933028053) (lf 136353267253326))) (node (node (lf 95118293082253) (lf 1360113478899417102) (lf 16443416725) (lf 3359023)) (node (lf 99516339658901) (lf 16443220149) (lf 68725987057693) (lf 3342709)) (node (lf 8043618172539877081226) (lf 139101174472885) (lf 1117024664621465768) (lf 1294366)) (node (lf 8264866511433774596240) (lf 15906513101) (lf 712759) (lf 138553095848026)))) (node (node (node (node (lf 9597689991) (lf 138554706460786) (lf 9597689991) (lf 9597689991)) (lf 127005338427527) (lf 53331750395921) (lf 139104597409980)) (node (lf 113809185431687) (lf 97318524526737) (lf 53332287348809) (lf 3547567)) (node (lf 118209782145159) (lf 12953493657) (lf 1843359) (lf 119856431841296)) (node (lf 8117414157133615890572) (lf 696397) (lf 132507057660081) (lf 105565599039546))) (node (node (lf 110510650499207) (lf 15637749897) (lf 8855446076609906966672) (lf 3547567)) (node (lf 114909770817673) (lf 8855234388183685070992) (lf 119311441666201) (lf 3277139)) (node (lf 10268876937) (lf 1414162721943142426) (lf 15101272273) (lf 123155503644696)) (node (lf 53328528793629) (lf 7047028807) (lf 134156727894194) (lf 1572928))) (node (node (lf 11476770955) (lf 11611234445) (lf 7852466261) (lf 3359007)) (node (lf 14161191059) (lf 1089971177462849682) (lf 14832853147) (lf 3539297)) (node (lf 50031738740763) (lf 68723839311917) (lf 1908841) (lf 131951865233436)) (node (lf 106113677910173) (lf 119860593524939) (lf 1117027414004367540) (lf 126458199326806))) (node (node (lf 918828892453707914) (lf 96218744414351) (lf 5973401671) (lf 3309875)) (node (lf 1237015) (lf 3691307031) (lf 139103053766861) (lf 3187075)) (node (lf 85837127663781805736280076) (lf 139100905971869) (lf 1941613) (lf 100067235512366)) (node (lf 368681) (lf 15906480269) (lf 136905641238745) (lf 133055940280416))))) (node (node (node (node (node (lf 141838208024582) (lf 133056342933606) (lf 141838208024582) (lf 141838208024582)) (lf 12081004712) (lf 1504246261309063182) (lf 2072701)) (node (lf 43432789811215) (lf 1450033) (lf 14564384979) (lf 3359035)) (node (lf 30238650327059) (lf 100617327796375) (lf 123709890863261) (lf 3539325)) (node (lf 121508719730843) (lf 9298023808193998979228) (lf 132507057627309) (lf 105565330604086))) (node (node (lf 11208351879) (lf 1035927981128999046) (lf 132505178595529) (lf 3187075)) (node (lf 7600842271574581174406) (lf 106114751783057) (lf 66526963769429) (lf 3293509)) (node (lf 7896026205551422750854) (lf 16711688345) (lf 1761439) (lf 133050571571216)) (node (lf 1288047087694594062) (lf 14228750536) (lf 132506722107568) (lf 126456320278586))) (node (node (lf 900812294652502150) (lf 102816082665643) (lf 63228026183699) (lf 3326221)) (node (lf 7674638256168252850316) (lf 11289920815357093109778) (lf 136904298930377) (lf 3359067)) (node (lf 1269787) (lf 103366643826842) (lf 1892455) (lf 138548666662936)) (node (lf 53328528793617) (lf 15638012103) (lf 68727597867061) (lf 117661569302606))) (node (node (lf 13624369291) (lf 12684992653) (lf 16443416787) (lf 3522847)) (node (lf 14161240211) (lf 1482931) (lf 53332555817045) (lf 3285391)) (node (lf 120409073885339) (lf 139101174472891) (lf 132506789404873) (lf 102265185058846)) (node (lf 106113677893785) (lf 7315529805) (lf 991319) (lf 138552827412566)))) (node (node (node (node (lf 9799024774) (lf 1982578) (lf 9799024774) (lf 9799024774)) (lf 100617059377319) (lf 1712209) (lf 1711436585662906428)) (node (lf 43433863536651) (lf 62126769446959) (lf 14430134471) (lf 3350935)) (node (lf 47832447049751) (lf 16711606453) (lf 9298167940976811344076) (lf 86871082516496)) (node (lf 121508719730837) (lf 1441187618913386528) (lf 138554371571884) (lf 123157516910646))) (node (node (lf 13356032135) (lf 11879653543) (lf 132506252353737) (lf 3285391)) (node (lf 82209907429036952849072136) (lf 132504104607917) (lf 66526963769369) (lf 3342663)) (node (lf 10330573015638421454868) (lf 1116992775226982552) (lf 1585320401323098192) (lf 86871619387416)) (node (lf 10805829783) (lf 127008023060679) (lf 64329148424243) (lf 136351925076026))) (node (node (lf 2885787659) (lf 102266259734699) (lf 133605092909203) (lf 3178773)) (node (lf 1812111379) (lf 133603213615283) (lf 9150593986187708924056) (lf 3318163)) (node (lf 50029859676187) (lf 1548349) (lf 128108608643239) (lf 105563585773596)) (node (lf 53328528777233) (lf 14027399305) (lf 136905641320629) (lf 1687630))) (node (node (lf 86321394720907) (lf 1433647) (lf 14564368533) (lf 3326245)) (node (lf 29139004497941) (lf 1548469) (lf 68725718605853) (lf 3506545)) (node (lf 8043492070650799079562) (lf 139100906021037) (lf 136905372803273) (lf 119857371365406)) (node (lf 123708011454621) (lf 7315496973) (lf 942135) (lf 131956025983066)))) (node (node (node (node (lf 2617434119) (lf 136355548954736) (lf 2617434119) (lf 2617434119)) (lf 127004935774343) (lf 53331750412305) (lf 139104664395965)) (node (lf 43433863667727) (lf 62126769446953) (lf 1777753) (lf 3473729)) (node (lf 118209782161559) (lf 12282306713) (lf 1843419) (lf 105562780467216)) (node (lf 8117414157133615939732) (lf 12953460897) (lf 1657386792527724592) (lf 133053121708086))) (node (node (lf 40133852274697) (lf 15637815465) (lf 8855446076609906966728) (lf 3449251)) (node (lf 114909770817679) (lf 132504104607889) (lf 123709622509769) (lf 3539279)) (node (lf 10805780631) (lf 1414163272303001642) (lf 15101305049) (lf 113259898847256)) (node (lf 18144022470681) (lf 1035941177416278150) (lf 134706483585203) (lf 119859653066816))) (node (node (lf 5033517067) (lf 7315234829) (lf 7852433491) (lf 3391773)) (node (lf 5570453523) (lf 133602945163411) (lf 1558296054712582170) (lf 3473761)) (node (lf 50029859659795) (lf 68723570860061) (lf 1044962122311188646) (lf 123155772080156)) (node (lf 53330676293657) (lf 1663051) (lf 139104933028021) (lf 138552290541646))) (node (node (lf 112710479126669) (lf 1360113478899384334) (lf 9003002018649834406036) (lf 3457327)) (node (lf 117108525703317) (lf 16443154581) (lf 105181121517887267174711324) (lf 3252619)) (node (lf 1286173) (lf 106115557073053) (lf 1080992019110232232) (lf 131951999451166)) (node (lf 8265006124671624773784) (lf 14027432077) (lf 2039929) (lf 126458870415456)))) (node (node (node (node (lf 10134560903) (lf 138555109113976) (lf 10134560903) (lf 10134560903)) (lf 127005875298439) (lf 62128917192777) (lf 139104597278908)) (node (lf 96217938927759) (lf 132503030849709) (lf 66526963769431) (lf 3178821)) (node (lf 6715326495144419672198) (lf 16711688373) (lf 1794263) (lf 123154966773776)) (node (lf 1302559) (lf 178126521466952) (lf 132506789224625) (lf 113262180548666))) (node (node (lf 110511187370119) (lf 1400875) (lf 8855446076609906933904) (lf 3383707)) (node (lf 114910844690577) (lf 8855301943827363070096) (lf 136903762043033) (lf 3342675)) (node (lf 14563877013) (lf 103916399648939) (lf 15101206689) (lf 126454038577176)) (node (lf 18144022437905) (lf 5973352521) (lf 134156727763122) (lf 131954281152576))) (node (node (lf 10403045515) (lf 15906218155) (lf 5973385237) (lf 3408159)) (node (lf 10403111059) (lf 1089973376486105234) (lf 121510733439131) (lf 3211625)) (node (lf 85232590957988797898440714) (lf 68723839311901) (lf 66528037642343) (lf 133051376877596)) (node (lf 88521357598865) (lf 119860459298954) (lf 1135041812513849524) (lf 1753174))) (node (node (lf 918828892453732493) (lf 96768768688294) (lf 5973401623) (lf 3326259)) (node (lf 17044108140563) (lf 1396146124410372118) (lf 139103053766813) (lf 3219847)) (node (lf 103914654638235) (lf 139100905906333) (lf 1639371844329504812) (lf 105564793733166)) (node (lf 160532187676712) (lf 8707854109071898132620) (lf 16712114409) (lf 136354475212896))))) (node (node (node (node (node (lf 1138823) (lf 136354877866086) (lf 1138823) (lf 1138823)) (lf 1368103) (lf 1504246261309030414) (lf 68726792364093)) (node (lf 43433863553039) (lf 35737416622125) (lf 119311441748119) (lf 3391803)) (node (lf 47830836371475) (lf 100617260679318) (lf 139103322218653) (lf 3383707)) (node (lf 103914654638229) (lf 1581121) (lf 139104127393965) (lf 113261912113206))) (node (node (lf 13355835527) (lf 1384489) (lf 132506252353741) (lf 3195139)) (node (lf 1187857) (lf 132504104607919) (lf 53332287332377) (lf 3342661)) (node (lf 1253401) (lf 16711491737) (lf 1695903) (lf 136349106503696)) (node (lf 1288047087694561294) (lf 1630279) (lf 1085497268139327664) (lf 1523770))) (node (node (lf 900812294652559497) (lf 96218878664843) (lf 12470512451469814947858) (lf 3457297)) (node (lf 7674638256168252850312) (lf 102816619602099) (lf 123709622395033) (lf 3391835)) (node (lf 17044376608787) (lf 103366643761306) (lf 7047274535) (lf 86871887822876)) (node (lf 53330676293663) (lf 13490512009) (lf 13724918087124272185396) (lf 119860592590926))) (node (node (lf 7453250302387237781643) (lf 15906349229) (lf 14295916693) (lf 3178789)) (node (lf 14161436819) (lf 12685058227) (lf 53332555817037) (lf 3375473)) (node (lf 102815008776339) (lf 103916399665309) (lf 132506789404841) (lf 105563719991326)) (node (lf 123705863938201) (lf 5436448781) (lf 991287) (lf 123159932829786)))) (node (node (node (node (lf 1105927) (lf 2031736) (lf 1105927) (lf 1105927)) (lf 127005338443943) (lf 53331750412365) (lf 1711436585126035516)) (node (lf 25840603750407) (lf 62125695688721) (lf 14430134423) (lf 3375425)) (node (lf 118207768879251) (lf 12953510057) (lf 8265136760400524181660) (lf 95667175669776)) (node (lf 121508719730829) (lf 175926222913568) (lf 1974385) (lf 126456051843126))) (node (node (lf 7305658333200028598407) (lf 1384615) (lf 123709085524113) (lf 3293443)) (node (lf 88520417992845) (lf 132503030833297) (lf 103972048106303450790821912) (lf 3359055)) (node (lf 10330573015638421454856) (lf 1116998272785121432) (lf 1585320401323098144) (lf 100065759117336)) (node (lf 10805829775) (lf 127007486173319) (lf 7718199347) (lf 138550948364346))) (node (node (lf 5033287691) (lf 95669055742090) (lf 981902380739747986) (lf 3424537)) (node (lf 1812127763) (lf 133602810945683) (lf 1794139) (lf 3375457)) (node (lf 50029725442067) (lf 35738222026805) (lf 127008828350631) (lf 113260167282716)) (node (lf 53330676293661) (lf 15638143177) (lf 139104664576213) (lf 131955220676686))) (node (node (lf 95117487743115) (lf 26941189349391) (lf 16443482325) (lf 3211559)) (node (lf 10182981059645284720658) (lf 1482901) (lf 68725987057749) (lf 3539313)) (node (lf 8043618172539944263826) (lf 139100906021021) (lf 136905372803241) (lf 123155906297886)) (node (lf 106113677861009) (lf 15906480331) (lf 843863) (lf 133055537627226)))) (node (node (node (node (lf 4764917767) (lf 138554572243056) (lf 4764917767) (lf 4764917767)) (lf 100617059360903) (lf 62127843434513) (lf 139104127525053)) (node (lf 96216999387275) (lf 62126769446929) (lf 53332287348821) (lf 3506497)) (node (lf 118209782145171) (lf 16711606441) (lf 1843415) (lf 113259361976336)) (node (lf 8117414157133615939724) (lf 106115489988768) (lf 1657386792259289136) (lf 136351656640566))) (node (node (lf 9740205152083657170950) (lf 1384585) (lf 8265082710607389065360) (lf 3482023)) (node (lf 114908697043081) (lf 7084346957107568115856) (lf 136904298930391) (lf 3211601)) (node (lf 10268893321) (lf 1414163272303001626) (lf 15101305041) (lf 117657945423896)) (node (lf 18144022470673) (lf 1646665) (lf 133605898215603) (lf 123158187999296))) (node (node (lf 9597722763) (lf 11879686315) (lf 5704933397) (lf 3490077)) (node (lf 10403094675) (lf 133603213598867) (lf 1558295504352788506) (lf 3490145)) (node (lf 32437673615371) (lf 35738221977629) (lf 127558852591782) (lf 126454307012636)) (node (lf 53330676293649) (lf 50033081294923) (lf 139104664330421) (lf 119861129461846))) (node (node (lf 112711552966797) (lf 1360112928808026126) (lf 1761367) (lf 3506479)) (node (lf 954862087250813074) (lf 1499191) (lf 105181121531399715324264476) (lf 3424633)) (node (lf 85837127537679366701088780) (lf 139101174472877) (lf 1117020816129196200) (lf 136350046027806)) (node (lf 8265006124671624773776) (lf 15906611405) (lf 8121131097) (lf 1835104)))) (node (node (node (lf 11208302727) (lf 819750800968704134) (lf 62128917192721) (lf 139104060407996)) (node (lf 113811198697607) (lf 106114751783081) (lf 53332287348761) (lf 3195205)) (node (lf 7895918115861830975622) (lf 16711590041) (lf 1794255) (lf 126453501706256)) (node (lf 17044242358287) (lf 1679561) (lf 132506990739664) (lf 117660227125306))) (node (node (lf 110511187435657) (lf 32438747504683) (lf 1728595) (lf 3227913)) (node (lf 6493974569610265067656) (lf 1466419) (lf 136904298930389) (lf 3178841)) (node (lf 10805780617) (lf 103916399648923) (lf 1013430876934635680) (lf 1245208)) (node (lf 35736342749209) (lf 5973286921) (lf 133605831098546) (lf 133053792796736))) (node (node (lf 11476787339) (lf 12685025453) (lf 7852433429) (lf 3440927)) (node (lf 12013723795) (lf 7852171315) (lf 14698569883) (lf 3342697)) (node (lf 102815008792731) (lf 106115557187765) (lf 66528037642281) (lf 136349911810076)) (node (lf 106113677910169) (lf 119860593516682) (lf 1135043461982617780) (lf 131955757547606))) (node (node (lf 1171471) (lf 96768768688270) (lf 5839151175) (lf 3424567)) (node (lf 17044108140551) (lf 12282388647) (lf 139103322218709) (lf 3375485)) (node (lf 121506840682651) (lf 7084401006900703232156) (lf 1639378441399271468) (lf 1425454)) (node (lf 1417385) (lf 1695823) (lf 16712114393) (lf 138553498501216))))) (node (node (node (node (node (lf 1204359) (lf 138553901154406) (lf 1204359) (lf 1204359)) (lf 56628003266567) (lf 1504245711217672206) (lf 1711436585663037532)) (node (lf 25840603750411) (lf 35737416622121) (lf 14564384967) (lf 3506491)) (node (lf 30238650327047) (lf 12953510069) (lf 139103053717661) (lf 83572547584016)) (node (lf 103914654638221) (lf 175926223011888) (lf 138554573168812) (lf 117659958689846))) (node (node (lf 11208417415) (lf 2751782921) (lf 123709085556881) (lf 3227907)) (node (lf 82209907356971112272592904) (lf 132503030849681) (lf 66526963769417) (lf 3162439)) (node (lf 48929945346069) (lf 864791196094234776) (lf 1008926177661403294) (lf 138548129792016)) (node (lf 1288046537603203086) (lf 12027736550504451858438) (lf 1990771) (lf 131953878499386))) (node (node (lf 1138699) (lf 102815948431499) (lf 133605092925651) (lf 3490065)) (node (lf 7674638256168252833928) (lf 133602945179827) (lf 136904298930329) (lf 3539291)) (node (lf 17044376608779) (lf 846779546229620890) (lf 6912794663) (lf 100066027552796)) (node (lf 35736342732825) (lf 14564335817) (lf 139104933028083) (lf 123159127523406))) (node (node (lf 9887797121270329483274) (lf 15906218125) (lf 14832836821) (lf 3227941)) (node (lf 7748434236364146507923) (lf 12148170901) (lf 68725987057755) (lf 3457393)) (node (lf 120409073868947) (lf 139100906021045) (lf 136904835915977) (lf 113260301500446)) (node (lf 106113677893777) (lf 7315628109) (lf 942183) (lf 126458467762266)))) (node (node (node (node (lf 2617319431) (lf 2064508) (lf 2617319431) (lf 2617319431)) (lf 100616656707719) (lf 53331750412361) (lf 139104664527069)) (node (lf 43432789794823) (lf 35737416605713) (lf 14430036119) (lf 3408193)) (node (lf 100615582834823) (lf 12953510041) (lf 9298167940976811344028) (lf 100065222246416)) (node (lf 6936696433977169445004) (lf 12953559217) (lf 1657386792527921232) (lf 1490998))) (node (node (lf 1122313) (lf 15637749927) (lf 132505178546321) (lf 3326211)) (node (lf 97316511015053) (lf 132504104607913) (lf 136903762043093) (lf 3457359)) (node (lf 10330573015638421438472) (lf 1531963) (lf 1585320401323032608) (lf 102264782405656)) (node (lf 10671579287) (lf 127008023044231) (lf 134706483716307) (lf 113262583201856))) (node (node (lf 2885902347) (lf 102266125508746) (lf 1744981) (lf 3522841)) (node (lf 5570224147) (lf 102816619585683) (lf 51133398212635) (lf 3408225)) (node (lf 50031738724379) (lf 35738222026781) (lf 127558852821190) (lf 117658213859356)) (node (lf 35736342700049) (lf 15638012041) (lf 139104664576181) (lf 133054732320846))) (node (node (lf 95118293049483) (lf 26941189316623) (lf 14832803989) (lf 3162411)) (node (lf 86321931657363) (lf 2007221) (lf 68725987057741) (lf 3309941)) (node (lf 8043618172539944263818) (lf 106115557138589) (lf 136904835670185) (lf 126454441230366)) (node (lf 123705863905425) (lf 14832771277) (lf 843831) (lf 136354072559706)))) (node (node (node (node (lf 4765048839) (lf 136355683172466) (lf 4765048839) (lf 4765048839)) (lf 127005875364007) (lf 62128917192781) (lf 139104597410012)) (node (lf 96216999387271) (lf 106114751783085) (lf 48934106603545) (lf 3522881)) (node (lf 100615985488007) (lf 16711606425) (lf 1843407) (lf 117657408552976)) (node (lf 8117414155484147122316) (lf 630857) (lf 132507057856721) (lf 138550679928886))) (node (node (lf 84122371432583) (lf 1908905) (lf 8855378520966094717072) (lf 3514795)) (node (lf 114909770817677) (lf 8855301943827497320616) (lf 136903762043081) (lf 3162451)) (node (lf 10805780629) (lf 1414163272302936090) (lf 15101304993) (lf 119856968712216)) (node (lf 35736342749213) (lf 5973286983) (lf 134156727894226) (lf 126456722931776))) (node (node (lf 10403029131) (lf 12684992683) (lf 6241853525) (lf 3522845)) (node (lf 12013707411) (lf 837769598330101906) (lf 14832853203) (lf 3514795)) (node (lf 50029859659787) (lf 68723839311925) (lf 127008761233574) (lf 1277980)) (node (lf 88521357631641) (lf 50033081278475) (lf 1135043461982863540) (lf 123159664394326))) (node (node (lf 918828891648401546) (lf 97318524477583) (lf 5973401683) (lf 3522863)) (node (lf 954862087519248530) (lf 3691405335) (lf 139103053766869) (lf 3449251)) (node (lf 85837127663781805736280084) (lf 139101174472861) (lf 1117024664621220008) (lf 138549069316126)) (node (lf 8265006124671624741008) (lf 14832738445) (lf 1693419988130267224) (lf 131956428636256)))) (node (node (node (lf 13355786375) (lf 1035927981531660455) (lf 101553901283135817486237712) (lf 1139544861982818492)) (node (lf 7600770206283894702214) (lf 97318524493969) (lf 48934106505241) (lf 3227973)) (node (lf 7896026205551489900690) (lf 12953395353) (lf 1794207) (lf 1179664)) (node (lf 10551681742394114621454) (lf 1745097) (lf 132506990739632) (lf 119859250413626))) (node (node (lf 110512261243017) (lf 32438747488267) (lf 63228026200147) (lf 3178765)) (node (lf 7674566190327676371080) (lf 32439284441139) (lf 123709622493337) (lf 3211609)) (node (lf 14563942553) (lf 103916399583387) (lf 1884387) (lf 131951596797976)) (node (lf 53328528793625) (lf 14027399367) (lf 2007157) (lf 136352327729216))) (node (node (lf 13624270987) (lf 11879686285) (lf 14564368595) (lf 3473695)) (node (lf 14161207443) (lf 7852236853) (lf 990912328639266970) (lf 3244397)) (node (lf 102814874558611) (lf 106115557187757) (lf 13282196222757367775272) (lf 138548935098396)) (node (lf 106113677910161) (lf 5436448843) (lf 991347) (lf 133055269191766))) (node (node (lf 17043571204107) (lf 96768768655502) (lf 5839151127) (lf 3506487)) (node (lf 30238650343447) (lf 12282388631) (lf 123709890928797) (lf 3391869)) (node (lf 121506572230805) (lf 9298023808194401697964) (lf 139104396091597) (lf 131953073193006)) (node (lf 1482921) (lf 44535523139599) (lf 16712016089) (lf 1884262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dee14682950ef5 0x1dec386828b0e25 0x1dee1e383a28e1b 0x1a3440ec7050cb1) (w 0x1a32410c1a1103f 0x12ac39f48238e0a 0x1a5a412c8130fee 0x18dc34a46978c72)) (q (w 0xd0a413c661071a 0x1bdc37a48298286 0x20ae25c83a28deb 0x14c2416c7050ce1) (w 0x2074366482f838a 0x1a0a419c1a51063 0x8b418246838e0a 0x208e4118670906b))) (q (q (w 0x1b9241bc22f0aed 0xfec1d148398e0a 0x198e31c86629077 0x15f434f86f30dbd) (w 0x1b5c323457d8736 0x50c11d83448c8f 0x196433881a304e2 0xa2c1c6483d8c76)) (q (w 0x1fac2748758907f 0x19cc374865e9083 0xe241a787509087 0x10740e88530908b) (w 0x17842f187d8908f 0x20142f687e09093 0x5640d1484b9092 0x1e52427c1c5109b)))) (q (q (q (w 0x1e1a428c5e30be2 0x214e42887e10bca 0x21562f085e50f19 0x21543ca85ef1009) (w 0x7140e0871a90ab 0x2166346838c90af 0xe1a42dc2d50015 0xbbc2ee485d86a2)) (q (w 0x218642181a290bf 0xe240d1834b1051 0x18ec31a868d0cbe 0x692338c6710ce6) (w 0xb5a414c1bf01fe 0x96c30c486385c6 0x1a0c346486584ae 0xd441c4833310cf))) (q (q (w 0x85c2a84333838a 0x21ae2e385ba90d3 0xe2c436c81f0349 0x18ac350839a90df) (w 0x1f041b087ac8c57 0x21c618c82028d43 0x1a841bb836d0f31 0x21ce124800a8d43)) (q (w 0x21d637f87010d9d 0x80a31dc63b0df9 0x21e61b98877863e 0x1a5443dc6d70da9) (w 0x1aba43fc52f10fb 0x1b5c35846af8dd2 0x22061b882028d63 0x1962319c6330cf9))))) (q (q (q (q (w 0x20c4297463b8c76 0x1a3a0cfc19f0cfb 0x2a441c6ff0e02 0x1b0a442c15f02c2) (w 0x221e36686c38e0a 0x196c342c7010d09 0x222e43f838a9113 0x19ac1cd86310d49)) (q (w 0x140427e83a2911b 0x18741308394911f 0xc7c438489186ea 0x20ae258882a9127) (w 0x19ca44ac21704f5 0x1a4c13986738c6a 0x5bc004816c912f 0x5be15e833482db))) (q (q (w 0x22663f185e31035 0x1e1232cc8390cb1 0x1e0a41cc7d10bca 0x1da244dc7b10be2) (w 0x19da44ec7610be2 0xa5c1ca46778c72 0xc12450c375113f 0x13e41d148a3842e)) (q (w 0x1bfe38086fe89f3 0x14ba330c6370cc1 0x80a452c6370daa 0x1a6c1cd48a7852e) (w 0x22ae1ba83949153 0x22b63ce85e30f55 0x22be3b485e30ee9 0x22c63b085e50ee9)))) (q (q (q (w 0x18c60fd86310cd5 0x2c335c05b0501 0xd141a080e105fa 0xa7445348b38486) (w 0xd0c0308340853b 0x22d641686cc914f 0x1ef245bc87d0715 0x22ee3df88b98bbe)) (q (w 0x22f63c185e50f7d 0x22fe3c585e50ff5 0x18de31b86d50a5e 0x2a460c0610015) (w 0x225c1c548c3859e 0x231e10b827e918b 0x1b34356c7050d59 0x14bc464c4050e0b))) (q (q (w 0x233638086c49197 0x233e40385611029 0x197a468c5c70c01 0x1552469c4050d5e) (w 0x22aa46ac20d0aca 0xe52455c203053a 0x80c1ba88d78556 0x236e46981a491b3)) (q (w 0xa0246ec2170aa9 0xd3c3af48df842e 0xd3c3d448e186a2 0x209c0d248e38eb6) (w 0x924335834491cb 0x11bc0bf80f68cd7 0xb9c07b417f81aa 0x1d4c0a587e485cf)))))) (q (q (q (q (q (w 0x167c1e4857491cf 0x179c3ef48e98b42 0xb141a048eb8bda 0xf342d148ed86ba) (w 0x18d437343c7878e 0x1ff427587e491df 0x80419548f18ea6 0xa241c648f383fa)) (q (w 0xd1407082d891eb 0x2f247cc34111ef 0x162a47dc05900ba 0x23f62d1859f07e2) (w 0xe0247fc8830711 0xbac1a1490185d6 0x1a341c4490385c6 0x219e4338334920b))) (q (q (w 0x8c410149078712 0x9fc14082431213 0xd2412b824c9217 0x1be4310490d8686) (w 0x244614185a0921f 0x244e13888230715 0xa48ac28906a2 0x93a310c6230c42)) (q (w 0x188e140827f04aa 0x1a22211c4230745 0xd4c30546398c72 0x245e34186fc8d13) (w 0x10d248cc4f10c0d 0x246e2cf85a10792 0x143231ac6350d25 0x18d4373491d88da)))) (q (q (q (w 0x13e627b84f88c6b 0x9f2373c25b0499 0x9f248fc25704ba 0xdc430d422b8456) (w 0x248e13e877c9243 0x1872492c5630b39 0x1be435b492788da 0xd8c30d46b78d36)) (q (w 0x1dfc14487209253 0x24ae135828b0eff 0x2a3bfc70d0efd 0x8cc2ba492d81c6) (w 0xdf22bac59d0b42 0x15e4488492f84ba 0x24c60fe832c9223 0x24ce30082ef0bb5))) (q (q (w 0x185c30d82650b11 0x24de1718326926b 0x24e630082370ae5 0xe5249dc22d0441) (w 0x243c34d493d85d6 0x177234dc39b0006 0xcaa487c61305e2 0xe8a49fc3950462)) (q (w 0xb44182442b8856 0x250e16883489283 0x7ea4a2c35f0689 0x22dc296488d911a) (w 0x143c1d08510928f 0x144620e85308a1f 0x16da375c6d70dd5 0x219c1c5494988da))))) (q (q (q (q (w 0x15bc25b860090cf 0x252e11b86008adf 0x1de63bc80810e1d 0x25361f783f70181) (w 0x6844a7c8310a59 0x254e08081a092a3 0xa724aac2d10b79 0x1c0432d4957860e)) (q (w 0xf541eb869a92b3 0xf241df855492b7 0x2226444833692bb 0xe224afc2650c2d) (w 0x16cc2ec496186b6 0xfd42c5496385d2 0x7c1e2804292cb 0xf162b085a2803f))) (q (q (w 0x14b24b3c1590341 0xd443cb496988f6 0x1b164ac86c492d7 0x12fe26284bf0745) (w 0x2592212c4250855 0x10ae2d1859d04c2 0xe8a262c2450405 0x25661e3859f0b06)) (q (w 0x68c4b6c8310a61 0x25c6041841312df 0x10a4b9c1490341 0x25d606380c30032) (w 0xa024bbc4e709a5 0x221c296422b8456 0x1bac36a488789a2 0x1bae16885b88dab)))) (q (q (q (w 0x163a4bcc96d0341 0x15942a8497b8822 0x103c298497d8422 0x1a96352839a92ff) (w 0x14ba4c0c8830c19 0x20c40d049838816 0x1b6434b8960930b 0x1a0634c8680930f)) (q (w 0x6824c4c3530669 0x8b42a8498b8216 0x15424c7c569131b 0x1a7c1cd49918422) (w 0x264e1d685568d3f 0x20de2a788370aad 0x185a4cac5610c01 0x1b3429749978b8e))) (q (q (w 0x266e07a81909333 0xe6a4cec15909a5 0xba42ee46a38d46 0x16ea4cfc5b70b7a) (w 0x1adc1cd49a185c6 0x268e07984728d6f 0x14aa4c3c9870a59 0x15842ce49a589c2)) (q (w 0x26a604181a2934f 0x68a4d5c3a50809 0x26b604188d391a6 0x1dfa173c0d705cd) (w 0x11b4487477f870a 0x18b63168002921f 0xa317c62f0005 0x189c00146258c4a))))))) (q (q (q (q (q (q (w 0xe31480028c4f 0x7ea314c66503f5 0x19a40fd46658cce 0xe6e34e839a83f7) (w 0x1932329c7010ca5 0x1ba4322464d8dee 0x195636b86548c8b 0x193a324c6990c91)) (q (w 0x1a6432b464f8d32 0x199e37c86a68caf 0x1892334c6f90cdd 0x1bec1cd46258df6) (w 0x18f6379863c8737 0x1992313c6f30c4d 0x1bcc34f46658de6 0xe37180028cdf))) (q (q (w 0x1a8a316c6cb0c59 0x1a2c32146998d96 0x19ee345867a8c87 0x258a317c68b0c5d) (w 0x70c4b8468b88c6 0x1a7e0a789888d3b 0xe22351c2ff10c5 0xfd42d046a7869e)) (q (w 0x1b5e030824c8d97 0x1b8e1a1806102d5 0x1ba600480e31219 0x262a33cc62d0cf1) (w 0x15fc2ba46f38296 0x1be623089488def 0x1bee2dc84630b79 0x16742d182610b15)))) (q (q (q (w 0x25260ae83428e03 0x26521acc3590c61 0xdcc1ca49638b92 0x18ee31d860c92e3) (w 0x11324c0c9810715 0x394226498981be 0x26be2ee85ba9317 0x80a4d8c05d0499)) (q (w 0x10f42dd49b38556 0xcb24dbc2bd136b 0x10aa4dcc9410422 0xa0c4c049bb8ac2) (w 0x15842ce85a30af2 0x26f61b1861c9303 0x26fe08a81190015 0x256a4e0c4bd12c5))) (q (q (w 0xc8410144438886 0x13424e2c31b1387 0x207c1c449c78d8a 0x272e011800a9393) (w 0x80a4e6c2af0405 0x1a6437049cf861a 0x6ec4a946e18af6 0x274e1b7820293a3)) (q (w 0x2756155835f0729 0x16a434f89170c15 0x68234fc4eb0b5a 0x174449a49178286) (w 0xe3431a859493af 0x52c27584d093b3 0x65406a80f493b7 0x1adc22249dd8332))))) (q (q (q (q (w 0x141c28483a28d6f 0x268a4f0c61d13bf 0x80a4d1c5cd088e 0xe224f1c2b1055a) (w 0x1b7c2bd49e583a6 0xeac2b1854e8af7 0x279e15983948dbf 0x167a4f4c3ab0a9d)) (q (w 0x168a4f5c5a10792 0x111c2db49ed8566 0x4431749ef8b9a 0x1362028401009a) (w 0x10061ce85630e01 0x13ce33786c909e5 0x14b236ec6310db9 0x14b2380c60b10ea))) (q (q (w 0x27c61c4887590fa 0xf0e2ab83c30aa1 0x6824f9c3630689 0x8b410149f58cfa) (w 0x27e60b0834493ef 0x27ee2ac83a50a9d 0x27da374c0e50dd1 0xdac10149fd85d6)) (q (w 0x271e4e381a093ff 0x14bc36c86970711 0x16824c0c9810816 0xac10e4a018566) (w 0xb6a501c5510a9e 0xe8a502c30505c6 0x12bc1d14a078ad6 0x159c4f44a09896e)))) (q (q (q (w 0x132426083a293d3 0x265423689328993 0xfbc3bd4a0b8ac2 0xbac101477b88ce) (w 0x2ac09481a4941b 0x283e1a883888253 0x186a508c3510715 0xc12509c5d306ce)) (q (w 0xb141a142cf859e 0xdec30e4a1586ca 0x286618a8202942f 0x110a15ac2550569) (w 0x102c2d0443f887e 0x23fe47f860a8887 0x260250dc98f1405 0x3fc0d04a1d86a2))) (q (q (w 0x28861688342943f 0x288e2e582cb0b75 0x1432512c0710179 0x171c4cb861906da) (w 0x28a62c08618944f 0x28ae1d1857f132d 0x262e2db898b0b71 0x286a516c5410aad)) (q (w 0x275c1d14a1b862e 0x28be06e834293af 0x2202518c39b0d51 0xe7c286488186ea) (w 0xa4414986309467 0x28de0a181a2946b 0x171251cc10b0349 0x1552377c6990dde)))))) (q (q (q (q (q (w 0x11643774a3b8ab2 0x16da16fc2df147b 0x29062238a3f8b92 0xb7e30682df0c0d) (w 0x16ea210c4210845 0x158450d4423859a 0x290e15e85b89437 0x1b562c786d50a61)) (q (w 0x264a522c49b0a61 0x86c2aa49938436 0x86c1d68554948f 0x153c1e688369493) (w 0x292e2c08202906f 0xd0a526c3a10b11 0xaac4e64a4f90b6 0x29462c089c4939b))) (q (q (w 0x1862529c0270235 0x9541264a5584c2 0x29660a784d094af 0x296e13f82190a7d) (w 0x14ba4c3c4f1130d 0xe944654a5d8db2 0x139c43f8a109197 0x2986151827e94bf)) (q (w 0x3b6310864b01d9 0x27c2325c2cb0405 0x208c1384a638956 0x2236251888c9047) (w 0x29961b483650405 0x299e0a881550c5d 0x18a2534c3570711 0x18b2314c285050e)))) (q (q (q (w 0xe8a316c15302ae 0xe22535c50309fe 0xa1c0fd4a6d869a 0x58c1a241fb850a) (w 0x29c6274888694df 0x11a6234845f0b6d 0x9f2539c09704fd 0x117c2264a758536)) (q (w 0x29e6106855094ef 0x100a22fc45f1311 0xdcc4e947058e0a 0x274e15482029313) (w 0xd0a53dc2a912e1 0x3540cc4a7d85aa 0xf3c4ba40d5832a 0x16e211cc0c70472))) (q (q (w 0x9ea53fc2cb0b96 0x3841a04a81841a 0x98c03b4a83868a 0x68a542c1910326) (w 0x72c3a24a878296 0x2a2e29f85bc9513 0x162c2cc825b04f9 0x97417283828b17)) (q (w 0x16dc17482d68b33 0x96c1014a8d8b7a 0x2a4647087a4951f 0x872549c25b0b3d) (w 0x2a562a78557045e 0x143254bc3cd0aa9 0x186c30c8a9987ea 0x189c32080669537))))) (q (q (q (q (w 0x2a7e1c487b8953b 0x2a8601180250aad 0x1542551c2891421 0x161430e4aa58ac2) (w 0x2aa61328202954f 0x822555c5a70a81 0x1baa104c6250cda 0x24c385466d8b8e)) (q (w 0x20438a4aad810a 0xb2556caad0ece 0x104436a43b18762 0x1c1638285308dab) (w 0xd6c3a94aaf8822 0x1d940e187129563 0x5243a64ab38f6a 0x14b255ac79b0ece))) (q (q (w 0x3fc4724ab789e2 0x1e242f887d49573 0x2af620884029577 0x1644208828b0f5d) (w 0x24c3b2458f8b1e 0x95c12745918f5e 0x16c4e54abf84f6 0x80a4e5c27d04f6)) (q (w 0x90c1014ac186be 0xd1454189ca9587 0xc12563c243158b 0x217a564c215021e) (w 0xd0a565c5b90df6 0xca2566c34904ae 0x2b3e11682e305fa 0x9ea568c2eb0681)))) (q (q (q (w 0x23e2569c231045a 0x11842264ad586d6 0x249e49385d895af 0x2b66121891f0689) (w 0x80a2a9c5410aa5 0xb8c5684adb864a 0x175e49385d695a3 0x249e209841d0f99)) (q (w 0x2b7627384e90ebd 0x2b7e18983090405 0x1ca2570c3130405 0x1cda571c75d0956) (w 0x80a572c7ef0956 0x10ec41d497192e2 0x1c7c14c820295cf 0x2bae1b4820295d3))) (q (q (w 0x2a576c2150609 0xc1c1014aef804a 0x13c43f84af1861a 0x80a579cadd0ea2) (w 0x2bde1188af584aa 0x2b4257cc5c70c31 0xfd42c44afb849a 0x27da57ec61b0c32)) (q (w 0xa7413f49f79206 0x26d62df89b495ff 0x16ea478caf311e1 0x2b5a580ca7d01c6) (w 0x2540054ad789b6 0x109c21683a29607 0xf242cb8432884f 0x9c13f459787e2)))))))) (q (q (q (q (q (q (q (w 0xa6c1014b058042 0x223c27c850c960f 0x2c2623689df07de 0x95c12d861d10ca) (w 0xef400780349617 0x10e41ce843a801f 0xef61d08434806b 0x10e612d826104f5)) (q (w 0x22bc2f883170ec1 0x1044297443b8ed2 0x9fc02e824e961b 0x8b40fe8ad3161f) (w 0xf40a04b118462 0x29be1b68a6e9627 0x2c561cf84250801 0x187258bc3ef0a19))) (q (q (w 0x167a584c6191612 0xd9c30c4b198ac2 0x1b5c4814b1b8ba6 0x169611885a4963b) (w 0x1dba58fc42f0745 0xde430d4b218ac2 0x8dc1e685769647 0x139c3b54b258bfe)) (q (w 0x2ca62b48550964f 0xe8a595c4e10c39 0x18c0b84b2d8ace 0x277c1bd861e80c7) (w 0x262444f82028c3f 0x2cc6190831b165f 0x2cce24d84a10e71 0x2ccc3a0849d0ff5)))) (q (q (q (w 0x1f5c25587349667 0x16cc07282da966b 0xe8421b42db85d2 0x2cd43f04b37873e) (w 0x4540054b359666 0x1fd424e873c9673 0x80a59ec7db1677 0x17413d4b3f86ea)) (q (w 0xfe403b4b4184fe 0x64c0cc861d00ae 0x22c42f78b209687 0x75448a4b218ec2) (w 0x8cc117827e922b 0x287e0d98a1e968b 0x215c38581d50ed9 0x215e208896e83ab))) (q (q (w 0xe8a5a3c4110a61 0x121422f4b498baa 0x7560ea8ab288bf 0x2bb2007c227001d) (w 0x12c44d142278232 0x28400280a2890b 0x47c00381208143 0x47e28384848147)) (q (w 0x1a7a090c2d51601 0x74c531448586a6 0x268e12d85888d3f 0x298e37d85dd0b71) (w 0x1e8a559c2151409 0xd6c47f4aed8bda 0x1f4c20987269603 0x1c24209874c9697))))) (q (q (q (q (w 0x2d0412d824e969b 0x2c3c13d4b4f84f6 0x2d461858a18961f 0x272a5a9c2450015) (w 0x1844e548c19182 0x15441e1857696ab 0x2d6610b87fe96af 0x157a5adc37515e1)) (q (w 0x10543e346dd8dba 0xba41014b5d8e36 0x2d7e06d816a85d3 0x10a5b0cb4f0b41) (w 0x57c0054b63879e 0x1b5e36b834296cb 0x23b61ae820111da 0x2c5e2d085cd162d))) (q (q (w 0x18725b3c2d11595 0x175c5144b698b02 0x96c1a04b6b8b02 0xe541548af096db) (w 0x2dc6162820296df 0x18ba231c4630bb5 0xda45b845db81fa 0xd025b9c349068a)) (q (w 0x28d43524b7585a2 0x14fc17785b8946b 0x2de62eb861896ef 0x176259cc2271671) (w 0x176657e8b79149a 0x293629f83af0aa9 0x10225bdc8ef12f5 0x16c48f43a98752)))) (q (q (q (w 0x2d025bec3410692 0xd9c4ff4b7f84ba 0x2e0e1308b789703 0x2412645d98bb2) (w 0x13444da860a970b 0xe54059809e936b 0xfc42c082650b16 0xaac2d180090b3e)) (q (w 0x80c193821d0236 0xbbc1168301004e 0x122424789950aaa 0x122629085230ac2) (w 0x162e5688ad30405 0xe1a5c3c3670685 0x12040d24b89912e 0x1ba637485ba9717))) (q (q (w 0x2a0a4afc95f0c35 0x14843e24b8d8486 0x15fc21a4b8f8a36 0x1d425c8c59f0b46) (w 0x68c4268b938292 0x2e5e2f387fe972b 0xd025c9c1591725 0xd8c30c4b9986c6)) (q (w 0x2e76155859e9737 0x2e7e08580ff0e69 0xdd430c85fb1739 0x1e3a528ca51138a) (w 0xbbc1014b9d8bd6 0x72c0e487069743 0x15c03b41cb8eae 0x20325d1c1990326)))))) (q (q (q (q (q (w 0x202a5d2c73d0956 0x5643a24ba78bbe 0x52c3a44ba9829e 0x2eb65ce880a9757) (w 0x1cbc3b181010f39 0x1cb40808786975f 0x1c6a5cfc771173e 0x1fba5d8c1bb037e)) (q (w 0x21325d9c7ed0bbe 0x9c25dac2711086 0x177c40648b5916a 0x2c340498832976f) (w 0x77e0ef83949773 0xe2a5ddc25d04f5 0x6f41c44bbd8516 0x2f0636289da977f))) (q (q (w 0x2f0e144808111c9 0xb042e2867b0de1 0x1c343dd42c185ba 0x8c415b42dd9256) (w 0x1cec0de876e8b8b 0x1bc615183948cf7 0x1c361a082fd04f5 0x16ea5e2c31d15b5)) (q (w 0xaa41ca4bc785a2 0x24c610089309793 0x30a5e5c2170871 0x68a5e6c26704c2) (w 0xd625e7c1590102 0xa7c101435986ae 0x13b43524bd18532 0x16fc5214bd389de)))) (q (q (q (w 0x25fe253897e9487 0x2df25eac4a30d31 0x3e40d04b7d8492 0xf9e1f3857c97af) (w 0xe9a2bec4e70a5d 0x2f6e3178bd98d56 0x68a5eec4f10e9d 0x2743114bdf8126)) (q (w 0x18244bf86e097c3 0x1a3c34a86ff10f6 0x23fc2fa89f08c13 0xcce15e833293e3) (w 0x2ca25f1c1550c41 0x19942bd4b29841a 0x19960a4874e8af7 0x244630689110715))) (q (q (w 0x2f9658c825b11f9 0x11325f3c4310b41 0x1ada5f4c5bd0df6 0x1b8416f4beb8776) (w 0x11441dd86ee8dc3 0x14bc29682bf07be 0xcd44bb84d10c16 0x1a1446686ff0d9a)) (q (w 0xf7e273865b103a 0x26d25f6c9c10849 0xe524dac6ff119a 0x1f413f487990f2) (w 0x21e618c887897df 0x1bba5f8c6cd1619 0x182c1f183bb08ba 0x14b4306852f02ee))))) (q (q (q (q (w 0x247c48043e389e2 0x107620e857c9203 0xe8a2bec1070c41 0x10a421784c912c6) (w 0xeec34d4bf3878a 0x1174064801117eb 0x14bc30583e50092 0x5dc0d181a10a5a)) (q (w 0x198443d86fd02f2 0xcd434386830caa 0x461a9814909e2 0x11760ac84e713e9) (w 0x277a37ec87f0719 0x2fde2c0861d13d6 0x164c29785791655 0x1a4c34a88ef10f6))) (q (q (w 0x105e20b8a348d27 0x68a51ac9eb09f1 0xbdc19a4b2b903a 0x13a452c42f78d06) (w 0x2fee12b837c97f3 0x16825fec5c70c35 0x102c4d349839306 0xfd41d14bff8af2)) (q (w 0x2f8a600c5a1078e 0x40c2be4be382a2 0x300e273860a8afb 0x3002602c0e505ad) (w 0x2045c44c0188ce 0x210c1384b898512 0x139c0ac89b49087 0x12b2603c15902de)))) (q (q (q (w 0x281a35fc39b0d7e 0x281e2d085a30b06 0x281c58fc429163d 0x18342bc89829813) (w 0x1a3c34a86ff10f6 0x103c2068a3c9307 0x14bc2968a690c16 0x1316262827c947b)) (q (w 0x1862534c0f912cd 0x2c22605c2ef05d6 0x177c3ef4c0d93d6 0x264611b89908fbf) (w 0x168a492c42f1249 0x9fa217c563085e 0x24944f04c0f97a2 0x2786049884c924b))) (q (q (w 0xfac02582531539 0xcdc30680fb01fa 0x18e437f897302f2 0x1b6436786630cae) (w 0x1f02025c14906a6 0xa244a342538712 0x178c2f4881687d7 0xb0a608c2d1153b)) (q (w 0x139c3f742c38cf2 0x139c4a746799036 0x20ce41985309827 0x1fba4fcc24913f1) (w 0x178c3e84c158bc6 0x30662f187be982f 0x58c140809d0a4d 0x90c4598b73042a))))))) (q (q (q (q (q (q (w 0x9640cb4c1b86d2 0x50c60fcb73183b 0xe34346881d0346 0x306c3be82890102) (w 0x178c3ba820306d2 0x30860fa81b108ea 0x1eca60fc369183d 0x50c0b181a31826)) (q (w 0x306c3be8081183e 0x1f043df82030936 0x11d40fa8c210eca 0x104c3e84c138362) (w 0x306e296852f0936 0x1b6434b88f51831 0x80c56c877d1836 0x75c28f81a911e2))) (q (q (w 0x6c460981ad0a4a 0x21441848313026e 0x14743c24c138e3e 0xd2412b83829833) (w 0x19440ad43838686 0x21cc1a4415b8c4e 0x21ce168880a8ca3 0x994610c25b0689)) (q (w 0x30964da865a9847 0x1ee424d89870ead 0x30a64818382984f 0x1a6a613cc27101d) (w 0x42408283e50092 0x50c0d081a302f2 0xc2454e82d10706 0x194c43d852f10a2)))) (q (q (q (w 0x1a5424c8495103a 0xd6c4c3868d0d1e 0x1d743ba896109e2 0x76c61387bf1036) (w 0x4160d88c1303c2 0xd0c1b2836915c1 0x125640f81a28213 0x3b2082c1050fe9)) (q (w 0x5dc2e185c10092 0x194c1ad88ff02f2 0x3062024c9610d1e 0x3b638787890826) (w 0x814137827f0ef9 0xb0a137c28300fa 0x30741a240d181a2 0x14b423f89848587))) (q (q (w 0x11ec4e34499910e 0x10122e0c49908ee 0x1b3433186ad1716 0x11e446d45c38db2) (w 0x20c2e1853108f6 0x133428e80ed0f0a 0x1e3a076c5f10e1e 0x20443745c38be2)) (q (w 0x261618b85c291b7 0x17a43c94105820a 0xd6c3a64b8b8be2 0x24c56c877c9827) (w 0x24c3e54ad980fa 0x56a60ec77d1833 0x1d42613c089011e 0x2c62615c7450a3e))))) (q (q (q (q (w 0x3022616c26504ba 0x2741404c09855a 0x236e14488da985f 0x2142618c8cf0aa9) (w 0x126c3924c338646 0x291224dcc1b0a5a 0x291260dc75d169a 0x306c278881b1696)) (q (w 0x172c101449b8936 0x306e493871e948b 0x30d63c685610f21 0x30ca4a8c14b12a1) (w 0x4160828c33861e 0x197c36989690349 0x1e3a4b4c2710ce6 0xa244b44c379472))) (q (q (w 0x30e62b4855492d3 0xd0a20cc4190d35 0x30a261dc18902fa 0x30a661d850f09b2) (w 0x30a42e189851821 0x1e32082cc33020a 0x1f124c2c5f10bda 0x14b429884e70826)) (q (w 0x15b415885a29823 0x90c14c827c9853 0x30f604981a49867 0x82c13f4c3f8202) (w 0x8c413f4c41853e 0x2ff416c4c438416 0xdb40af817d1426 0x311e2e3880a988b)))) (q (q (q (w 0x187416c825b1709 0x207448b4b8597fa 0xdac432868d068a 0x26541018791107e) (w 0x11ec3b085c7064a 0x17c444d8b8b130a 0x14840d88493063a 0x245e08285250efa)) (q (w 0x2be2624c5c71315 0x2ff254ccbfd1532 0x17a429687bd09c2 0x20451c881d0d9a) (w 0x6c41b681e10e26 0x1bcc274894e9473 0x1e0c3d98a390e96 0x25a2379c1b10eca))) (q (q (w 0x1c3c3bc823b09c2 0x784622834517fa 0x1de63be81b106da 0x1d1c274814b0931) (w 0x2aec3b087790933 0x245c37985f11716 0x1df428e85210362 0x1e2a379c1050a4a)) (q (w 0x1bce37987798be2 0xd0445386e70c39 0x80a373c36d1876 0xd0248bc5c71296) (w 0x171c48b836b10ca 0x25a6249831d1716 0x2aec3c584990ec1 0x1bcc37389690be2)))))) (q (q (q (q (q (w 0x149428e85210362 0x52c2e04499820a 0x1bce4ff88a68dcf 0x23d224cc3170931) (w 0x27fe36c89698d2e 0x14843ed441d883a 0xdac5b644998932 0xd9c17786189473)) (q (w 0x2546274895096db 0x1264625c5e31019 0x128c25384188933 0x68c296852f02ae) (w 0x41c081881d10f6 0x23d45e1868d0d2a 0x12643ed44198102 0x2e141a144998a42))) (q (q (w 0xdb40b18a13170b 0x29be0fa8a6f09f6 0x96c4af84d90689 0x31362e38bc506d6) (w 0x23de100825b11ed 0xb64004824d1505 0x313e47b8afd0ba6 0xb641f680e509bd)) (q (w 0xd9c19e86150b12 0x2f1219ecc4f06d6 0x414626833d0b02 0x2f1219ec4750a4e) (w 0xcf45c58af906d6 0xd0219ec499020a 0xd9c56d43ed8dae 0xcf40828a3907da)))) (q (q (q (w 0x187426c834289bf 0x1f2c0498c368daf 0xa2c1c5868d103a 0x15b4158859e986f) (w 0xdac61b88090406 0x137c58d86d70696 0x149c53781b1067a 0x1264082877d08ea)) (q (w 0x308219ec7710f72 0xb2c56d44df86d6 0x2e2a537c4df1716 0x252a610c36b15f2) (w 0x1c7c10183eb0926 0x265c1a584e10f72 0xfae58d85c715f2 0x2e2a45ac8b50a5d))) (q (q (w 0x1df45378c2107d6 0x2e2c09f891687d7 0xfac1a18b8706d6 0x76c0d481050362) (w 0x281a19ec7f5067a 0x28a412a85d1181a 0xfae1b584df068a 0x20fa537c36b16d1)) (q (w 0x1a4e14584110d26 0xc5c19ec33d10a1 0xb4426f8b7890a3 0xdac26fc3430406) (w 0x2c6e18983090406 0x2c6a5bcc5df0ff1 0x11d424c85270352 0x2c6e428833d020a))))) (q (q (q (q (w 0x187412d8b751539 0x2e0426f820309b2 0x214458d83130612 0x1ffa19ec105067a) (w 0x1f3a428c78f0bde 0x1faa58dc7850bd6 0x1c625c3c81509ce 0x1f6a5c5c72709ce)) (q (w 0xa244454c0d8a36 0x1d3c478835b0826 0x1ec43e187e30e2e 0x7d4291851f0fae) (w 0x308623882e69117 0x14ba61bc9e30b41 0x21ec2df860717fe 0x1a543e489950dfe))) (q (q (w 0x23d42f787cd0d1e 0x1ebc38a84e7083a 0x10765c787d30f0a 0x198c1c681a30ec9) (w 0xb7429786d90d2e 0x2ffe3be8aad1836 0xd64352844f140d 0x1c9c205840f081a)) (q (w 0xe242978283050e 0x1a34366838d11ea 0x104c43f88f4989b 0x20740d1870b10ff) (w 0x104c33e4c4d989a 0x31343b287130346 0x1df4556814317fe 0x306c16e88b497ff)))) (q (q (q (w 0xfbc21a48b58efa 0x22d4626c9eb0b42 0x8ec12a8259032e 0xda45ff8c23068a) (w 0x1dda45ac77d155a 0xf843154b27964e 0x1abc25684030d82 0x1a7432f83b708ae)) (q (w 0x18ae20981a3135a 0x2c9c31581430585 0x107445a84e11716 0x2ab41b485f30a4e) (w 0x13840cb42c38efa 0x1f0c1a288b504b2 0xda4161851b02c6 0x20b417c82728587))) (q (q (w 0x23d45e1841d8d1a 0x1ed43c5871b0512 0x75c55682c30eda 0xcf424c81b1024a) (w 0x222c09b813f0efa 0x1df419e84990362 0x1f746118c3683af 0x14bc58681430816)) (q (w 0x1a5440e887b0346 0x13c404989610d1a 0x1f0c3f187690e9e 0xf8a161c2010f62) (w 0x21ec2d3817705c2 0x1a5458d86530dfe 0xd6c4b088ff0d1e 0x1d9c3d7874d0296))))))))) (q (q (q (q (q (q (q (q (w 0xb862f98b8f0fa6 0x21ec4bb83ff0a5d 0x258434686950d86 0x24c3bb876b0e8a) (w 0xd6c40a43e38b22 0x16c0b543ff8eb2 0x2a0c360c0c10c57 0xffc2d0825b04ce)) (q (w 0x14bc1a582830816 0x1b341c4883f071a 0x68c3b8488b8d1a 0x50c445881d116b) (w 0xf5420786e09117 0x14bc586852d08a2 0x1b342f589db12ee 0x196c40e88cd0dfe))) (q (q (w 0x1ecc3a587830346 0xf8c44587c10eca 0x1b8612885f30286 0x21ec256840f0a5d) (w 0x23fc34a86bd08b2 0xd6c4c389610c42 0x1ddc3b58745029a 0x2b64048808b07c6)) (q (w 0xffc14184428117 0xe2441f838d0a5e 0x1faa048c68d0d9a 0x20fa0a6c7590296) (w 0x110e58683e390fa 0x394005824700c9 0xf4c1d28491005a 0x2dc0598403080a)))) (q (q (q (w 0x2c642d0821f0816 0x2de61181fd055a 0x2dc3b9814d0345 0x24440e86ad0886) (w 0xe0c61185f30116 0xb0c28d82e10dc2 0x22e10081b10efa 0x1b3405b8b0d0f75)) (q (w 0x2a1c32f881d0d5e 0x1d943d985910e96 0xb8437083830116 0x6c4161851b11e2) (w 0x2582045c2010efa 0x146c4738093092a 0x1db43da87c70ea6 0x76c04587d70ffa))) (q (q (w 0x4cc09e81d703c2 0x12640d88125027e 0x22e5e2877d067a 0x1062048c3b70d7d) (w 0x1ebc3e8871509ce 0x2e3c3e987670f0a 0x179439240b78a46 0x75a10fc41303af)) (q (w 0x87c29786d912d2 0x17943c4421f8f1e 0xb8627382c38fde 0xf4e40d85e50f2d) (w 0x2dc45e821f05c2 0x2de0d88853117e 0x2dc10fc51b10a5 0x41c206869a816f))))) (q (q (q (q (w 0x6942978145028e 0x129c40e887b0346 0x41e34686950946 0x24c4b084f1130e) (w 0x1f8c3b487e10e9e 0x5163d887c30f0e 0x68404681030091 0x2584346881d0346)) (q (w 0x1ebc3e8874d0296 0x2e3c3e987670f0a 0x261c08389608093 0x28f2081c7ef0ea2) (w 0x207437f868d0d9a 0xd6c54385eb0cb6 0x40c2f280930eba 0xd6c4f841038126))) (q (q (w 0x40c3a38795020f 0xd54206888c8207 0x14bc2968285050e 0x1b341c6825312fe) (w 0x1d7c543881d0d1a 0x24c081881b0fe2 0x1dd408387448207 0x22f408181478eee)) (q (w 0x51428d88f10092 0x2dc0f081db0fea 0x12640d881250116 0x1f6a024c77d067a) (w 0x21fc38f408b867a 0x24205bc7b90efa 0x101429883e108ae 0x25a435986d90806)))) (q (q (q (w 0x2e141a240918826 0x28e41f6410386da 0x138430e8103188a 0x7d41b687cb016e) (w 0x6c40458523063a 0x203205bc0490932 0x2dc081c78f0bca 0x20f434640b78fea)) (q (w 0x28a42a48938828b 0xe7c37c84470922 0x180428d8a9917fa 0x4cc5e2836b0b8e) (w 0x76e25d81e11636 0x94e2d084290a19 0x28a42c082ad0ba2 0x1a4c3dc42e194de))) (q (q (w 0x146c5e282e11012 0xb841b58ada85c3 0x6c43ed831d03b6 0xe320edc7f503c2) (w 0x28d430e4145828a 0x29bc236825285c3 0x94e1568a290b02 0x2af458684cf0fd1)) (q (w 0x2074356887b0346 0xa2c1c5868d0d2a 0x76c08143558126 0x12643be8049016e) (w 0x13842974049867a 0x76e18b8048816f 0x27c420cc34b0289 0x1d9c3e9828909ce)))))) (q (q (q (q (q (w 0x2ab43e88715171e 0x139c52e44298a46 0x1c943f7841312d2 0x27c45a544579036) (w 0xd2c34a887b0a5e 0x148c5568145071a 0x8ec1028274892b 0xb445ba89410ce2)) (q (w 0x12b62ef8722894f 0x1c9c4f8834b094e 0x2ab408984950512 0x56a24ac77d0a46) (w 0x14c0d180cd099e 0x1a3400a8913103a 0x5141c688e50696 0x25a435984050806))) (q (q (w 0x12545c584130512 0x148c556851b065e 0x10a422b87710efa 0x14e3be85230a36) (w 0x4240adc21b1109 0x178416889410fe6 0x14c3fd85df0ff2 0x512029c1730226)) (q (w 0x2ab438a87670512 0x1afa084c77d0a46 0x14c41db83e109c6 0x1b6420284030a5e) (w 0x1fbc20989690d66 0x129a1dbc7fb0e4a 0xa2425644298226 0x148c5568429028a)))) (q (q (q (w 0x148c3b8836d0efa 0x14c1b68109076e 0x76c02481b1024a 0x148c55681f50a36) (w 0xcf43be84990116 0x4dc0a18c1e80a7 0x84461d8adf0346 0x1edc16889410cc6)) (q (w 0x14bc2f088bb0db2 0x1efc08981b109ce 0x146c3d985230eca 0x1ef40a18a208213) (w 0x1b6433185df0346 0xede51c8ade867b 0x18741db82d11171 0x1a8419e852f09c2))) (q (q (w 0x1d9420981090f82 0x1ed43d787bf0e26 0x6c40fa8aad00a6 0x76c3be8499065e) (w 0x14e024808b0a46 0x1f443a681070fa5 0x42628d88f10f8e 0x276c30585a91479)) (q (w 0x233437f868d0d9a 0xd6c543865b103a 0x1fec40d87ef0eba 0x50c595433d91e2) (w 0xc241c483830d1a 0x115e16884290696 0xd6c24ac5df0eb5 0x177c40c44a793e2))))) (q (q (q (q (w 0xcf422b8b79094e 0xcf628d88f10126 0x42419e81470ed9 0x42628d852311e2) (w 0x1f412a894d1239 0x10a45ba861d0c32 0xedc56f813d06d6 0x1d9c2ef87cf05a2)) (q (w 0x148c3be81b10fa2 0x2b7a09ec51b03c2 0x2e9c0a3c42906d6 0x1df4406833d8126) (w 0x1a4c1298808876f 0x1db428d8adf06d6 0x6c4084813d076e 0x148c0ed877d0932))) (q (q (w 0x14c0f080490116 0x139c40740498f72 0x22e0ac85c080a7 0x1d5a09ec5c30fb5) (w 0x3b429341db869e 0x115e28f877081db 0x80a24cc5250ee1 0x1b9c3a444a7863a)) (q (w 0x16a634a838c895b 0x4f234dc5ed0fcd 0x53c3a646a1862e 0x2f3c38f46bd8f8a) (w 0x1b8662587da8d7f 0x178c3ae46e78d42 0x11f623e8bf88e47 0x23d2048c09110fd)))) (q (q (q (w 0x213c3dec81d0d1a 0x14845568b8f0e2a 0xd441aa47d78a46 0x2e223fcc7f10fd6) (w 0x1fc41a888db05f2 0x1ef44f0483d8f12 0x24241ec83d0f7b 0xf7a048c1250be6)) (q (w 0x24438f43df86a2 0x148455684750fae 0x13ca048c77d0a46 0x20bc1f084a38946) (w 0x1acc36c840312fe 0x104c3f7887f12d2 0x3c31e864089e7 0x9cc29783e900d2))) (q (q (w 0x19cc36680ab0152 0x207411f823d0c8a 0x27845da869d0cbe 0x20f430184f302b2) (w 0x1c3a007c2890826 0x1f5c00781d783ae 0x148c2908aad0a36 0x18242fa882e801f)) (q (w 0x8f427684ef10f6 0x24542c689f10d2a 0x1fc43fc83511546 0xfa4251423d8826) (w 0x2a44bf852f105e 0x207432286cd0153 0x2a211fc4130cbe 0x2a6209864710f6))))))) (q (q (q (q (q (q (w 0x19d41c5833104e1 0x8fc0d180a90d2a 0xa243f7823d0c06 0x2443eb871f0f7a) (w 0x2ab428d81b10f4a 0x5cc024877d0a42 0x1fd4373852303ea 0xe2c13683368153)) (q (w 0x2fd211ec6950d0e 0x14b422d80c907ca 0x5dc0bc89670a5e 0x8f432a866110f6) (w 0x1af43a6834f09d2 0x2340498087171e 0x2faa064c51b0a42 0x114406983e50b5a))) (q (q (w 0x5e419a852f0a5a 0x1d341a784e917f2 0x148423a8b8f0d7a 0x1a3442241798a36) (w 0x146c0648b95103a 0x9b641f8808847f 0xf7c3af85c7132a 0x17bc2f587550eb6)) (q (w 0x17cc40e868d0e8e 0xc5c40e868d0d4e 0x2e5425d823f02b2 0xcc628d877d0192) (w 0x2334342865302f1 0x2e5440e86cd0cb6 0x1d720bcc51b0192 0x1a9c19bc7470bca)))) (q (q (q (w 0xf7e5ca881d0d1a 0xf9629683d517a9 0x1a621f4c97f133a 0x25fc1f484e509c6) (w 0xfa453681fa87d3 0x5e41c686a70eba 0x1a343668331047e 0x2e5432d881d119a)) (q (w 0x1df40d887a50192 0x784373851b0092 0x148c3b887f50152 0x148c3b840498dce) (w 0x12602487b88153 0x512064c5ef0f0d 0x1984543417986da 0x7143a3823f8b52))) (q (q (w 0x116e51c82028663 0x187422d88f70405 0xb2c1f644a397fa 0x2074346883e89e7) (w 0x16a60a587568b1b 0xd122d6c21b0015 0x1f7c3f04609848e 0x1c40ca463d953a)) (q (w 0x194e0fd838c8c8f 0x1956002800702d5 0x1af61c4883f07fd 0x1c92304c3690c11) (w 0x284c251475b8bbe 0x1c0b844a3901e 0xd2c1344787800a 0x1f7e2f887848f7b))))) (q (q (q (q (w 0x14244ef84c91625 0x1c41bd80ef01aa 0x191e1bd86468993 0x18e1fd80d500c5) (w 0x2a9a3fcc5e91015 0x186a41ec37b0a12 0x139c04542e985d2 0x22b42f187ef1036)) (q (w 0x222e29087ca90ff 0x1074472488d8dce 0x24c0e2841d871a 0x24c0e284189173) (w 0x103c4ad84068833 0x151c103815308b2 0x68c139860b0a5e 0x1ab437f887b0f1a))) (q (q (w 0x1a544c0881d105a 0x251c3c8868d0d1e 0x139c20c83550716 0x24c0e288b90f12) (w 0x5e419842078efa 0x71445c87890f2e 0x146c10380930a36 0x2fcc3f641798efa)) (q (w 0x81e2f785eb0fce 0x146c3c487eb0e32 0x15ec16f43318dce 0x14b4297840d081e) (w 0x196c40e86ff0d9a 0x55c2be42df89ce 0x18a416f81a50346 0xa141458093038a)))) (q (q (q (w 0x1e3c2f58357050e 0xd14575814c85bf 0x8ec4c1894b063a 0x1a342df882d04ea) (w 0xbe40a1838911fe 0x7144e481a50346 0x106614582830126 0x10643c889830711)) (q (w 0x146c0e284e705be 0xb7e14582830976 0x168c611856d094d 0x2bac3af44198b42) (w 0xf143ff44a79702 0x2074366852f0816 0x128e19284a28af7 0x202425184e10af5))) (q (q (w 0x28a4101457d8bde 0x2c623afc94b0c53 0x179c3c684a30c1e 0xc743af85c70f26) (w 0x12ec2be87970f22 0x128c20580b68afb 0x19d443d88090832 0x8ec3be82f904ea)) (q (w 0x132456d4419868a 0xc743af85c705b2 0x1e5c3c8870f0e8e 0x3e40a183430832) (w 0x15f40d281a3150e 0xb663be80930976 0x1a3440e8a87094d 0xd2c18e83250712)))))) (q (q (q (q (q (w 0x71419882df05b2 0xa2414582830126 0x124373888d02f2 0x146c3f441798efa) (w 0x1e4c2e3875e85b3 0x5e618b817885bf 0x205c2bf811f0745 0x21542f5842f124a)) (q (w 0x5e4406411f8f2a 0x16846118b7082f3 0x15e422c86068663 0x103420785a10d4a) (w 0x1b34297852d0816 0x106632d881d0dfe 0x5e222cc5df0f9d 0x25fc1f244a38bca))) (q (q (w 0x19d4358887b080e 0xd1400a823b04ea 0x6940a1862d0026 0xd6420c81fb0346) (w 0x24c0e284e706ae 0xd6614382830696 0x27c21f2c4a30f1d 0x17943c7440789ce)) (q (w 0x128e2ef87ec8833 0x20420a2c1c50289 0x51414585df06b2 0x714214851b0946) (w 0x5163be80930696 0xd662ef83b71031 0x71421485f3028a 0x5163be80930696)))) (q (q (q (w 0x146c0e284290945 0x2b7c1b48108876f 0x177c3f681470213 0x17cc29081c5076e) (w 0x1df444583e50126 0x51e373851b02f2 0x24c2f9842906b1 0x7140a284070efa)) (q (w 0xcf42908108828b 0xf942f981c5028a 0x1b9c0bc877d1116 0x81c3f54109828e) (w 0x24445c82830516 0x2e3c3cf81c50efa 0xc5c28d87890a36 0x2f320a2c51b0fde))) (q (q (w 0x2be410186010b2e 0x17ac3e783250b8e 0x18a20a3c31d00fa 0x1f3c3e683250b8e) (w 0x51c42785eb0b1a 0xd2c1a887d3063a 0x51e3c281c50efa 0x19844b382f71209)) (q (w 0x5e60ac81c5047a 0x51c0bc89c9109d 0x1f443eb87850976 0x14840e2877d0f36) (w 0x5e61a78708828f 0x2460e280910e21 0x1e8c3d48bf30f4d 0x201c5f98818840f))))) (q (q (q (q (w 0x2441038351102a 0x17ac141828b0512 0x8f63be88b90bde 0x8f611e896b0f01) (w 0x2ff4270857b1011 0x2c642c08ada85ef 0x278417b88111006 0xa2c1448091040e)) (q (w 0x22e42f785eb0506 0xc741a581c50efa 0x150450d4091847a 0xb7c2e385e70f1a) (w 0x1a4c18e87910ebe 0x71425d823d0122 0x1b9c0848145028e 0x2461a5877d0092))) (q (q (w 0x206c141811f1025 0xd4445c858d001e 0x1e541ef89e1069e 0x4941a580910f56) (w 0x51c049851b038a 0x1243738109028a 0x81c388400f8efa 0x47e4e489e08123)) (q (w 0x17ac14182890122 0x7143be88b90bde 0x81e08f87808123 0x1df428d83550121) (w 0x3c103880d038a 0x4240a28147038a 0x3e3be80490dce 0x1d7440d8bf715bd)))) (q (q (q (w 0xe241a5834f06a2 0x1a34141828b1026 0x1f444f0881d104e 0x51400783170f56) (w 0x1b9c29081c50efa 0xfa4329400f8212 0x2074466868d0d9a 0xdec5fb40498cb6)) (q (w 0x222c02489e08123 0xb640e287a5069a 0x1df43738109001e 0x1e9408f888a801f) (w 0x7143be82d9001e 0x3e3fa86e70212 0x2632024c3af0921 0x14943b54109846e))) (q (q (w 0x147c3e2411f8a3a 0x14fa08fc11f0ece 0x5945f481458b5a 0xb444a08343114e) (w 0x10fc26841478a3e 0x1044404416589a6 0x80a11ec7cb040f 0x3243ec42d98aca)) (q (w 0x2c3440940c9930a 0x1f642f4880285bf 0xcf616882f791d6 0xd363ba85e10edd) (w 0x1fa21aac1cd0e99 0x6421acc80f09ce 0x218a1dbc37f04c6 0x3962db85b901ca)))))))) (q (q (q (q (q (q (q (w 0xf7e2db8c050b71 0x27ac23689df0a19 0x1b9a1f2c6190c3a 0x3e3dc800f0152) (w 0x22d21f4c1b90e95 0x30643b844078286 0x6e40a481a28853 0xc7c18c88d8887f)) (q (w 0x3c19188548947 0x1e9435f8770894f 0x1d9c5e787148993 0x1d5c049843e89a7) (w 0x10fe3d287cb0ee2 0x1d4404981b91729 0x15ee3cf87c50ed6 0x214a2bec8910405))) (q (q (w 0x16b629185978646 0x198c21f4629801e 0xe4416c8b908ca7 0x124216cc37506e2) (w 0xe46005810d0896 0xf642aa80650426 0xe7425c83ab00f6 0x220416c824b0aca)) (q (w 0x128c0f181ed06ea 0x3c52888530a36 0x2c088804885b3 0x19422385bb059a) (w 0x1ec28683d91056 0x173c30d861907ea 0xabc15582030496 0x146c25181ed03c6)))) (q (q (q (w 0x16841f783e48093 0x12444985810c3a 0x214c28d816d05b2 0x128c0f181ed0142) (w 0x129c5d6800f14a2 0xdd444940498c52 0x1c8203dc00f00cb 0x14bc2ca88b10386)) (q (w 0x19d4416887b0dca 0x13845568c1b04e6 0x81410188910552 0xa0c5018b570ab2) (w 0xe54191831f0632 0x129c3be800f00f6 0x2a1a03dc0490c52 0xb0c125c4e90cfa))) (q (q (w 0xb6619b82cd8a36 0xf6655688b110a6 0x3b63ed80ed1139 0x7b460d832307b1) (w 0x1c821f2c1b103c6 0x197c0e188ef0b2a 0x15640a181a7033e 0x4d409883d1031e)) (q (w 0x20ac1d5849101f2 0x4d6270883d13be 0x4d419b81b907b1 0x306c01a86190b5e) (w 0xaa412f8261155a 0xe5444982831122 0xc8c458885300ca 0x18a402483e500f6))))) (q (q (q (q (w 0x129c5d6877d001e 0x6e40e187088093 0x8041b88afc80cb 0xf3c013814080f7) (w 0x2d5c5928577043a 0x5fc2d888551406 0x9844a28b991736 0x224c4ea889104aa)) (q (w 0xe54191831f0632 0x13cc4e6413586c6 0x3134537419f8556 0xd8c0cf88930b02) (w 0xf9622d86d686e3 0x280c1d285af0921 0xe743568577080a 0x1734297850d0d9a))) (q (q (w 0x128e4de8b9b09c2 0x186c24884e11195 0x8745ab85b10b6a 0x128c22d8c230caa) (w 0x92c3a644a386c6 0x149c2518b8f0ece 0x4cc4498855043e 0xc8c18f8319027e)) (q (w 0x77455683711836 0x4d40d881e303da 0x3c0248bad0efa 0x4d629188528093) (w 0x14bc1b8c831087d 0x22c419b81b9087f 0x102c10f813511e2 0xe541b982650b42)))) (q (q (q (w 0xc7c18c82030556 0x1243be800f0646 0x146c478843e826b 0x10fe191800e843f) (w 0x1e02251ca870af5 0x14b42f285f50d12 0x207437f86cd101a 0x13c428d84a30cb6)) (q (w 0x2d2c5a688b110a6 0x774556843f07b2 0x4d40d881e303da 0x4d6024877d001e) (w 0x1c3a1ecc43f10a5 0x68c0d381c305f2 0xbe633b866304e6 0xbe437685951011))) (q (q (w 0xe7c28581950286 0x306c2ac8577073a 0x177416b85ba894f 0x155407980ef0916) (w 0x9cc0a18205031e 0x22c442a867705f2 0x3bc43144b98a46 0xebc02081410b76)) (q (w 0xeac247848b090e 0x18c2ee83a307a2 0x6640ca813901e6 0x14c4297849309c2) (w 0x12e436c871f0386 0x2ab442a88b1094e 0x97c1308c1b006a 0xc7c101838f0552)))))) (q (q (q (q (q (w 0x148c18c88790506 0x182c3cb40638a36 0x1bfc40685e50bea 0x30c03e84a30cb6) (w 0x24f41a5838104c6 0x14bc205852d072a 0x22c419b81b906e2 0x3bc154889281df)) (q (w 0x6e41b8852f1836 0x18c47888b1066e 0x10fc1ec85230a36 0x4d45d6877d001e) (w 0x21343bb40638092 0x87c07640ef8f5a 0x78c0f681dd1836 0x3c09a80630362))) (q (q (w 0x67a031c0490efa 0x275443b893d06ba 0x159442a40ed801e 0xe8a079c8fd0406) (w 0x10f42df84730802 0x15e42c189db1232 0x196c2d088cd0dfe 0xb0c1258a870816)) (q (w 0x2154458833707a6 0x4dc3ed851b0a1e 0x6c419180f3027e 0x273408281dd03c6) (w 0x7b40ee8aad0632 0x2eb43be800f01da 0x2b02076c0630092 0x3ce18c8395063e)))) (q (q (q (w 0x124209ac893001d 0x1b6429585b50926 0xbe425384e70a9e 0x22c41e982c3075e) (w 0x149c42d811110aa 0x2ab460d816302c2 0x19416641118286 0x4444588853066e)) (q (w 0x306c55683450682 0xd7c154825504be 0xa0c191813503fa 0x1df400785ad01e6) (w 0x1240768063175a 0x1f6c16c88b081e7 0x41460d8aad0646 0x6c40f181ed03ba))) (q (q (w 0x12403180ed01e6 0x1263fa877d001e 0x1c2a031c0b70c39 0x1d8a032c0651512) (w 0x1f9a05bc79b0126 0xc3c02440ed8a36 0x6e44b94049801e 0x2e54251874881e7)) (q (w 0x4460da8752820b 0x1fa209ac6650f39 0x14842cb41398992 0x2bf2024c00f0092) (w 0x2f220cfc2010b9e 0x229c0b541b586be 0x22c25641dd8686 0x3c1878048843f))))) (q (q (q (q (w 0x126391874e801f 0x1eea166c685180d 0x1cc216cc73f03a6 0xba217cc1c5037e) (w 0x74c39542e994de 0x2784395431f838a 0xcde39987370e5e 0xe063c885e51025)) (q (w 0x273a1c7c1e716dd 0x187430d85810b9e 0x14b442384e11026 0x2040d286630db2) (w 0x4042f1838f0e4a 0x2cd431e87db06ee 0xf66294826b001e 0x14a4135800f0e79))) (q (q (w 0x1264290831107b2 0x6fc4e9870687b3 0xc1c24c84018386 0xf640d883950462) (w 0x14a4135800f06ee 0x1fbc4a8875c87b3 0x1d3c4a887d4887f 0x1d0221fc43f0bc6)) (q (w 0x5d2251c5e30202 0x11141cc845500ce 0x189c00186410d72 0x2a1c0408003810e) (w 0x221c36c86630cae 0x52c27482510a5a 0x1f5410180fb01fa 0xc3425187350e9e)))) (q (q (q (w 0x18f42d3843f060e 0x9ac0078311166a 0x4043ed40678a52 0x148403341758e7a) (w 0x19e24c851d07b2 0xe660df81b90e51 0xe6439581c90e89 0x3c1ec80670733)) (q (w 0x2fda033c52904d6 0x19c3dc43d98556 0x30fc208896c80cf 0x115640487cb087f) (w 0x24c208814912dd 0x1ca439f87330e5e 0x2f7a22ac4550947 0x3c22a4135826a))) (q (q (w 0xb8222ac52904d6 0x115410182ab0b02 0x1d042ad873a85c3 0x2d5c3e5843f0daa) (w 0xba42a085791012 0x136417e82d10c3a 0x149c17084df07ca 0x14a4135800f166a)) (q (w 0xc1c188830d1102 0x215c40442e18fb6 0x7c21f2c7cb0126 0x1f42129c9d504a6) (w 0x2b9222ac7330956 0x115404984110496 0x94c1f28ae3104a 0x3c26f82030286))))))) (q (q (q (q (q (q (w 0x14a4170851b04d6 0xa129c30d060e 0x198c32b8a87179e 0x3f429688870db2) (w 0x254427485df01f6 0x2ad41018b8f04a2 0x11d43cd874d0fa2 0x14c420888408007)) (q (w 0x41440e86cd0a5a 0x3c25180030126 0xf9628d852904d6 0x9ac00780030e65) (w 0x2da410140038a52 0x2074366852d09c2 0xf940018093020a 0x3c1298ba50a36))) (q (q (w 0xc1c170852904d6 0xc1c1868b3f061a 0x3c1cc87710622 0x164a001c52904d6) (w 0x23bc3ee8717051a 0x306c29886d30bc6 0x4140f3857c820b 0x4161bb861d0af2)) (q (w 0x1d043f0843f1025 0x2cd40828529166a 0x1f2c294826b001e 0x149c27d861d1496) (w 0x306a082c3770a52 0xba4129c89103ce 0x138430e845b16e2 0x2074366852d0a62)))) (q (q (q (w 0x50c3e580930346 0x1242170c37709be 0x186c22d82ff0d16 0x101427083a50c3a) (w 0x2752174c411161a 0x20941018a6f02fa 0x207435786cd05d2 0x115404981a30cbe)) (q (w 0x137c0a182e10926 0xddc294826b001e 0xb861868311060e 0x14b429884e104a5) (w 0xba60f38bc884a7 0x207436683d904a5 0x5641748aad0346 0xddc101879b171e))) (q (q (w 0x1c444f0871887b3 0x9cc2ae820887cb 0x1faa21fc28d0b2a 0x10fa22dc7a713c2) (w 0x5643d5443f8bc2 0xf9422d843f0fde 0x100c07d80fd00a2 0x23bc19b81a50346)) (q (w 0x1b4c33b86630d5a 0x94c60d86d90d9a 0x14a4135800f05d2 0x146c101809306ee) (w 0x246a129c10507b2 0x20f417485810556 0x10fe10183d986ee 0x1eaa129c52904a6))))) (q (q (q (q (w 0x2e94129445b8956 0xc44186810505c2 0x9ac00782f5060e 0x18a082c0030a52) (w 0x14a41ec82611836 0x12ac383406386ee 0x14bc22a84130e4a 0xc3420042538a5a)) (q (w 0x4140d88395060e 0xddc294826b001e 0x4a2001c7710006 0x1ee2082c6630c92) (w 0x212a001c0670006 0xe9440485951476 0xba41ec8c1b080a 0x23bc36686ad0a52))) (q (q (w 0x9cc10283770da6 0x80c36c86770506 0x1c942f1871680cf 0x80c1bb82e90253) (w 0xe541888067010a 0x1494291837703b2 0x148c2f187da84e7 0x1eac23e87e085c3)) (q (w 0x1b0c29182e10eba 0xe52170c6ad080a 0x6bc0d481470bb2 0x1b3429182e109be) (w 0x18720a3c37504e6 0x28a41558b6b162e 0x1f520d7c3750b02 0x148c0a382e1982a)))) (q (q (q (w 0x147c1398311035e 0xaa40ef41478a52 0x51c0d78c1a83bf 0x149428f85290622) (w 0x51e1ba81df04e6 0x51c0ef80850e3d 0xe520a3c20306ea 0x77c29281d900c6)) (q (w 0x306c298406386ea 0xc442948b35035e 0x147c1ba81df00c6 0x51c10185250a46) (w 0x1f2c294826b001e 0x18e18683070a4a 0xc4403380850251 0x26944484067860e))) (q (q (w 0x19c21f82b91836 0x3c1888b35060e 0xddc1ca852904d6 0x1494291838f0362) (w 0x1c52033c06306ee 0x1ccc10181d105d2 0x9ac007837700ce 0xc1c03185250a52)) (q (w 0x80c1ba81de80cf 0x3c18380670396 0xc34031852904d6 0x29a001c0030f72) (w 0x1aac03483a70066 0x188431787110c7e 0x94417485e107aa 0x101407d80fd02ae)))))) (q (q (q (q (q (w 0x68c10187ab0806 0x1dc44f08093034a 0x1b64324866302e6 0x1c2a031c6cd0d5a) (w 0x80a033c20305d2 0x19c1f2808585d2 0x1b6433180630826 0x2145c54063899a)) (q (w 0x1334298852d0826 0x18c3318336828f 0xff40a380638db2 0x1334294826b001e) (w 0x12645e78716835f 0x1e6a0efc4d30a42 0xae645682738a42 0x139c3e985210fc5))) (q (q (w 0x77c40e86cd0a5a 0x6bc15c820305d2 0x77e139879c835f 0x1c1a139c47510fd) (w 0x2f3c4a9820305d2 0xd6429642b982b2 0xcde266881d0d9a 0xba40d280810e21)) (q (w 0xcdc15c8203175e 0x6bc23a85270932 0x1334294826b001e 0x9ac0078062835f) (w 0x206a031c4cd0a52 0x94a15cc7430956 0xae4273838f00c6 0x2cd4599852108aa)))) (q (q (q (w 0x14a4135800f035e 0x14b2031c311060e 0x2f3c02541af86e2 0x77c39a87e30e9e) (w 0x3c1fe85210932 0x133429488f104d6 0x14b40d786d90cc6 0x12e266852911e2)) (q (w 0xd4c30686530e05 0x116c39741af95c6 0x102c500882483bf 0x94c2978b0d0af2) (w 0x148422a8371035e 0x9ac00781df166a 0x9ac00782b90a52 0x6be266852911e2))) (q (q (w 0x11d4293821f0931 0x18c47881af0096 0x18e1888529099a 0xe5c0198069014d) (w 0x1014355863f074e 0x3f42098a670c42 0xf9419bc15102aa 0xba42f081a3034a)) (q (w 0x80c3f7809304a2 0x9ac007876b0e6e 0x192433181730a52 0xdc636686ad0db2) (w 0x68c0d283370e2d 0x24c12882e90bc2 0x1da439a82030fc2 0x9ac00783710a36))))) (w 0x192433181730a52 0x5ce36686ad0db2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1139511317548761135),(7,15033811097),(8,37782510797047329315872797),(15,109412682498185),(26,1080987069898670224),(36,136353804419100),(37,41874454786647333307392140243533946912),(38,123624987840968476690931730),(41,138544975421531),(49,343036697295257856762198674801022034370592),(50,711654512695975969),(51,477901681319263231827064897552),(61,1139544862251032757),(66,7121289988149154652305),(69,29319845736439718850330655),(72,1139543208688459933),(80,927837191354318991),(81,963870386419859607),(84,1761310),(91,7600896314764337471503),(100,15436791990),(104,34456525915544701768908806),(106,8117414157133615882380),(114,1099011914909302966),(118,126458266435674),(119,708177871660773671217211375630),(121,10551974491763392094230),(129,2031798),(130,8782503735888453515113983645982734),(131,37783396411922745173213213),(132,15503999145),(136,8264843959342521901073),(143,6040436766),(144,1099011912359174291),(148,136353804320784),(154,5801299041201998267590826514448415),(156,86446239720618525129564192),(158,1753270),(162,1022417731935420554),(163,3925274191638684915907234265309701991276601376),(166,8855419025868774957083),(173,8523238035800653537435),(178,856689267197407851383156326406),(182,981886983952629915),(183,1414228693312036890),(185,17728055680745445951763236370417545591877672277104997884616736),(186,117657944973335),(188,5756032705081943482384),(191,121508115734677),(207,1139544312495177909),(215,343045835839140918520853871422220408315936),(218,869297544030847121),(229,702645114417979425),(234,1008911880251637793),(235,136351656837136),(237,85766269542459),(238,65893393987040002270527634),(239,9150422813660022513722),(253,1819489987075645487),(259,131947905556559),(260,30829600828698431366184966),(271,460560846300209164299276648479),(275,968374537145409671),(277,96218677321870),(284,70427603630808318149271692),(286,131955220553809),(287,27505460689152772346716174),(293,29319808793381737081315342),(297,871584748658467005220858331168),(310,1441283826516353056),(311,3288653839),(313,623996741244265904558198489119),(334,106114953126063),(346,7084346957107501006992),(348,9298275989428407902297),(352,36272091640008663909163026),(353,136354073067610),(358,1032515439619671655611281924127),(359,842273746773524627),(364,8855301930079440609313),(365,134704335896755),(366,8855301942176215605295),(367,871584749912701461206173081632),(368,136354073329754),(371,116560246309013),(372,869298093786636433),(379,16242229462),(380,864774697848676383),(399,711652310518341665),(408,596749969978079793935746924698),(409,54104042550657984898613279),(414,1035945574590242995),(422,136354878177310),(426,7600761173241754034209),(428,138553095626845),(448,136355549462640),(449,76169411027718040785748122),(455,869298094457725073),(456,73450213503411346694291590),(460,711654513232846881),(461,216059672625224),(468,7674777890850203615367),(472,4665484109443757495728421985124487),(475,41875144472763757057525538908229812372),(478,8265100726655300206736),(481,127008761258150),(482,1121528813870252208),(483,132505715417264),(489,138555109589116),(495,9003105606937009897652),(497,1589832795231215648),(499,4575283473772280610860),(500,7084252339176946802719),(501,9335174030107950293146),(502,846779546229653676),(511,9298239962829606625341),(512,477899263356943534823896784927),(515,1288116365248692238),(523,279803768429039432424491483185),(524,1491065),(526,19647073926784454924427278),(528,132505379938511),(529,1099011913835520147),(530,132506252378321),(531,123709286916241),(532,113260301246479),(533,1135039612819579088),(535,1085494517279621265),(540,130303873360038),(541,117658348625950),(545,34155733486838174628306976),(554,9150512885652569923662),(555,1794078),(556,133054732378190),(558,309514329630138465305336471574),(559,119861331779735),(561,1135041812513841332),(564,133605831155925),(578,4612203982417885093917),(580,9187564043225575653527),(586,133051376934940),(588,1695774),(589,7140032177226189398194071995605024),(607,123709622419609),(610,6641620596288398672011),(636,139103053766856),(647,1135030266232520860),(648,12987016787981636993041),(681,1089998668676251814),(695,1121530462063894697),(698,9150670557827942711496),(701,5801308950768048777652101878333487),(709,102816082657450),(710,1292595219824762912),(711,911186135677808726171221499951),(712,7600923336362504347663),(715,117660697673881),(716,9298023808193931911324),(722,1085497268139327657),(724,85768014127131),(736,29319845736439717038383130),(737,1491031),(738,1080969475564880044),(747,9150688575525389566132),(749,15089576277628300705802),(772,842268248611438731),(783,9335151509361906786461),(784,213856219643910),(785,837765749099577482),(786,216055242899462),(789,8043492070650799079567),(790,1824007878944710662),(791,224851335921670),(792,224853617901608),(793,3449143),(794,3023169),(795,129666444747635917188628512),(796,3547451),(797,1292601819780579388),(798,16644980950),(801,3350797),(802,3481873),(803,76472675437228434505547921),(805,1094477525802123432),(806,3449113),(807,3547417),(808,6899884020518647644294),(810,981871590655615111),(811,3547421),(812,3023135),(816,3514655),(817,3547423),(819,3187015),(820,3186987),(821,846779546028261515),(822,9335174031210079281335),(823,218258695880776),(824,91583030719768197303885838),(825,3481903),(827,3547439),(828,9298276025712023183453),(829,8486213926217247629345),(830,1292586425543950368),(832,3547447),(833,3383611),(834,3416379),(843,3547457),(844,222656742391880),(845,126458467663959),(846,3579064710499651502097),(847,4464548965583463874585),(848,16711860377),(849,102266595106962),(850,224306009833544),(851,1441187618846146589),(854,3383631),(855,3481935),(859,34457559077345613054541842),(862,96723363809133160428855328),(864,36225682062139169238487847251502792840),(865,3383643),(866,2842911),(869,1085489020191482032),(878,36271648864101102147436584),(879,1085494518957662409),(880,2031830),(881,539798683541831705747122258066),(883,1753241),(884,9003105585495996219539),(885,1099011914909311159),(887,36272091640008665385730100),(888,869298093920878737),(889,9334894773395344654475),(890,3449209),(891,76473708761179823231574216),(892,133605831188693),(893,133605831123122),(894,3579082725450198679584),(895,3416445),(896,37783211944482009621430304),(898,29319698112943136232964110),(902,6936818045462236225706),(941,136349106462736),(956,123157516910679),(957,14832836817),(959,1080959577744744497),(963,981886983952621703),(990,8707655931444491026493),(1007,113261912186958),(1020,1982551),(1038,3383583),(1039,2629919),(1040,1445673074652561430),(1041,1445681871819456526),(1042,9150666047626010296409),(1043,157784281055264),(1044,10551974489564368805902),(1045,119311441690777),(1046,3383599),(1047,12986944725439260139551),(1048,2892063),(1049,29319698112917294823948302),(1050,100617260703894),(1051,9150666051479267909830),(1052,136353267761230),(1053,71334740879533037279838348),(1054,139101979648157),(1055,1441214007527989280),(1056,8855419025868775497821),(1057,1292559484488859662),(1058,96722109052197495596605472),(1060,15436791929),(1061,16644882646),(1062,10551947470165694996494),(1063,86441775180659589822799886),(1064,1884342),(1065,16644751542),(1066,16644882614),(1068,226503757791264),(1069,1094477525801844870),(1070,1441220604597854256),(1071,138555110105300),(1072,1364608281359892494),(1074,139104596893867),(1075,19647258443766438262210586),(1076,1044962122311065775),(1077,1139547611231568050),(1078,1445673074652528654),(1079,19647258394216945615552526),(1080,106114416181401),(1081,102816619585650),(1082,1445708812874612768),(1083,106114953085081),(1085,3514721),(1086,2892097),(1088,139101174472872),(1089,3121473),(1090,102814874558598),(1091,29319845736440270149648410),(1092,1292566082363932698),(1093,1761358),(1095,139103322218696),(1096,1139531664957218976),(1098,1040432131049119914),(1099,1445681871819423758),(1100,138555109851260),(1101,117660630564928),(1103,869298093920985248),(1104,1139516820342284448),(1105,1040432131183337622),(1106,1932097572630560800),(1107,103366643826827),(1108,213310893555784),(1109,9334921794992907550880),(1110,136353804664890),(1111,136353804435486),(1112,136351656951838),(1113,6936818045462169100422),(1114,1288116356994252814),(1115,1589806406616612896),(1118,136352328237120),(1119,136354475720800),(1120,792729752087707782),(1121,842273747645841542),(1122,19647258394225192422604814),(1123,1040432131049119886),(1124,1589814654229069838),(1127,9298280537558256320614),(1128,1139547611231748312),(1129,24181431293125797785845774),(1130,1085494517078286505),(1131,1085473625686253728),(1133,19647258389713345988182033),(1134,1044962120432017583),(1135,1040432130981970062),(1136,1134992872366907451),(1137,8929061886975671803965),(1138,2398292919958622093326),(1140,9150670557827942449320),(1142,7121285486199667310766),(1143,3481969),(1144,1135030266030686301),(1145,136351657074840),(1148,8929070911221921120426),(1149,6494024117452704669832),(1150,1135039612819210412),(1152,9298010295745513750670),(1153,12550840474),(1154,226503757889568),(1155,2398346977998832664602),(1156,12081045676),(1157,842272098110193806),(1158,842270998531358858),(1159,136355885326525),(1160,7708108003858232444792497196466208),(1161,19647258394225192691040270),(1163,9335174031209408135340),(1167,103915594293390),(1168,1139544860908855477),(1169,96768432914478),(1171,1080977166776803345),(1172,1139544860908855483),(1173,1080943079768596527),(1174,116008879734918),(1175,7084401006900703273116),(1176,136352328163480),(1177,9298280542513307254996),(1178,1139544862251253964),(1179,864791196027125912),(1180,9187577558973267247304),(1181,126455515504774),(1182,106115020226720),(1183,74960522106096258303393944),(1184,1094477526070509718),(1185,1094477526070542490),(1186,869297544030929050),(1188,846779546229530781),(1189,136905573990569),(1191,1292586425544015904),(1192,29319808829410534100279318),(1193,10551929440923711389721),(1194,1094498968359362743),(1195,106115154452655),(1196,8892375597952793968813),(1197,27506161805062804009533446),(1198,127007620407462),(1199,139104597278893),(1200,1441220604597633053),(1201,9187573055923462799573),(1202,138554371711148),(1203,10551947470165694996502),(1207,29319698112917294823981070),(1208,7121253957153112457373),(1209,10551803340134145040406),(1210,515043509127709532471063355532),(1212,29319698112917294823981078),(1213,13577312604388730871887),(1214,1085494518957400233),(1219,4612122915974116802589),(1220,106115557032093),(1221,9003105606939157643476),(1223,136904701657257),(1224,127008761110697),(1225,1040455772629557383),(1226,1121530463808970968),(1227,1139547611231781084),(1228,1855536378965262368),(1229,4462655053787590042416666524139660),(1230,12765561280205473407007),(1231,9298276039463033012434),(1232,134156727763125),(1233,131957301805227),(1235,1121528814205984976),(1236,10551893412126692425745),(1237,1504311682318065678),(1239,76171477315273469722001586),(1240,95669055742095),(1241,1085473625149415592),(1242,1032515441575152628765896966170),(1243,134156726722611),(1244,5030639290387257434695406313472150),(1245,9298280541963484373200),(1247,118209782145162),(1248,9187573055923462873301),(1249,136902151143596),(1250,16711688364),(1251,27808651527870649867649046),(1252,157784281153568),(1253,792729753094414482),(1255,106115154477228),(1256,10551929440373620023313),(1257,869293696008650897),(1259,9335174029560409325768),(1260,4169432579004432777248),(1261,12765709898993713274909),(1262,544757697290793403921059741836),(1263,139103053611165),(1264,86441553765684210439553055),(1265,132503232192657),(1266,1441205211435073561),(1267,1085473625686147217),(1268,1121523315976626377),(1270,1085495067505336465),(1271,1139544311555875029),(1272,37783396411922745173442592),(1273,1139516821147566234),(1274,29319845686869884500394006),(1275,102815881289882),(1276,846779546028187787),(1277,127008760471623),(1278,12684984487),(1279,1589806405744066577),(1281,8560329705972183711912),(1282,8929061901822569136274),(1283,9187564032779745624237),(1284,136903762043084),(1285,76171514204273961841959128),(1286,12684984488),(1287,1441220604597854240),(1288,11806479192865622065184),(1289,1139547609687875765),(1290,842273747780214938),(1291,1139540462862180509),(1292,136901480054956),(1294,5050916748228279694518374927654944),(1295,10551785325185745502233),(1296,1094478076094898330),(1297,1121529911972421813),(1298,53199119357155448965939336),(1299,5132066197314388150353245138157755),(1300,1139544862318100653),(1301,76473745663681218024734920),(1302,133056410730662),(1303,846779544618852499),(1304,179775788908616),(1305,8265136760399987286172),(1307,1288114707726852110),(1308,1139541010403442861),(1311,1121529913046376658),(1312,1121529913046393045),(1313,133605830336563),(1314,1121531013698519208),(1315,1044962120432017543),(1316,1044962121035997319),(1318,1044959922549473415),(1319,8965964399367460831366),(1320,139104932995265),(1321,6715367030839668039826),(1322,1139544858761240749),(1323,97318457401482),(1324,12765561280206010277917),(1325,1022413884181561479),(1327,309514329630138468605683433504),(1328,869290946491195534),(1329,9298276039463032750258),(1330,103916399558813),(1332,10552217703737335218207),(1333,123709890822301),(1334,1441187618846318624),(1335,1139543211641364653),(1336,29319808829438021958082586),(1337,792729752825897095),(1338,1085463729074946190),(1339,981904030141407378),(1340,1044962122311000233),(1341,869289846577012881),(1342,1094478076094660755),(1343,1121529913046163637),(1344,1040428282691272873),(1345,103366643761299),(1346,544755278406032920444406988938),(1347,10551947455322220896270),(1349,133606099534002),(1350,8966135548799832473746),(1351,130304208887976),(1352,1135009371148263485),(1353,1085495065357689003),(1354,8523413684433464967302),(1355,1040450824424702118),(1357,76473561110659443088392348),(1359,175934745837600),(1360,127008760782983),(1362,1121528813870399654),(1364,130304812941480),(1365,1859699),(1366,927828394320977935),(1367,34155733468823776722681870),(1368,8264843975289668640829),(1369,73146875099735434166681735),(1370,7600896314770914394139),(1371,12987070831177165439005),(1372,19647073926776208520060942),(1373,119861130215514),(1375,6973707026161670078602),(1376,869298644482162856),(1377,842272098110234792),(1378,846779546095444138),(1379,846779546095444141),(1380,824256600088977543),(1381,1135043461848514738),(1382,102816283992218),(1383,136352328212647),(1384,12550840490),(1385,11745444009),(1386,76473487157030168680571050),(1387,995413179554291858),(1390,1134992874514653275),(1392,100617394946201),(1393,9150287705671201398812),(1394,9150566928848098377817),(1395,39881627076877574323610770959315894412),(1396,810745251451174928),(1398,126456320155706),(1399,109411206029450),(1400,12953510060),(1401,1135026963334570077),(1402,98967926169768),(1403,12081045675),(1404,1139547611231781052),(1405,842272647798947978),(1406,1139544862250991788),(1407,869293695874416782),(1408,4612208486566060097565),(1409,788210208870621318),(1410,96768768532615),(1411,1085466478122492072),(1412,1139540462124204220),(1413,1139525618113028267),(1414,12987016787981905813536),(1415,837766299459616934),(1416,12483682473),(1418,1135039612752502985),(1420,1121528814205984944),(1422,842272647798948011),(1423,132505379938449),(1424,1085495615516033054),(1425,1139544860908757149),(1426,16108036313),(1427,9298140884736309698590),(1428,1121523315976298665),(1429,1860004240370647054),(1430,1121524415823773900),(1431,7121253956603356643485),(1432,1121502421832695965),(1434,1117015867252736089),(1435,1080981022584717456),(1436,7932924208295196156042),(1437,123155503587415),(1438,123159664853081),(1440,96768768655499),(1441,626464157735231702525732356240),(1442,128104850071694),(1443,12987016787981637378080),(1444,1139545409590984885),(1445,9298086833846011830353),(1447,1067455378080784550),(1448,16711606444),(1449,788225054022451334),(1450,792729752087707787),(1451,9150666051479267508390),(1452,100617059360870),(1453,139101174472887),(1454,8265069165717538734161),(1455,8043492070650799120522),(1456,8892267494516890919078),(1457,1049431082355728518),(1458,842259452384067718),(1459,9298276039463032807607),(1462,139104060137653),(1464,842273747646120104),(1465,6899906535768945041562),(1466,1094478076094898346),(1467,133606099296434),(1469,15680241428791619756111),(1470,842270998598623371),(1471,851276548451647627),(1472,139100906021032),(1473,76473708765660331235483821),(1475,9298239996914467348573),(1477,9298140877039728304144),(1478,846779546028318867),(1479,14429143118),(1481,981870484633411611),(1482,86446239585456102966550542),(1483,1884275),(1484,1139516821147631786),(1485,1139544861982597307),(1486,1491059),(1487,963870386419859479),(1488,16443080872),(1489,544755279439118145865691332752),(1490,136349643186265),(1492,711654509138894875),(1493,6862891406993494630427),(1494,1982646),(1496,1008885483583037465),(1497,136355683975258),(1499,2031731),(1500,279803768724178316658479456278),(1501,851276548451680422),(1502,11806425149670160719904),(1503,1441187618913247257),(1504,10588994098295986184221),(1505,2398288416358994722833),(1506,16711516313),(1507,1099011913835569335),(1509,1067480117562171565),(1512,98967926202513),(1513,1837537373954220104),(1515,1288112508703596570),(1516,15053002578592818323462),(1517,30830781564451929039388678),(1518,7895909093815544946774),(1520,7637789812264853913735),(1521,1751932692720738310),(1522,76171514199765414411894955),(1523,1085497267669303441),(1524,8966135553199758000274),(1526,9187573055923462873297),(1527,96768768655375),(1528,15200626076827052007456),(1532,12765583798204147130397),(1533,7084401006900703223964),(1534,1139547611231649980),(1536,1085489020795486384),(1537,14020088509750865256508),(1539,8458542304514273450104985848602655),(1540,1121528812594897041),(1541,16980476085),(1542,1794134),(1543,810744151335379086),(1544,871575681714698272472981307409),(1545,7600761188634916823101),(1547,136353266982990),(1548,113252852031503),(1549,1080977169931051089),(1550,113261374857231),(1552,134702188167317),(1553,130304678666394),(1554,710651031360953757292124667930),(1555,222853085496267777941774155791),(1556,1121528812326428817),(1557,85767947010076),(1558,1121528813870096557),(1559,932341341542989959),(1560,623997043955390235263103795302),(1561,842269349196734606),(1562,9187527987483609186358),(1564,1121523314097201318),(1565,995398333932773533),(1566,10551893420373096783894),(1567,86441406191725022686732313),(1568,824254950418817166),(1569,100617059377294),(1571,139104933027954),(1572,76473745663672971553325268),(1573,2031703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2075306,get4 s2075306 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2075306 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6219bcb8f0f85 0x1c5a1b8c20305d2 0xdc428d820305d2 0x22b428d879e86e3) (w 0xdc4209853102e6 0x30fc3a04173866e 0x198c23a85e3115e 0x2ab40d243718db2)) (q (w 0x1ccc101810105d2 0x1b643318371023e 0x178c1c78724872f 0x5cc1cb85310826) (w 0x3c183831100c6 0x5cc60b852904d6 0x5ce0318311060e 0x148424c82730fa9))) (q (q (w 0x18c18881730a3a 0x2cd428d8ae482e7 0x4d43b442738a52 0x4d619b857b0a36) (w 0x23c428d8bdd0fc5 0x14843ea43978a52 0x1b6433181350a3a 0x254a09ac3970a5a)) (q (w 0x3ca1ecc733156a 0x1cdc3cf87510202 0xdc408f83d90a3a 0x9cc09a86d90cc6) (w 0x3ce294826b001e 0x178c44c84f10eb9 0xf66296837188ea 0x9cc0b9813501e6)))) (q (q (q (w 0x14a4135800f00c6 0x19c3a240638622 0x100439581c903a2 0xc1c03181b1072a) (w 0x18e294826b001e 0x14c429684e71695 0x1c6428d871680cf 0x2e1a0b9c3370826)) (q (w 0x306c28e8b8b0a22 0xea21f2c5310a5a 0xc3403143a987b6 0x94c27382b880c7) (w 0xd0c4d983308573 0x11d424d852702c6 0xc1c29483e502e6 0x5ce298840b0622))) (q (q (w 0x5cc0428371072d 0x9ac00782730a5a 0xc4418380630a52 0x19e15c806682e7) (w 0x2b7427381470fa5 0x2d8c36041478a5a 0x96c13386551506 0x27b42d082031846)) (q (w 0x14bc41289d30816 0xe3c22a8add161a 0x5cc2668067028e 0x18c294826b001e) (w 0xb820a3c311060e 0x148459a852d00a6 0x3c18881470a3a 0x2eca0a3c52904d6))))) (q (q (q (q (w 0xd0c168863d0a36 0xae622c87d082e7 0x23a420589ab0aad 0x151c3ff43318b42) (w 0xcc460d8b57080a 0x9542a082750572 0x308c17e82d10476 0xc443568343068a)) (q (w 0x198c33b8203080e 0x51c36c83070d9a 0x212198caad00c6 0xcda042c331060e) (w 0x68404987330202 0x5cc0a187710346 0x198c294826b001e 0x18c0a386d90622))) (q (q (w 0xd0c168849482e7 0x68c54381430eba 0x1114227885e8663 0x1f4415c85df178e) (w 0x3ec31786bb087a 0x1ccc22a895113b6 0x21c046874d0fa6 0x9ac00783310126)) (q (w 0x149c3b884750a52 0x14a40428173099a 0xc4436686c30cc6 0x21603181470db2) (w 0x692043c1010e79 0xb4431e408d82ea 0x17043ed41738686 0x5cc0a1852911e2)))) (q (q (q (w 0x234040871f05d2 0x148424c82e10406 0xc1c18880850a3a 0x3c0a386d90cc6) (w 0xc34031852904d6 0x744154870a80c7 0xc34200872b0406 0x18c0d88395060e)) (q (w 0x18e294826b001e 0x3cc13983d90269 0x216294826b001e 0x6bc29384750095) (w 0x14b2042c085099a 0x80c1b988f101e6 0x87c025408d8a52 0x2cd4046898911e2))) (q (q (w 0x2624042404b8932 0x148402540858a52 0x9ac00780850a3a 0xc1c1888ac10a52) (w 0x26241cc404b80c6 0x14a4135800f0096 0x1044412404b80c6 0x14b4297845500c7)) (q (w 0x74439540858a52 0x6fc383408d8386 0x12a046c08d0e16 0x148c370404b861a) (w 0x1f52025c04b0622 0x178c40940f38d36 0x7243ac41358fba 0x17843e441478e7e)))))) (q (q (q (q (q (w 0x12c3dc41738fa2 0x11bc07a40038006 0x1efa025c18f032a 0x279a0bac5e3062a) (w 0xe14001418f83ce 0x7460108940835f 0x2e2c3f88ae51821 0x1fc2033c25300ce)) (q (w 0x14fc56540ef81de 0x1eb40ac87f0843f 0xae61f7850a84a7 0xba61b9806f032d) (w 0x1ffa198c1e714f5 0x200a1b8c80d0bc2 0x20341c7c5df0bc2 0x206c008875c87b3))) (q (q (w 0x24c55743e58f56 0x24c208883287fb 0xb1616288ec8803 0x1f12203c5e71001) (w 0x68404980b702b2 0x295457e443f834a 0x116e2b288fc88b3 0x1e7a237c1fd055e)) (q (w 0x165223ec7490296 0x1f6a24ac40513f6 0xc3c39e449b8bda 0x25cc4b387508947) (w 0x12b64308270894f 0x1f7224dc49b0ffd 0x1f7225cc73f093a 0x1d3a264c8010bda)))) (q (q (q (w 0x10a269c7550bda 0xf2e05e80c30796 0xb7226cc37311ad 0x58430442dd84d6) (w 0x13c616a86e889bf 0x2f0a279c1c111b5 0x6e400844fb8382 0x4160dd81048023)) (q (w 0x261a288c1b912a1 0x6e41254547839a 0x156e20984028497 0x1f2a1dec39f0779) (w 0x13a4384455d880a 0x53c538457b8e32 0x160e2f487da8afb 0x1fd22d6c6390669))) (q (q (w 0x4044b945c1835e 0x17d63fc87da8bb3 0xd8c5ba8af50729 0x85c5ab4609860e) (w 0x189e31d880e8c1b 0x82e101820b161d 0x19438d81110ed9 0x44649e820280cb)) (q (w 0x18a6186877d054a 0x80a31dc4e70a59 0x255c4b8463f84ae 0x227a320c307061a) (w 0x2d0455f464986e6 0x194e4ab8217072a 0x298a332c1b30ea5 0xb16168853f058a))))) (q (q (q (q (w 0x1fea33bcae30ea5 0x26dc52c43e587ca 0x1a2634186c3066a 0xcd2275c4eb1369) (w 0x1df20a4c3530292 0x13443f4468b8b82 0x1a6e3318a688d27 0x1fea355cb150745)) (q (w 0x1312358c7f30bc2 0xc3430444c5853a 0x87e17e821e8c13 0x1ae613e82590795) (w 0xc7e17c831f0ec9 0x61e06281870181 0x250235fc5e10f6d 0x11b42dd46c19276))) (q (q (w 0x16c11582028dab 0x2dd41a4836706d6 0x244a115c2d10492 0xd241a1823b0696) (w 0x1ba646183428daf 0x1d92381c2d117d1 0x111c2dd43e987d2 0x7340e287448e2f)) (q (w 0x7143dc41cd87d2 0x73238dc77107d3 0xd3c34f472396ca 0x7d60fa81408ebf) (w 0x27c237bc6f70745 0x1ee23c6c4e706a2 0xd443d24793871a 0x1ea60fb8ba28f3b)))) (q (q (q (w 0x1f3e07080e30b79 0x1c8e0e681610e45 0x1f563428351180d 0x5023ebc6950711) (w 0x2bec19647d985ce 0x6f43b847e39262 0xb4c22585bc8fdb 0xe240bc87109003)) (q (w 0x20fc145889682f3 0x1d340a4879a9007 0x3fc39e41498ece 0x206612f80789023) (w 0x211e4a589370b71 0x215e0a082ed01ed 0xe3434686c30d25 0x1e042f787a28d27))) (q (q (w 0x1dc44e48b9490c3 0x1f2a431c7a511c2 0x1a3440e87e913c2 0xd4c3ab48798716) (w 0x2236470838890ff 0x224e5ca881d0d1a 0x1c2244bcaad0ef9 0x1df2384c1c1036e)) (q (w 0x227603e809314c2 0x1b1444fc15909a1 0x17bc3db48b992ce 0x104c52f48bb8f06) (w 0x232e3fa87b90e3e 0x23363c485ef0fcd 0x1db246bc3bd0571 0x23604687391762))))))) (q (q (q (q (q (q (w 0x1fd246cc45d0fe9 0x7143d943e987d2 0x239e1f4877091b7 0x1daa475c2370405) (w 0x6dc3a848db91b6 0x6cc3b248ed8ed6 0x1d5a0d9c74b0e62 0x6cc47ac771036e)) (q (w 0x23de0de87288367 0x1ee447fc1d30e79 0x1a5c50787b89227 0x14a4473852d0db2) (w 0x246619889c2922b 0x21e248dc0831051 0x1ee438f83510512 0x3fc41048798ee2))) (q (q (w 0x5bc4da491d977e 0xe741cf850a82df 0x24de2e58994924b 0x1f4243cc1d510f1) (w 0x1c9249dc7c713e2 0x1f544f8865b1352 0x5641a8893b117e 0x7543b888bd0586)) (q (w 0x2c843ea87f4927b 0x22ec4a3ca110d1e 0x168414188cd03aa 0x14fc37c850b07ea) (w 0x1384215893d1376 0xd4449d48bb91ae 0x2d8414188ca927b 0x138410b89bb127a)))) (q (q (q (w 0x80a465c1d5065e 0x8cc14d893d8616 0x142c1fa85a10aea 0x2494465853f0df2) (w 0x21e43be88d70856 0x244243cc7b91176 0x1b6436786970dfe 0x1c641a884130a5e)) (q (w 0x21e45c787e50f66 0x148c27088d703aa 0x27c440648798a2a 0x13844dd88bf1177) (w 0x18dc34348cb86a2 0x1dc415e8159066a 0x118423689630b76 0x232c20583ef0a16))) (q (q (w 0x251a31bc35109c2 0xfd421585a10506 0x14fc37c850b07de 0x1e343ba46378c6e) (w 0x1f5432d478d8eda 0x1e3449d89e10fea 0x85c5b0478d86a2 0x26ec3c6877d054e)) (q (w 0x1242465c32f09c2 0xbfc13f8b4115de 0xb4c3be82a7042e 0x11b44b185bb0f1a) (w 0x232c1f7850b08c2 0x1e36291851509c2 0x15d415882ad1279 0x142c1f783f50b42))))) (q (q (q (q (w 0x18dc3c6853f0df2 0x21e428a8523124a 0x2a231bc7b90fd2 0x18de28a863707d2) (w 0x1a34347868302dd 0x104c33e89a882df 0x1b2e1f786ca8f1b 0xae64dd89630571)) (q (w 0x2bc41de80b309b1 0x1b2c5b0827f0a16 0x6bc3be82a5042e 0x1f442f2878510f3) (w 0x232e19787f50a1e 0x63e4c4818f0e1d 0xacc19881e70221 0x21e40c741118e4a))) (q (q (w 0x232c3c681110bca 0x143c19784e10fea 0x18a243cc46f02b2 0x13642f2818f035e) (w 0x6c43fa81c30222 0x446287846f10f2 0x142c1f783f50ae9 0x2494088853f0df2)) (q (w 0x1b2c159871e8223 0x13843fa87cb0f1a 0x21c4046418f82b2 0x1b2c15782ab0566) (w 0x63c29f86f90a16 0xae429f86f90a16 0x148c28a80a90222 0x44640787e90c6e)))) (q (q (q (w 0x182a0c7c3510f71 0x1efa157c3351486 0x1b3c16f45758d7e 0x1dc43ea81c513e2) (w 0xd443e585230fea 0x14543f487b909c2 0x227c3b842df8222 0x18de3c6871e8c53)) (q (w 0x1ffc32981b103ce 0x6bc2f081590efa 0x40c3fa880d0ee2 0x145428787cb0a46) (w 0x1fa416f832f09c2 0x194e22582d685bf 0xe221c3c28b070d 0x1dc40ac81c502de))) (q (q (w 0x63c29187f50f72 0x1a8a0b7c4e10a2a 0xb3432d418f81ba 0xfbc1fb82388d47) (w 0x18042a485b68473 0x21c620887f48d7f 0x10440df80ff11b1 0x20243fa873d0f1e)) (q (w 0x21e619187cb0ee2 0x232e0df80ff1771 0x44428a831110f1 0x44629182df02de) (w 0x16dc2dc831b0ca5 0x4443f4416f8622 0x6dc47b4111901e 0x194e48a87f485bf)))))) (q (q (q (q (q (w 0x246243cc69713c9 0x232c3b848d98636 0x23de404873d0f1e 0x24463e284110fd5) (w 0x148c24984e10ca5 0x21da48ac1110a66 0x24540f183190c92 0x249428784cb001e)) (q (w 0x21de08884670a66 0x1c7a2fcc5f90b6d 0x1dc40ac869d11b2 0x1f2c28787e90fea) (w 0x21dc27084930ca6 0x203c08885330a46 0x194e2f787968223 0x1fd243bc9130fe9))) (q (q (w 0x1d7c39e41cd839a 0xdc23afc757101a 0x2fbc5ca48d98756 0x1f5c10186610536) (w 0x3c18482170626 0x20e41a7869f0e66 0x1ebc3e8874d0ece 0x2c2a489c5150a46)) (q (w 0x2d8413d8203085e 0xc2410b82a70626 0xd3c34f873d001e 0xcbc3ab880d0e3e) (w 0x148c5d4878d0a2a 0x2466153827e922b 0x1dc408189150f71 0x44427087f51226)))) (q (q (q (w 0x1862489c5230a2a 0x16c45e588651776 0x85c3068203060a 0x3c18481130626) (w 0x1d7c3dc460d8a2a 0x244c3fa81030c1a 0xdc428a811109c2 0x10be153842e8ebf)) (q (w 0x10f436c869b0921 0x1a6e0ac88870a5a 0x3c306856311b9 0x277c1d5869b08aa) (w 0x1f1c3b381731072 0x221e291851509c2 0x1a6c46e800f1749 0x40c28a83ab0ac6))) (q (q (w 0x14543fa84e10152 0x1144067895a8ac7 0x213444f899d011e 0x104433186c313ea) (w 0x21441286d90d9a 0x56434d81030c1a 0xed41d585630152 0x221c3fa84e113be)) (q (w 0x4443af83710a2a 0x1834217800e8ac7 0x17840de87f30e72 0x22fc3da876d13be) (w 0x148c0e681d50ff6 0x183408147fb8a2a 0x10be28a800f085e 0x10bc1a681c50ae9))))) (q (q (q (q (w 0x7343fd831f13be 0x1454088856303aa 0x28ca0e2c7e90a46 0x10443b9442f873a) (w 0x16b436c45638ece 0x27d4031869a8aeb 0x14a407c848f0226 0x2d744ec406382b2)) (q (w 0x24122d6c7b50fee 0x1d4c5d4834f0d12 0x1a6e0e687e50f6a 0x1fee246818f10d5) (w 0x974432827b001d 0x2a6c175837d064e 0x152c2a4849108c2 0x1242412c51501ca))) (q (q (w 0x18a43d946bf8d7e 0x1b3434b86c30712 0x8e460d852f0db2 0x2a6c1a5837d04ba) (w 0x1afc21e84610a1a 0x2094185831703e6 0x180427085610d36 0xcbc3fd85c71296)) (q (w 0x8e62918515039a 0xb8c101825d0d95 0x27bc2dc850d1536 0x10bc11c853f1272) (w 0x8e628a85c71296 0xc7c41f86350b1d 0x1df43fa80031012 0x186422c827b0af2)))) (q (q (q (w 0x80c18b837b10ca 0x16e407282fd05c6 0x277c2b585670a7e 0x15644a5832f0472) (w 0x4440e285c70c02 0x232072c5230a2a 0x2140e2c1b10de2 0x10e45848b608473)) (q (w 0xc3410b88810406 0x1b2c28686f90a7e 0x145421782a5060e 0x1454088832f0d16) (w 0x18d65d483348b1f 0x198c10b889d1729 0xac10b83b28d37 0x1f4248829d04fe))) (q (q (w 0x1dc42538b9501f2 0x198c36184d1087a 0x1fd404286d90d9a 0x148c5d4819f038a) (w 0x1a243ab419f8a2a 0x1fd41cc80850d9a 0x10bc0cf834b0c26 0x138428a85231752)) (q (w 0x1f9c34d8718833f 0x2e4c2f0869d0db2 0x1dac1398399010a 0x67c3e287ef0fca) (w 0x145429184e1061e 0x1df400187f4810b 0x14541c28085033f 0x40c07281110b1e)))))))) (q (q (q (q (q (q (q (w 0xc1c0488202810b 0x1702048c30d054a 0x40c048877d0a2a 0x24608880e5010a) (w 0x1dc403188d90921 0x1b0c314843d13be 0x221c3fa82390d9a 0xc3c29184e1038a)) (q (w 0x2141bb85150206 0x67c088809101ca 0x145408180e5070a 0x67e0f386f080c7) (w 0x189435485e1074d 0x10140aa815101fa 0x1c6404189a9034a 0x1b340cf86630d5a))) (q (q (w 0x6fc1da877d0db2 0x277c0d784110a56 0x1fac3b582730e6e 0x18c3e287ef0fca) (w 0x2141bb830f0122 0x11d428a85230206 0x18e08880e509c2 0xe8c23087fb0921)) (q (w 0x14fc1fa85670a92 0x252c0b7888115f2 0x39403185c70c02 0x223a031c111065e) (w 0xd543d740858966 0x18c04287f48123 0xf8c3be40858222 0x5cc0e988dd0a5a)))) (q (q (q (w 0x3963d787cd0e66 0xb0a0a8c8dd06e1 0x110c3f3877d11ba 0x7343af41558bc2) (w 0x1fa429180630a66 0x3004141879282df 0x5443be41af8ef6 0x3943b889e102a3)) (q (w 0x1a5c1e681af0206 0xc7c29686d90cc6 0x142441587f50926 0x14cc291816f13be) (w 0x13840888063090e 0x30040aa87ea81cb 0x1b6434b838d0506 0x1ecc3f288db0a5a))) (q (q (w 0xf3407287c50fde 0x148c3bd816f13be 0x44427084870a66 0x40a072c0630926) (w 0x119c21784cb061e 0x21429480e500c6 0x40c001815082ab 0x5544ef83cd0782)) (q (w 0x444072838500c6 0x12d43fa4085810a 0x24420882d881cb 0x1342048c52d0a56) (w 0x18e45d48635136e 0x54636686c30db2 0x54429f89a70121 0x124c24185230b6e))))) (q (q (q (q (w 0x14341fa83ef0976 0x119c54d834b01ca 0x18c04284b50b8e 0x1a22048c4e10222) (w 0x5463668757029e 0x14b42958411028d 0x24452881510f96 0x12ec24984e101ca)) (q (w 0x171c2338a9b0696 0x18c04284b50222 0x14b443c86d88123 0xd2c24984e10f66) (w 0x4442e384671536 0x12ec39b87510392 0x21425a80910fca 0xdd44e1409180c6))) (q (q (w 0x2a6c0488a5100f6 0x171c03184b508ce 0x4444ef8111010a 0x18e0318085096e) (w 0x1ee42a885f0dd5 0x1ee2042cc130fa5 0x1454287409191ea 0x44611d84ac81cb)) (q (w 0x21520a8c0630f49 0x276c3b84155858a 0x140c355416f8eae 0x26ec26541af89fe) (w 0x2b0a11cc92508ce 0x30ec1a282c58596 0xb663d2817d0312 0xd5646b842b0aca)))) (q (q (q (w 0xb641e6c1fd08b5 0xb660d78355054e 0xb621f1c9f9149d 0x80a16cc0e500c6) (w 0x3c0fb445b91aa 0x12b629180e5035e 0x68c0fd80fd0c59 0x1a5c331838d087e)) (q (w 0x77c1ab852d0db2 0x1e8439787ab13e2 0x2de3cc8763016e 0x9c441c80931641) (w 0xe34215868d105a 0x2ee0d882830176 0x1b2c1d184610da9 0x2ee1a3823b0176))) (q (q (w 0x30f440e8999117d 0xb407c88391162 0x102c05c80b30a96 0x216c2d0859f075e) (w 0x80c37c84df1846 0x278c36583cd0746 0x138445e80bb0596 0x6bc0be81890362)) (q (w 0x78405b8a210efa 0x6c403184e1095a 0xae4492817d0312 0x148c3be80e5035e) (w 0x288416140b385b2 0x18c15c80b30f3e 0x3940d7817d0312 0x21ec29688be8167)))))) (q (q (q (q (q (w 0xa240eb40b78cea 0x2dc1a2823b04e2 0x13843d28a21117a 0x2ab43be89bb0926) (w 0x8e40f082d90efa 0x2cc233850b07de 0x5f40c481b100c6 0x203c29180e5035e)) (q (w 0xd1416283428167 0x24c4124858a816f 0xc1408a81130016 0x40c1688217044e) (w 0x235c4dd81510173 0x29ca05dc0e5035e 0x112c2dd41d78432 0x2a045a0833b0016))) (q (q (w 0xd944878203041a 0x2c6444283e306d2 0x22141f1836912ca 0x54405d82a703ae) (w 0x50c08840bb81ca 0xa241a586d716ea 0x2ab43b387151276 0x27c4392411185a2)) (q (w 0x288436b834b0512 0x4443b886370286 0x1ee440782d1155a 0x148c3be87f50206) (w 0x1e940d788d71376 0x2ec072806309c2 0x77e42d890c8223 0x9c610d81191281)))) (q (q (q (w 0x2dd4510806116c9 0xac411a80bc854f 0xda41a482031362 0xa9c0c18365031a) (w 0x39408182d104e2 0x54408880bb0166 0x142c1f782388167 0x2ee15c84670976)) (q (w 0x2ce07281af0166 0x1c6a088c1af0fe9 0x39405981110a46 0x18c03d87a48167) (w 0x1ee059853f0df2 0x10aa088c0b310a1 0xfbc08886eb0bf6 0x1ec0a885150a16))) (q (q (w 0x1ee059853f0df2 0x80c19883550c91 0x16ec29f82e308de 0x142c230846d0df2) (w 0x18c15285150d96 0x44632583ec8167 0x13640be8a2111e5 0x11bc0d7800f0222)) (q (w 0x2cc0a8815506c2 0x2ea059c0e500f6 0x3940598851035e 0x1ee03d80b30622) (w 0x2ce4fc8b6507c5 0xe0205cc0b90f49 0x1fd43dc831f0886 0x1df400785230f96))))) (q (q (q (q (w 0x44624689408177 0x80c0aacbc70422 0xa9c1b28369121e 0x2e427080bb04e2) (w 0x39403d87a50a2a 0x2b0c14040b980c6 0x12442aa80210ad2 0x2a05dc3af0432)) (q (w 0x2b4c247824901ce 0x15a44a585550b62 0x62c1b48203041a 0x288c05d80b30306) (w 0x202443b8b0c8177 0xc7436687cb0fea 0x90c26882030d86 0x29941a183410286))) (q (q (w 0x10f42da85af1296 0x2ee28a84e10176 0x7542d686370ee1 0x9a414c81430506) (w 0x15a410180b70486 0x2cc10c8a4d0ab2 0x62e1068c3881cf 0x80c1b480e70f95)) (q (w 0xfd41fb8a230316 0x2ec5048483090e 0x138428a87a50a46 0xebc10c85568177) (w 0xda4594820281cf 0x2ec53f80e70166 0x2e403d80630f4a 0x21d441f40bb81ca)))) (q (q (q (w 0x1ebc3e6873303a6 0x9b43dc418d8f8e 0x1fd429686d90d2e 0x2c0b0804b0362) (w 0x81c20241af8926 0xa9647b87f48473 0x198c45a418d831a 0x2fc36381d5155a)) (q (w 0x13840a1817d09a2 0x252c10083268573 0x1640d786be858b 0x46c16585b50b62) (w 0x29f41a183450016 0xc9a02cc2a7110a 0x124401385550ad2 0x1e9413883af1446))) (q (q (w 0xfb20d7c00f00c6 0x6bc2da85af058a 0x18c3d28271001e 0x6bc249818c835f) (w 0x3c3be805904e2 0x145405d87a50a46 0x18c03d80e50172 0x1b5c3dc405989c2)) (q (w 0x23ec18f82dd155a 0x8d43fa890d0692 0x3c4a585b10b8a 0x18c3d2877d0a46) (w 0x121c1168554831b 0x15a40c48183031a 0x1641b483650406 0x1ec07285150f4a))))))) (q (q (q (q (q (q (w 0x16605d80b900c6 0xe320c4c271054d 0x22dc3dc418d8d2e 0x137c10141af8a5e) (w 0xb6644281de858b 0x16cc15cc2b91219 0x9c00e8491087a 0x9c45508557108e)) (q (w 0xb643be87a5075e 0x148c007898f058a 0x1e9453f83f707de 0x3fc61e43478a2a) (w 0xd263c887730e7e 0x120c24385f90a9d 0x16437c850b068e 0x18c05c85150176))) (q (q (w 0x21ec586405981ca 0x16602c87e88173 0x1e941b082a70205 0x2ee072805900c6) (w 0x18c3d282710205 0x5f459840bb8176 0xd1e1b08321016e 0xc8c27082a50f95)) (q (w 0x624152c5230efa 0x14543d28361068e 0x39403180590176 0x2d9c42a405980f6) (w 0x18c02c853f0f4a 0x62602c88508177 0x19421a3c653100d 0xb4411382a70306)))) (q (q (q (w 0x7401182b88307 0x12343608941000a 0x255421e81830efa 0x62416885231002) (w 0xfbc03180e50f4a 0x1be428a850b07ee 0xe520c1c0590a7e 0xa7405b818982fa)) (q (w 0xa9214ec3610642 0x14540c1829d0622 0x39403187a514fe 0x2ec02c853f00f6) (w 0x11b45e340598fd2 0x74c221406388c2 0x288c4a5832680f7 0x239205dc46108da))) (q (q (w 0x216a072c083052a 0x1b8c5cc41839682 0x112c2d9829d86c6 0x2ee23380ba854b) (w 0xb740e58c1b035d 0x15b42d241af8fea 0x31c0d742b98406 0x7cc3be85c5046a)) (q (w 0x121c2db853f0316 0x80c15c894b0906 0xd9c1b583ef07ee 0x2a6c286834b0c2a) (w 0x148c2e384e10176 0x98456240bb8a2a 0x80c1b5824315f2 0x12ec18e800f1296))))) (q (q (q (q (w 0x171c0a885150176 0x46a05dc0590206 0x118435f85230caa 0x14542178a9b1272) (w 0xc8c54789f31506 0xfd4504894b0636 0x2ec52883631736 0x16408185c702a2)) (q (w 0x211c562800e8177 0x15ac22c89a30a7e 0xdb450486010ace 0x277c28485050b8e) (w 0x11640c489f28237 0x15ac08d831b151e 0x277c504856f0c02 0x141c282836d144e))) (q (q (w 0x40c2e380bb0a12 0x2dd205dc05902a2 0x80a030ca2100c2 0xcb208dc29b1816) (w 0x159408d800f16da 0x18c36586f70b3a 0x46e1fa83ef0a2a 0x85c11589bf1281)) (q (w 0x1bcc30981548313 0x5aa0aac2d1114e 0x5540ef89b9022a 0x9c4306818916da) (w 0x145428683f50a46 0x1840b5415580c6 0x2004375890f1442 0x143408d81550a7e)))) (q (q (q (w 0x16428a8523085e 0x46e05d815100c6 0x89c126800f1261 0xdb41538b7500c2) (w 0x544168811b0a0a 0x124208dc0bb00b2 0xc3c29f854d0996 0xa9408a8801059e)) (q (w 0xb4454d842f053a 0x1822031c36300c6 0x145429180631876 0x54416880590236) (w 0xdac5a840638176 0x112c138800b00c2 0x19b429f85c7178e 0x16405d806302a2))) (q (q (w 0x18e59c830480b3 0x80a05dc3e50ee9 0x2dfc335411595a2 0x54633181a08237) (w 0x80a0aaca451315 0x17244a54189926e 0x77e3ef87c2835f 0x88a113c5f10e59)) (q (w 0x259c5d542238046 0x20c0d2422b8342 0x26541778462853b 0x129425486a4854b) (w 0xb3e2a0898e8573 0xbea1aac2ef064d 0x6841ab826f01a2 0x1a045df8a0f071a)))))) (q (q (q (q (q (w 0x34607f86970cc6 0x2134137c81f141d 0x30403881f286af 0x114423b86b683e7) (w 0xe06049840486c3 0xf8e20684e50a5d 0x6921f2c0fb0c5d 0x472040c0811086)) (q (w 0x31208ec0050012 0x17444ca41f383e6 0x269c13083c487df 0x4ac06581a087ef) (w 0x245aa40cb81f6 0x114612c824c8857 0x116620888c90a61 0x118e0f784bf0a79))) (q (q (w 0x247a233c2ef1215 0x254619446d813e 0x17e02f83dc88df 0x27f2256c2170aad) (w 0x25044a18a2104ae 0xe00187b48967 0x174c25ac2eb0c35 0x97413180c6896f)) (q (w 0x132e36284d4897f 0x29d226ac5150fb5 0x18fa26cc29b1526 0x23e226fc2eb1296) (w 0x6f461f44ff95a2 0x141e041871e8a07 0xb3a284c581142d 0x1df2167c56d11a2)))) (q (q (q (w 0x8ac3cf450b9622 0xa6c56344a7894e 0x143e0de891c8a1b 0x2762295c5170f95) (w 0x57c5f4456b8516 0x15be0de89528adb 0x1fa22c7c47f0341 0xbf41e145a58a26)) (q (w 0xf0e2a0851505ee 0x161428a89d70c79 0x18822d6c36b0c3a 0xb942dd45c182a6) (w 0x52c50f42e585e2 0x154e1d2855285e3 0x288a2b2c5650b45 0x24c20e45c5925a))) (q (q (w 0xd7c14b8ac4883b 0xd5430045d18486 0x1436616850c86ab 0xa2c41f80931045) (w 0x9f4111827a8ba7 0x98457c84fe8447 0x2c7456844ff84aa 0x2dc56b85ba8bf3)) (q (w 0x2de09081ff0596 0x118426d80e30899 0x182642287b289b7 0x1a9a306caf70729) (w 0x20841c44613836e 0x189647687b28c2b 0x18a63ab81b70f71 0x18263cf86250c11))))) (q (q (q (q (w 0x18963f581590f4d 0xbc217cc2f90f69 0xd7c386462d9782 0x1e231ac2970486) (w 0x36c517463780aa 0x54607f815081b7 0x2c62315c0e10c55 0x29bc2d6463f95ea)) (q (w 0xbe60de82f88b5b 0x192e18f87390eda 0xb44461811905ed 0xe2c4418c028233) (w 0xb4451681188717 0x46646180290606 0x302328c28b0f71 0x11ac07a445188a2))) (q (q (w 0x19ae28a85f48ca7 0xe2a336cb270ed9 0x1f1c3d787c50516 0x1ed21c5c7cd0fa6) (w 0x2f40ea46819562 0xd643fa46898362 0x1403683ca8d37 0x1ec428a800280db)) (q (w 0xc1c31a82028797 0x16231ac68b061a 0x22ba02cc51b0a42 0x228407c81ab034a) (w 0x15442d882031146 0x2bfc2fb807d0ab2 0x1b4410b86630dea 0x16fc29688490db2)))) (q (q (q (w 0x6ac0d888aa8357 0x175c1878059166a 0x186430e84e11816 0x135c4c541ab861a) (w 0x6aa2fbc6f90b6e 0x3d417441ab96b6 0xe3c2dc86fb0c1e 0x14fc10080090856)) (q (w 0x96c13e81ad03e2 0x212a174c8a1052e 0x6b4174809f0a42 0x228414b825b04fa) (w 0x2124400838e85d3 0xba404a800b0a7e 0xc3c17e821504fa 0xa5c21c8bcb04b6))) (q (q (w 0x6ae40681ab15e2 0x1dd43f7810112cd 0x2ada174c5250a3a 0x1d0413985d91062) (w 0x1dd40dc851b0fc2 0x10ae18787ef0a3e 0x104c04181011065 0x78c392874104e6)) (q (w 0x1d7432081b103ce 0x1dd43e887e10856 0x1fbc28f851d0a36 0x2cd44a782e88857) (w 0x1e343e885210fc2 0x1c943a0877502b2 0x6c40f381e303b2 0x1eac21584e70c82))))))))) (q (q (q (q (q (q (q (q (w 0x7660d5881b0c6a 0x34c22985ab0581 0xd4c273857d0e02 0x26d436783e28583) (w 0x34c242881706c2 0xaf40a7835309ce 0xc3c093874081a7 0x22e4363865702ee)) (q (w 0x1f42093c14f17f2 0x2cd4254852101a6 0x2ec093830f0e82 0x206c1a984e70eea) (w 0x2ee31a87ab0eba 0x2ec291830f1669 0x2adc16085748177 0x206c1a982f50176))) (q (q (w 0x18d43d5875d029e 0x72418787408177 0x10ac0ec875d0176 0x6ac31a87ab1036) (w 0x26c48086f08177 0x6c418781cb0732 0x26c1838b2e8137 0x34e3be81b1061a)) (q (w 0x87a093c6350f49 0x53e1008aff042e 0x95c13d82171095 0x5de2918297072a) (w 0x5dc0d6814f0c79 0xe3a0bbc1ab0a46 0x2ec57f8217029e 0x128a0e4c2010356)))) (q (q (q (w 0x2074366852d0956 0x2ec0e4807d109a 0x22620e5c1770ee2 0x207436680670a42) (w 0x23c4077833103c6 0x6ac31a81cb09ce 0x72403e84cd02ee 0x201c612884c81df)) (q (w 0x85c17e880b0ede 0x95c13d85df0bc2 0xe545798ba90696 0x72403e80ef0c92) (w 0x2bc414b812702ee 0x2ec0d584cd01a6 0x2122069c6350efa 0x1242076c5e101da))) (q (q (w 0xebc07a846508d6 0xb4c0a1800b032e 0x18c5ca81a3031e 0x3034170876b00b2) (w 0x96412b8b410402 0x3be0d6821704f6 0x198c0778c0d0f3d 0x1f40d8852d0db2)) (q (w 0x9ec1398257072a 0x3b410b830f029e 0xa5c2ef85e31016 0x6c4324809a81df) (w 0x6ac07780ba8137 0x168460d40ef8c6a 0x148417041278816 0x194c0cb414f8a3a))))) (q (q (q (q (w 0x1c17087870922 0xcc327812e82ef 0x65c45486d901d2 0x104c0a18be30a62) (w 0x4a427784ed0d3a 0x22bc45688990e6a 0xc142da81770a36 0x345828aa1004a)) (q (w 0xcc40a78337013e 0x177c2f1880b072e 0xc3c1ca8273035a 0x2d0413d825704b2) (w 0xa5c100821715fe 0x3bc07684e10136 0x9ac06986350356 0x104440a400d8176))) (q (q (w 0x182c29780338fa6 0x1fd4188800c8137 0x363458307139e 0x276a05dc6510b29) (w 0x1b0c40e814b0b1e 0x1af2069c68d0ee2 0x2a3c31f40e98c06 0x18432a85c5062a)) (q (w 0xd443a48a2116ea 0x3a607483890696 0xb4451082eb0705 0x20744a984a70286) (w 0x1d7408080e90d1a 0x1d1c394874b0e8a 0x17c423a81b309a6 0x180c26685e30ff2)))) (q (q (q (w 0x34c4b087b881d3 0x20fc0d0877281a7 0x20fa076c6970cc6 0x3e440487711042) (w 0x2c64005821b1282 0x90c5478af50efa 0x1845ba814302be 0x7f410083691442)) (q (w 0x2df45af40ef8ff2 0x20745eb412f9146 0x1df418b80e8829f 0x13340778383025e) (w 0x8043dc80d30c06 0x15b2074c7f905a2 0x134c1b48a210a7e 0x3be3fc82d108ea))) (q (q (w 0x86c196810f1281 0x3a43ae8369054e 0x34c26685e301de 0x3a60fe82010ff2) (w 0x30244b184c1064d 0x170a077c1fd0402 0x2fb41fb40e981d2 0x5de20a840482bf)) (q (w 0x1a340a1881d12a5 0xe343ba89030e82 0x2d4448583090506 0x6ae29f821704fe) (w 0x1bec42f831502a9 0x6aa0aac2d10dd6 0x84450641ab8bc6 0xbac570811c835b)))))) (q (q (q (q (q (w 0x11d448681ad1282 0x4763fc82d107da 0x3e41c488210ee9 0x6b40e4c94116a2) (w 0x14fc1a5811d0286 0x178c03e81ab07da 0x1d7208ec7f905a2 0x17b45a8880502b6)) (q (w 0x2c14126415b8bc6 0x1845ba88850506 0xd2c3ba875d11ca 0x25040e48b5101f2) (w 0x4742f1814302b6 0x11d43fc860302aa 0xe24436877482b7 0x27dc4a08b5101f2))) (q (q (w 0x4740ad8a210696 0x11d407485c302aa 0x180c26685e30ff2 0x3a63d287b901a6) (w 0x11d442583110191 0x5641378952823b 0x55418b873a82ab 0x1edc23a80c91096)) (q (w 0x17b43b785ed023a 0x9f412189c4823b 0x3cc08e880682ab 0xa44a0411d8bda) (w 0x8c0e840298056 0x1dc438487b88057 0x1d14275877682b7 0x1a3c40e81a30ed6)))) (q (q (q (w 0x13ac32d41ab8d1a 0x1d2c3d987c10346 0x6ae0d583890eca 0x1d920d6c31506e1) (w 0x3b633180ed0342 0x20220e4c20115a9 0x2b1c3be41cb961a 0x766338827483a3)) (q (w 0x159c27c421f8126 0x9b6136877c84d7 0x16da139c83f0ef9 0x49417c42c18b8e) (w 0xbe602c85f685d3 0x1b2183c1bd1571 0x66c21f406d83fa 0xc3e0e1878c861b))) (q (q (w 0x13fa19bc2010bf1 0x7f435c436184ba 0x3460de80d0871f 0xe3a072c1c101c9) (w 0x94618438f8532 0x75c393827f052a 0xe5e2a182830432 0xe8c30d83f515f1)) (q (w 0x171c2b485671702 0x10565c0861a87eb 0x502215c28317dd 0x1cf221fc0731056) (w 0x1a1419a4453860e 0x121628a86e088d7 0x247c1ca400d801a 0x145431e44a3852e))))) (q (q (q (q (w 0x13ae57c87f88983 0x1b2006c3110019 0x474576431180b6 0x7dc542411d8fb6) (w 0x203c34d82ae89db 0x68c32d86850dfe 0x2ab43f4877102b2 0x4c10442af83aa)) (q (w 0x68c31280cd1006 0xc12009c81d061a 0x8264c8822d0b62 0x11d41e5852310c5) (w 0xf2a27fc51b001a 0x76c00684750fae 0x146c3d28b950cc2 0xf2c28a8523039a))) (q (q (w 0x1df43b8800d08ea 0x19dc5a341db8a46 0x2ff43ac87530e9a 0x14843eb834b069e) (w 0x3429181cd00b2 0x1b343dc888d0a2a 0x2e5440e86610d1a 0x148c0e687710f4a)) (q (w 0xd3e28d8515001a 0xb7e16f88930f49 0xd4c15f86ef0c15 0x103425584a50022) (w 0x1f1439b87510f12 0x21fc16640118776 0x203c297852d0022 0x20743fa86ff0d9a)))) (q (q (q (w 0x1ee45ca800d0cb6 0x1ce2008c8f10b4e 0x1e9215fc3990cca 0xb7c1a9c2bf0022) (w 0x20443c742df8ee2 0xa8c0aa43998a22 0x129c38c877d0f66 0x24c044808f01a2)) (q (w 0x20a407f891b00fa 0x198c1cc87370f12 0x1ee2068c52d0db2 0x169c068800d0a8e) (w 0x145405482bf0a36 0xb9410140d18a46 0x1df4620843d04ca 0x1c7c268899717fa))) (q (q (w 0x203c03e80930106 0x1b643318a870296 0x27920aac6cd0d86 0x1cdc3d98bfd0696) (w 0x146c00681550fe2 0x145405482bf00b2 0x55636c86970a46 0x129c5df89290f65)) (q (w 0x1e245fe80ff0696 0x5541cc87f10e6e 0x1a5c02c851b01a2 0xafc29686d90cc6) (w 0x1d5c29185150152 0x1d5a068c5210f96 0x6c41f481b90c92 0x134436281a282ab))))))) (q (q (q (q (q (q (w 0x2844166868e8373 0x1a8c42742cd86a2 0x64c0d942e586a2 0x3fc3c443998362) (w 0x29041b843bb8e6e 0x2d045838b568797 0x200410b800b0626 0x145400780e71482)) (q (w 0x8dc19443e98796 0x1bec1f48acf0aa2 0x65a206c3cb1482 0x290408144ab80e2) (w 0xb7c14d88968a23 0xd2c2bc81930b42 0x25f4101860b0c0e 0x15b460d804c8adb))) (q (q (w 0x111424886bb074a 0x5240b780f9019e 0x64c05486090456 0x113c02c85a708ea) (w 0x11c437d82bd08d2 0x7dc1de85110796 0x1b6431c86630d2e 0x203c305834b0d5a)) (q (w 0x1b3c37f86cd0d86 0x29044f7851500ce 0x103418f85210a36 0x111c2db85bf0a46) (w 0x5b402b8198809b 0xd2c026805782e2 0x1b3c37f880f0c16 0x16429081f700ce)))) (q (q (q (w 0x11c42df85151482 0x27bc28d84470b6e 0x2004291840d063e 0x24c0ed404d8a22) (w 0xcb2067c0a90efa 0x5264348095168a 0x33c0018b010e99 0x5b628a85210efa)) (q (w 0x52607381490015 0x5b6067816d0fa5 0x22ea0b7c3b70325 0x145400187a506a2) (w 0x148c18f877d101e 0x27bc520804d0292 0x1444400840d0796 0x1364f7851b06b2))) (q (q (w 0x2a20a4c00d0205 0x146c28a852106a6 0x5221a9c523070a 0x1922026c04d1482) (w 0x3445f43b783c6 0x1ce417483888797 0x22fc34183e90d1a 0xf2c3da8351066a)) (q (w 0x1ff43f287a102b2 0xaf4291804d0eda 0x146c28a8a410df6 0x14543fa404d93de) (w 0xf2e1688102866b 0x13637d804d1482 0x83453c82330305 0xeac41b84908307))))) (q (q (q (q (w 0x16449a83a30b66 0x2a542e8832687d3 0x1036168898f0406 0x17ec50185d106a9) (w 0x1034243848b0b6e 0xb441e5898f0406 0x10602081f4881b 0x123c1628c2108de)) (q (w 0x148c2a7832310b6 0x12ec4f48515001e 0x16dc2fd898f0406 0xb9c02041f5881a) (w 0x216c2e882c508de 0x12ec10181f5091a 0x134291898f13d2 0x10628a840d001e))) (q (q (w 0x3c08d85d1159d 0x103442d82030a2a 0x103400781830082 0xcc417440418a2a) (w 0xbc461e8753011a 0x46e3b6873901fe 0x60e32e863305f5 0x1e2c39c80ff0236)) (q (w 0x46e3b687e50f8e 0x6fc15e81831879 0xaf417d418381fe 0x1c41b4819683eb) (w 0x684556874d0286 0x19fc330882905e2 0x3fc0c187c503ea 0x164291851b0a42)))) (q (q (q (w 0x1e3c0df8557040a 0x13407a873d05a2 0x84c101811b05aa 0x1df41d78557040a) (w 0xb4402080e7001e 0x146c2918515057a 0x16e2020c0a90a42 0x16f4245854f0bf6)) (q (w 0xdac51c861c81cf 0x46c07385dc8237 0x153c2ab822f0406 0x1042de85b90916) (w 0x1c62020c04d00b2 0x1c44389872714be 0x1ddc52f87648307 0x1e6a0fac76b0ec6))) (q (q (w 0x84e3b387c502b2 0xcb2174c1590f49 0x40c00688a3001e 0x122c2a78557045e) (w 0x16f40738515091a 0x16c06081f681cf 0x1e6a117c1970332 0xbc63e287c7059a)) (q (w 0x6c4046831102dd 0xb5c17e855685f7 0x104073848b0896 0x2d5c18183e88623) (w 0xfa60fe85810b0a 0x1d3439984e90d3d 0xc3e287c70fa2 0x1484007877d019e)))))) (q (q (q (q (q (w 0x103600685150a36 0xdec12b825d112a 0x171c1f4861d0696 0x17ec2a843e980b2) (w 0x113e2db82fd088b 0x17741f481090405 0x39c020804d089e 0x2e52084c3110b6e)) (q (w 0x40a1f4cb931112 0xc442db81090b8e 0x11a603e8352889f 0x9a2288c91f06e6) (w 0x2b604f8279015a 0x1fd419c88a50d0d 0x23c405487a51726 0x9641fd81970816))) (q (q (w 0x148c056827d0476 0x14841ee851500b2 0x65c23440ad8a36 0x2b4547826704fa) (w 0xa5c28881c5072a 0x16428a8523064e 0x238448340ad843a 0x1dc43d28b930f72)) (q (w 0x78423641c5839a 0x71403a816f032e 0x146c29080ad0646 0x87429180590a2a) (w 0x27a410183a3088a 0x35c227899f131e 0x2a3400380090f9e 0xaf418885b70212)))) (q (q (q (w 0x106026804101ce 0x1fac3d382e50f75 0x11f40d140ad902a 0x23841f440e7972a) (w 0x5ce04981728213 0xe62056c0ad0fed 0x255210ec1b100ae 0xbfc2de41118222)) (q (w 0x1040d64269891a 0x1ab44388380835b 0x2b41c58bbd0d1a 0x1dc41178c190696) (w 0xecc17d806f077e 0x1ffa117c3a50016 0x2b42b588030a8a 0x1dc40f98c190816))) (q (q (w 0x940b781b103ee 0x1484001822f0f0e 0x146c02080590a46 0x13407a8515001a) (w 0x7e0d6801f1002 0x1df45a08aef04fd 0xc5c0e28491003e 0x267c10185bf0bfa)) (q (w 0x13428a851b0b6e 0x6b4291800d1002 0x7e18282bd0222 0x1f404b84ed069d) (w 0x2d0413f800b02e2 0x16428a85230a36 0x21c43e541c5801a 0x1dc40f9c0ad0ad6))))) (q (q (q (q (w 0x76c03880c70362 0x1484016807d0142 0x148c3be80030a36 0x7ca117c00d0a2a) (w 0x3417d87711832 0x7cc214834e83e7 0x1df4001822f0016 0xf2407a8203038a)) (q (w 0xc5c2ac83cf073a 0x146c29086011272 0x1454020804d00b2 0x6b4291800d1002) (w 0x7c16d848b0906 0x20ea0e2c3050222 0x96400c803507a2 0xf740058097049e))) (q (q (w 0x2d0413f827b169e 0x7141968571001e 0x148400f84830916 0x13402c85150a36) (w 0x6b4400800d0082 0x2d3c007401f8222 0xb7a0e2c32d11d2 0x1f412b8259032e)) (q (w 0x2d0413f827b02e2 0x2ab40b784fe83e7 0x148c29081d503ee 0x8be00680590a2a) (w 0xabc3468b2b0ec5 0x50c02b834b0712 0x7dc55681db02de 0x1df40018c0903aa)))) (q (q (q (w 0x71418b80f503e6 0x146c290801f0406 0x1454020804d00b2 0x6b4291800d1002) (w 0x6640ed401f8222 0xab43be81f7155a 0x148414d825f04ba 0x148c00680590a2a)) (q (w 0x145414d800f01ea 0x207451b8196838b 0xe3460c868d03b6 0x14843be80030ee2) (w 0x148c006851500b2 0x7dc0cc834e83b7 0x76c140829900fa 0x148c28d80f5043a))) (q (q (w 0xa0c00680590a2a 0x71412a825d04be 0x16e02d817083b7 0x7d407388270f71) (w 0x65409b819683e7 0x306c02d81f3026f 0xa64358807d03aa 0x76c00783170502)) (q (w 0x97c12e8255038a 0x148400f82830406 0x13402c85150a46 0x2004006851b0082) (w 0x2a1200fc111035a 0x1bc03a81f702e2 0x9a400f406f80e2 0x146c29082de803f)))))))) (q (q (q (q (q (q (w 0xa0203ac5150a46 0x16f2088c623048a 0x1a4a0e2c303091a 0x1e9414187b91726) (w 0x854005824504fa 0x10f42df816d001a 0x14842de85b90406 0x23c400f81ad1002)) (q (w 0x3429181cd0a36 0x1d403e80a90a2a 0x2e4c470886682db 0x9f43d282830f72) (w 0x3074006821516a6 0x1f40b682bd0406 0x200429080a900ea 0x73428d801f035a))) (q (q (w 0x1d628a800d0a46 0x1340b6c3170bb9 0x7ce17e85b883b7 0x1d600f807503b6) (w 0x1fa43d282e50f71 0x87640781db8ee2 0x1340b681f3003d 0x5bc02d891e82db)) (q (w 0x9140b841f38332 0xa6448f827d032e 0x7cc0fb8b0300de 0x7ce006806f042a) (w 0x3064056828b1189 0xd2c0d880ad8ee2 0x8bc604819702de 0x1df411080030f0e)))) (q (q (q (w 0x1484101806f03e6 0x145402080590a36 0x8140d68523001a 0x5b407a8075003e) (w 0x2b2117c801009a 0xd2c12e826511d2 0x8840018787032e 0x3403781f30efa)) (q (w 0x1ac418f8203040a 0x1d40b680f5045e 0x13402c85150a42 0x34400851b0082) (w 0x13600f81ad0a46 0xc3b8821f0f95 0x95412c877d0d12 0x854015801d0476))) (q (q (w 0xb141b4800b16ea 0x80c1688205001a 0x19545be8220803b 0x12cc101801d02d6) (w 0x7c0e2804d05a2 0x146c2908801035a 0x214402085150a46 0x104428401d8082)) (q (w 0x1b3404d87f4803f 0x13632d881d0dfe 0x1be0038009013d 0x17bc3b0407581ea) (w 0x3c046409b8ede 0xf7c2e38854815b 0x2ff4554899682db 0x6c40ca81cc838b))))) (q (q (q (q (w 0x6b40e2837083e7 0x5b402c8041003a 0x252a0b6c01d0082 0x171c16081c50906) (w 0x25020d6c01d00b2 0x5b4246801f045a 0x2c7c1df8434843f 0x8862cf85a30afe)) (q (w 0x87c0b68955003d 0x87e08d8202803f 0x7c10f82d110a9 0x10400e816d035a) (w 0xd64187401d80b2 0x1fd43e5877115d2 0x145428d8521158e 0x16c420a85230406))) (q (q (w 0xd140a18059003a 0x1b341ac852e803f 0x1dc4020c1a3103a 0x2ab404687f51836) (w 0x24c103804082db 0x146c29187cb0ee2 0x6d418f40418a42 0x14540b680410362)) (q (w 0x1fd4290851b0a46 0xaac4ac40418a2a 0x26542b084af064e 0x3c3be853f0082) (w 0xd140a183cb003e 0x105416882030a2a 0x7e02c801d0b62 0x2c32020cb190205)))) (q (q (q (w 0x30f41a483bb00a6 0x2ee2029c66110f6 0x2c9435f80f906b2 0x8142aa88090a36) (w 0x24c029867504ea 0x14843e5851b0a46 0x232029c5230ee2 0x14c0d8831f036a)) (q (w 0x40c3fa85150a46 0x3c3be83af0082 0x2bd4123800b0a7e 0x7c11d824304b6) (w 0xb542da82030a2a 0x742d8841505a2 0x1804081401f80b2 0x11bc01a83fb1056))) (q (q (w 0x17c011854b0016 0xc9c007891f04f6 0xcec16882d50a42 0x146c13282630b32) (w 0xda402c85b1082a 0x1454101801f06be 0x14fc020801d0a7e 0x1054132859905a2)) (q (w 0xd7c1b480590b62 0x7e00e8203003e 0x145401ac00f064d 0x1340d180a88083) (w 0x112c03e85bb0b7e 0xd04005834b123e 0x1484020824316fa 0x16408d88f10286)))))) (q (q (q (q (w 0x148c28d86550a2a 0x106101801f159a 0x3c57a895906a9 0x3bc2868341077a) (w 0x136616856107ee 0xda41a082430069 0x1454290804d0082 0x7429f8203003e)) (q (w 0x17f424185ba8083 0x159c1988ae6809b 0x16ec300816b088e 0x16428a852309e2) (w 0xf742e8853f159a 0x96c28d8521114e 0x1341af834104b2 0x155406d8a5280a7))) (q (q (w 0x1f2a0b5c5230922 0x14bc36686ad0702 0xfec47880a90816 0xeac1d783a3110a) (w 0x17242fd816b074a 0x2c6402680530b5e 0xf7412d825915ea 0x1df400788a70682)) (q (w 0x148402085d106be 0x46c28d8acd0a2a 0x14fc02c8203003e 0x18341a04041803a) (w 0x25c619405386be 0x1c8c18f81d5001e 0x14e56681b100a6 0x148c02980410205)))) (q (q (w 0xcd4101801f0a2a 0x203408386768083 0x14b4205880907ee 0x1b34407852f161a) (w 0x1fd404981a3103a 0x2a400187cb11e2 0x734097800f0efa 0x1040068271110a)) (w 0x50c28a85230a42 0x7c08d851b159a 0x7429f80590406 0x3f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1008911881928704047),(6,1581239),(7,15033811097),(8,2810224686698311625369677308571240434933948430),(9,309065215179065021232252079708026054079949401906855946),(14,133605831139508),(15,1094492919501848744),(20,1094484123408851079),(21,1094477526070321287),(25,9298239990318202888273),(26,8265006136217973407912),(36,136353804419100),(37,465519862336850895076083253388),(38,1121529912442413234),(43,4462669911486872350414054666436754),(44,16309264599),(45,8043618172539877081231),(47,119860593516687),(48,1094478076094898315),(49,7932924208295196278922),(50,1008893188419747873),(51,7140032177226632345236223594078240),(54,53199119357152700186869899),(55,927828394523099279),(58,524948842978250908809173270671),(61,34155733486838174628306969),(64,14508844018487257410486289),(66,9298086840439994327101),(67,83568722436119),(69,29319845736439718850330655),(70,1008893188151312417),(72,105563720744993),(77,126456052301854),(80,927837191354318991),(81,963870386419859607),(84,1761310),(86,1008901984646987809),(89,8965964399368870273158),(91,604188189569231917139658973359),(92,15827815375333176762400),(93,13577668391508072071215),(100,15436791990),(101,86448526675461624815624211),(103,7932937721842790269007),(104,5050924179498613545322545077256280),(105,58034269075629479643316253),(106,8117414157133615882380),(109,103366643605651),(114,4169319980765129392145),(115,86446239720617418101612558),(116,58034269075629479643529248),(118,1072128616654577514699387256854),(119,616567590700032046229385224337),(121,126458468679770),(129,2031798),(130,1072082975572320985181528924174),(132,5111707009127854680070153304268814),(136,837765749569536142),(138,102815881314472),(140,842273747645948042),(141,1139531664554606765),(142,76170813119897923394715680),(143,6040436766),(144,1099011912359174291),(147,8707791041080834400337),(148,136353804320784),(154,136355549724784),(155,8117414155484147163276),(156,86446239720618525129564192),(158,1753270),(162,1022417731935420554),(163,8855139800492855271457),(164,2031809),(166,8855419025868774957083),(167,1860069661379649562),(168,15975128083406243708953),(170,8264929570070934593567),(173,864778000343892001),(175,9187573055923462873261),(178,856689267197407851383156326406),(183,5111711971772808855189187672096916),(185,9150621001727084847119),(186,864791745111187520),(187,12322933991431280402446),(188,96720928460606464999030800),(191,121508115734677),(193,41875103907943641509919635093391147024),(195,62871116281940435107168392),(196,75264598474125007253766312),(197,1121523314097250473),(198,238048629882912),(199,12483715223),(207,869298093920854161),(213,343045005578718654364899642449560275730446),(215,1121529912375287977),(217,864778000343957537),(220,27808651527870649867649038),(226,9335174031209676570792),(228,9335142475223409205418),(229,12987588745134581866528),(230,1008911880251736097),(232,846779546095427630),(234,1008911880251637793),(235,1040428282691068039),(236,3793251322183626716508730083762190),(237,601704752634251291595962589198),(238,65893393987040002270527634),(239,117661570089038),(249,554663635604325655665584472097),(250,41875103907943642026428469157258592286),(253,1819489987075645487),(259,131947905556559),(260,9039999097833006637206),(261,6863013053119621095596),(265,8043708259925788049435),(270,623995230087018456802527027214),(272,626470506219332373586554446000),(273,8486322025807343861928),(275,100065759387672),(277,86445058993852977741291542),(284,12323505958480165519374),(286,131955220553809),(287,27505460689152772346716174),(293,3579078221848289452046),(297,9298140900131283918875),(309,9335174025712856965339),(310,1441283833831366688),(311,1292601816894627872),(312,8966158069546815512711),(313,1441247545854009376),(334,10551893412126692392977),(338,76171514204273961841918163),(339,8965964399369407144070),(346,7084346957107501006992),(348,1837521980254421017),(351,8264852999535111446559),(352,1139547611231699154),(353,136354073067610),(354,842272097640358027),(358,4928935048016985983930494062166047),(359,9335174030110903435433),(364,8965959888621209206918),(366,1080969473349263407),(367,41875611047421569010298616796637495310),(368,136354073329754),(370,601676641603635984366515249166),(371,116560246309013),(372,102260688543771),(376,330791683453109545242753803530318066745375),(379,16242229462),(380,134156727894237),(387,2398324453952106733582),(390,708167596529302768272017711126),(391,3579082724898160984081),(408,106114483200145),(409,54104042550657984898613279),(410,1761376),(411,12550840494),(414,1035945574590242995),(419,138553901629564),(420,5801363412875189371982506428325920),(422,136354878177310),(425,623995229976342495959763320846),(426,75264192533143952200892568),(427,37782289463144990367801358),(428,138553095626845),(432,9335174000420800831661),(440,2031846),(448,12322785372643577421855),(449,76169411027718040785748122),(451,1441214007528095791),(455,52896887902249042893193350),(456,73450213503411346694291590),(459,623997043955286635429243658289),(461,216059672625224),(468,539804728908916651923290013831),(472,4665484109443757495728421985124487),(475,869290946961055897),(477,8043600154838469697559),(478,1008923428546789520),(481,1089994818372165811),(482,1121528813870252208),(483,132505715417264),(486,1135039612752101545),(489,138555109589116),(492,16644980966),(497,12986944727088460570656),(498,15089576277628300640262),(499,4575283473772280610860),(501,9335174030107950293146),(502,846779546229653676),(503,9335174030110903435477),(506,76473745663676820716421307),(507,1121528813870252205),(510,279803768576604378913216659487),(511,9298239962829606625341),(512,279803768576604364068803043350),(515,131956831314032),(518,74961333753828851622051900),(523,279803768429039432424491483185),(524,1491065),(526,23878683261842879380979743),(528,132505379938511),(529,1099011913835520147),(530,132506252378321),(531,123709286916241),(533,96218407903247),(535,1008927827197239452),(540,130303873360038),(541,117658348625950),(543,4361114253053664262018694674227336),(545,34155733486838174628306976),(552,515036255499018370953050669192),(553,5608102962623274016782),(554,9150512885652569923662),(555,1794078),(556,34155733468823776454246414),(557,8892371083905658642604),(558,309514329630138465305336471574),(559,119861331779735),(561,8302025739450220486801),(563,1103484724788379790),(565,1878034033922162714),(578,2031841),(580,9187564043225575653527),(586,7464753747913861870053116304818190),(588,1695774),(589,1884374),(593,869290946961080462),(595,86446239720617418101612566),(597,66497856833785376934101137),(598,1040455772025577647),(601,1094477526070411414),(602,139104597278901),(603,139104932823221),(604,8855401009271242760281),(607,7674696810111240904840),(608,16644980961),(610,7121253956603356496011),(612,131956832125040),(613,1292583126337929242),(617,126458199769116),(618,1843286),(620,1085495065290580110),(621,121510397894811),(623,1121530462130905259),(629,1139547610761625687),(633,2398346971400487747601),(636,139103053766856),(637,292759816382890001),(641,86441406191734919298015257),(643,79170139054095),(644,1139543211641249949),(645,12483633198),(647,2398346975798534291481),(648,5111768923966197740429674225705112),(661,1843278),(675,563003285641371677),(681,1089998668675989575),(685,12322861933837510909966),(686,1504315530608689166),(689,8855364983771751915550),(690,1085494517749383337),(693,4169432579004432769056),(695,10551929459065653248025),(701,8043483056850581823504),(705,1753203),(709,102816082657450),(710,1292595219824762912),(712,7600923336362504347663),(715,117660697673881),(722,1843290),(724,85768014127131),(726,76473487328187846583869613),(736,14351976733956364124166),(737,1491031),(744,106115422871725),(745,34155069282436737415774239),(747,9150688575525389566132),(749,15089576277628300705802),(762,1982678),(777,1441187618846138397),(778,2398346963154150572054),(783,9335151509361906786461),(784,213856219643910),(785,837765749099577482),(786,8855419042361449373723),(787,1292671638768943164),(788,105563585519647),(789,8043586647342552670351),(790,37782289539703984942719001),(791,224851335921670),(792,224853617901608),(795,918828892453724301),(797,12987070831177367224352),(801,3350797),(802,3481873),(803,76472675437228434505547921),(804,869290946961080477),(805,1008911880251703329),(806,3449113),(807,3547417),(810,981871590655615111),(812,3023135),(817,3547423),(819,3187015),(820,3186987),(821,1982689),(822,9298167939323516395550),(823,218258695880776),(825,3481903),(828,9298276025712023183453),(829,8486213926217247629345),(830,1292586425543950368),(832,8265006121920630620221),(843,3547457),(844,222656742391880),(846,3579064710499651502097),(848,16711860377),(849,710651029405472784137509625887),(851,1441187618846146589),(854,3383631),(855,3481935),(865,3383643),(878,36271648864101102147436584),(879,1085494518957662409),(880,2031830),(883,1753241),(884,6936818045460759527558),(888,869298093920878737),(893,133605831123122),(894,3579082725450198679584),(897,73450582451812418142527634),(898,29319698112943136232964110),(907,1099011914171326642),(941,136349106462736),(956,123157516910679),(957,14832836817),(959,1080959577744744497),(963,981886983952621703),(969,175934745739296),(974,102262970523709),(980,304929558669131933395574768967812839014544),(990,8707655931444491026493),(1002,1032515439619671655611617468447),(1004,534854176644378894203255701640),(1009,74960485208100112405037194),(1014,86865780940825),(1020,1982551),(1036,918831641232777354),(1038,3383583),(1039,2629919),(1043,157784281055264),(1047,12986944725439260139551),(1050,100617260703894),(1052,136353267761230),(1054,139101979648157),(1055,1441214007527989280),(1056,8855419025868775497821),(1061,16644882646),(1065,16644751542),(1067,534854175943384603354314457224),(1068,226503757791264),(1070,1441220604597854256),(1072,126456320933946),(1074,139104596893867),(1076,1044962122311065775),(1077,1139547611231568050),(1079,19647258394216945615552526),(1081,102816619585650),(1083,123158188458017),(1085,3514721),(1086,2892097),(1090,102814874558598),(1093,1761358),(1095,139103322218696),(1096,1139531664957218976),(1098,1040432131049119914),(1101,117660630564928),(1103,12765561280206010277919),(1105,1040432131183337622),(1108,213310893555784),(1110,136353804664890),(1111,136353804435486),(1112,136351656951838),(1113,6936818045462169100422),(1116,27808651527885493341773846),(1120,792729752087707782),(1123,1040432131049119886),(1125,279803768724178321057532600345),(1126,126458468417626),(1127,9298280537558256320614),(1128,1139547611231748312),(1129,24181431293125797785845774),(1130,1085494517078286505),(1134,1044962120432017583),(1135,1040432130981970062),(1136,1134992872366907451),(1137,8929061886975671803965),(1138,2398292919958622093326),(1139,123158188507169),(1141,15637840044),(1143,3481969),(1144,1135030266030686301),(1145,136351657074840),(1150,1135039612819210412),(1151,83569393803297),(1153,12550840474),(1156,12081045676),(1157,842272098110193806),(1160,8855419053355559501905),(1163,9335174031209408135340),(1164,1085463728604979342),(1165,86441775126610894857117713),(1167,103915594293390),(1168,1139544860908855477),(1169,96768432914478),(1171,1080977166776803345),(1172,1139544860908855483),(1173,1080943079768596527),(1175,7084401006900703273116),(1176,136352328163480),(1177,9298280542513307254996),(1178,1139544862251253964),(1179,9187573055923462799541),(1180,9187577558973267247304),(1182,136901479989416),(1183,74960522106096258303393944),(1184,1094477526070509718),(1185,1094477526070542490),(1186,869297544030929050),(1188,846779546229530781),(1189,136905573990569),(1193,10551929440923711389721),(1194,1094498968359362743),(1198,127007620407462),(1199,139104597278893),(1200,1441220604597633053),(1203,10551947470165694996502),(1207,29319698112917294823981070),(1210,515043509127709532471063355532),(1212,29319698112917294823981078),(1213,13577312604388730871887),(1221,9003105606939157643476),(1225,1040455772629557383),(1226,1121530463808970968),(1227,1139547611231781084),(1229,4462655053787590042416666524139660),(1232,134156727763125),(1236,10551893412126692425745),(1239,76171477315273469722001586),(1248,9187573055923462873301),(1250,16711688364),(1251,27808651527870649867649046),(1253,792729753094414482),(1256,10551929440373620023313),(1259,9335174029560409325768),(1260,4169432579004432777248),(1262,544757697290793403921059741836),(1263,139103053611165),(1265,132503232192657),(1268,1121523315976626377),(1274,29319845686869884500394006),(1275,102815881289882),(1279,1589806405744066577),(1282,8929061901822569136274),(1283,9187564032779745624237),(1285,76171514204273961841959128),(1286,12684984488),(1287,1441220604597854240),(1289,1139547609687875765),(1290,842273747780214938),(1291,1139540462862180509),(1292,136901480054956),(1294,5050916748228279694518374927654944),(1296,1094478076094898330),(1297,1121529911972421813),(1298,53199119357155448965939336),(1300,1139544862318100653),(1301,76473745663681218024734920),(1304,179775788908616),(1311,1121529913046376658),(1315,1044962120432017543),(1316,1044962121035997319),(1318,1044959922549473415),(1320,139104932995265),(1323,97318457401482),(1324,12765561280206010277917),(1325,1022413884181561479),(1330,103916399558813),(1333,123709890822301),(1334,1441187618846318624),(1339,981904030141407378),(1343,1121529913046163637),(1345,103366643761299),(1347,10551947455322220896270),(1349,133606099534002),(1351,130304208887976),(1352,1135009371148263485),(1355,1040450824424702118),(1359,175934745837600),(1362,1121528813870399654),(1365,1859699),(1366,927828394320977935),(1369,73146875099735434166681735),(1371,12987070831177165439005),(1373,119861130215514),(1379,846779546095444141),(1380,824256600088977543),(1382,102816283992218),(1385,11745444009),(1402,98967926169768),(1404,1139547611231781052),(1406,1139544862250991788),(1407,869293695874416782),(1409,788210208870621318),(1410,96768768532615),(1414,12987016787981905813536),(1416,12483682473),(1420,1121528814205984944),(1423,132505379938449),(1425,1139544860908757149),(1430,1121524415823773900),(1435,1080981022584717456),(1437,123155503587415),(1438,123159664853081),(1440,96768768655499),(1441,626464157735231702525732356240),(1443,12987016787981637378080),(1444,1139545409590984885),(1448,16711606444),(1452,100617059360870),(1455,8043492070650799120522),(1458,842259452384067718),(1459,9298276039463032807607),(1464,842273747646120104),(1465,6899906535768945041562),(1466,1094478076094898346),(1467,133606099296434),(1469,15680241428791619756111),(1472,139100906021032),(1473,76473708765660331235483821),(1477,9298140877039728304144),(1478,846779546028318867),(1481,981870484633411611),(1483,1884275),(1486,1491059),(1487,963870386419859479),(1488,16443080872),(1489,544755279439118145865691332752),(1492,711654509138894875),(1494,1982646),(1499,2031731),(1506,16711516313),(1507,1099011913835569335),(1509,1067480117562171565),(1512,98967926202513),(1513,1837537373954220104),(1516,15053002578592818323462),(1517,30830781564451929039388678),(1520,7637789812264853913735),(1522,76171514199765414411894955),(1523,1085497267669303441),(1524,8966135553199758000274),(1526,9187573055923462873297),(1528,15200626076827052007456),(1533,7084401006900703223964),(1534,1139547611231649980),(1543,810744151335379086),(1548,113252852031503),(1549,1080977169931051089),(1553,130304678666394),(1555,222853085496267777941774155791),(1556,1121528812326428817),(1557,85767947010076),(1558,1121528813870096557),(1559,932341341542989959),(1561,842269349196734606),(1562,9187527987483609186358),(1567,86441406191725022686732313),(1568,824254950418817166),(1569,100617059377294),(1571,139104933027954),(1572,76473745663672971553325268),(1573,2031703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2075306 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207436681cb0f95 0x112c24880f9094e 0x152c2a6800b09b2 0x7c457f84c503ae) (w 0xe5403e832b009a 0x148428880a906a6 0xa5c00f800d0a46 0x23c400e853f0406)) (q (w 0x522020c5150a36 0x12c44d7404d8646 0x13402040538906 0x1c7c174830e8083) (w 0x249a04bc359009b 0x3fc4fa840b07ee 0x84c399871509ce 0x1fa404b87850fa6))) (q (q (w 0x67c1db832b0ee2 0x148429f804106e6 0x34291801f0a36 0x14543fa801d0406) (w 0x1ccc07f830c8083 0x42083c7670f0a 0xd64049804d0662 0xe143d287710f96)) (q (w 0x463be87e90fea 0x1484020804d801e 0x80c28a85230a36 0x19240564041803e) (w 0xe42056c1b10662 0x9ec01180950a9a 0x3c029891f0446 0xe5412b800d0646)))) (q (q (q (w 0x145405680650552 0x80c02081b10a46 0xafc0544053803a 0x104056805300cb) (w 0x10610185150a46 0x14e28a852300c9 0x3c3b881550fe9 0x145429180ad00a6)) (q (w 0xd2c23540538406 0x7b4378865b1726 0x1bc07383530f4a 0x146c291852100fa) (w 0xcac06887f480cb 0x15342488493027e 0x14fc03284a315fe 0x16d42d882bd0406))) (q (q (w 0x7c16b80dd003a 0x23c40298041001a 0x148402685150a36 0x80c28a85230a36) (w 0x1360548053003e 0xe4c12c827d0021 0x64c0cb806f03c6 0x14c02683730662)) (q (w 0x10416b80e101ae 0x1454291851b0a42 0x3400f820300b2 0xeac09984908023) (w 0x14fc1d1832b027e 0x2ff42c285af0b9a 0xdd4448861d0c36 0x80c02c800d0022))))) (q (q (q (q (w 0x9944cb4011803a 0x80c081804197fa 0x1eba029c059009b 0x1963b387d305e2) (w 0x306c0c1808303b5 0x1fd440781d500ca 0x1db42b181f4812b 0xa6c14c81d5012a)) (q (w 0x1f543d740958506 0x1f543d240ad8f36 0x139c29786cf0f72 0x49c068c80f0fd2) (w 0x65206bc7710fea 0x78403880d51182 0x2b43478a0e81bb 0xcc103879b0f5e))) (q (q (w 0x34420585a11222 0xce3b880950fea 0x7540e681d701b9 0x124425d8102815b) (w 0x1534581844b021a 0x2b401984390432 0x146c2918059012a 0x1454007853f0a42)) (q (w 0x1e94470862681a3 0x37647887b901ce 0x1dc403789cb026e 0x99c13e807d01a2) (w 0x2b40198579151e 0x14c04a853f00b2 0x80c00f8011001e 0x146c2918515003a)))) (q (q (q (w 0x8743fa40338a42 0xcc48f807d015b 0x7c101851b00a6 0x145400780110a46) (w 0x14e04a82028067 0x1bc06e89cb0095 0x2a3c133827d00fa 0x35c3b8857904ca)) (q (w 0x234101805301a3 0xc1c3d9405383ee 0x1dc404b87890e6e 0x14c3be8aad0fea) (w 0x7c28d852100ca 0x14540088033011a 0xb5c38b40538a46 0x66406a80f508e2))) (q (q (w 0xb7c06b826504ce 0x7c10180590a36 0x145401981f7011a 0x14842918aad0506) (w 0x1df2032c01100a6 0x14c141806501a2 0x146c290808d03ee 0x148c00f82030a2a)) (q (w 0x2b2029c0330022 0x4400f85150a46 0xd4428740658a36 0x84c3cd87af0e66) (w 0x11743f4408d8f0a 0x104439e878f01fe 0x203c404808d0f4a 0x152c26c87710fea)))))) (q (q (q (q (q (w 0x148c032807d04fe 0x7c01980110a2a 0x14c10182990a7e 0x19600e85210a36) (w 0x203c046809303b5 0x3bc04d40978fea 0x1cac458807b0ee6 0x25c3b3866d0eca)) (q (w 0x14c032877d0fea 0x7c101851b0a42 0x145400880330c96 0xce02c804d0a46) (w 0x13602c80411261 0x1f460c88c70ef9 0x1fa416682e50506 0x1e9428d85210f72))) (q (q (w 0x30640ed4053901e 0x1dc4325805280cb 0x14fc3fa85230a2a 0x1e92026c515009a) (w 0x4ec0cb87b90212 0xebc0f984910ee2 0x2c11d825904ae 0x185c04a8b4104f6)) (q (w 0x16d4169807d00b6 0x85c45181110b62 0x16428d85211796 0x44c28a800f0a46) (w 0x44019804d0a7e 0x4600e8203003e 0x1e7a00fc4af035d 0x8cc2ce4033941e)))) (q (q (q (w 0x50c259404d8b42 0x194407405381f2 0x2ab2032c7f50ee2 0x1dc4009807d030e) (w 0xd2c1be83890d1a 0x24d430b861b07e2 0x14c2009c54300ca 0x1ab443d840508aa)) (q (w 0x2f4346869500fa 0xdf403581850712 0x102c1de84730696 0xf342d182210c36) (w 0xebc00580470026 0xc2aa83a5090e 0xc5411b82350fea 0x16d4169820b0efa))) (q (q (w 0x8c418289410b62 0x7f402c851b0a42 0x14fc10882f5044a 0x44189864b003a) (w 0x1552009c5230a2a 0x4c2478047846e 0x7429f80110422 0x1f342c681068027)) (q (w 0xa2c20e877080f7 0x192c3c7807b1012 0x146c29180130a2a 0x4428587b90a42) (w 0x1ec588800e80f7 0x40a03dc0110a2a 0x2fc404240958026 0x68c0d5881d07fe))))) (q (q (q (q (w 0x23c41c187b90286 0x234428d85210152 0x1454192864b0ad2 0x834485807d0a46) (w 0x121c4a585b100f6 0x254008853f0316 0x1ab42ae4097803a 0xfec2058a9f0d1a)) (q (w 0x25c05980730696 0xeac1d183a500b2 0x1454192864b003e 0x161c28d805f00fa) (w 0x62c24381fd11a2 0x14841188b41013e 0x2934291807b1216 0x4410680950ad2))) (q (q (w 0x14543fa801d0a7e 0x1e3c145845280bf 0x1df440487b90152 0x1454009805f001e) (w 0x25627387d280f7 0x14843e580930151 0x17e02f877d00f6 0xf1a03dc2310799)) (q (w 0x7c1678a2b0462 0x4402f80590206 0x1ec00e853f0026 0x4400e853f00be) (w 0x4419081028027 0x10fa008c013001a 0xd940598199006e 0x3c428a800f00b2)))) (q (q (q (w 0x16ea009c1e10022 0xb1c45182ef091a 0x16425b401d8022 0xc6c008401f8022) (w 0xdc49083d2806f 0xf4a01bc01100b2 0x4401b85cb0b9e 0x1b64331891a806f)) (q (w 0x4202fc0670e4a 0x17c3e8406785de 0x204a02fc741037e 0xa8c159877d1196) (w 0x10f4316407b8eea 0x79c171875d0b76 0x1a8c3d54097872a 0xd2c1ae836f094e))) (q (q (w 0x3fc02f807b012e 0x1f4433c8741037e 0x180c3ba87ef0f2a 0xdc033831b0832) (w 0x148428d8523066a 0x4840ee40378022 0x4418c803680bf 0x19e2e58102806f)) (q (w 0x1ee008831d0205 0xb2c17782eb00bd 0x44225842280bf 0xeec0ce84d0812f) (w 0x207436184a701ce 0xbac1c481dd0d1a 0x148c0e685bb087a 0x25c03d80a9006e))))))) (q (q (q (q (q (q (w 0x7c47880110b96 0xb8c28a851b0206 0xb2c0ee409b8022 0x146c04d834b1522) (w 0x172c04b801f0a46 0x268204bc0110206 0x1d2c3e0862d087a 0x172c3c187b30e62)) (q (w 0x2a4081801f012e 0xdc008851b00f6 0x1ee2e78b22803f 0x64a04bc2e30021) (w 0x2543e2405780ae 0x1ee4141818c812b 0x24c363877d14b6 0x26e0dc84d100fa))) (q (q (w 0x23344fa89371221 0x54439940ad8776 0x134404d86c70f0a 0x288c21e8a7f015a) (w 0x10441cb89d88137 0xd1c2f788cf07da 0x2b62ac87970f82 0x197c3028b7b0fd5)) (q (w 0x23340d0850f126e 0x1e243d983bb0e6e 0x26c04a80ad09ce 0xc741a181430402) (w 0x120c2e586010ab2 0xd0c0818a23110a 0x1ec04b877106ca 0xcd401b801f00b2)))) (q (q (q (w 0x148428d85230022 0x1ecc01987f0812b 0xdc00f805900f6 0x26e04a851b0022) (w 0x1eaa056c89f0f49 0x21843d385e5126e 0x3fc39f40b38f02 0x180449b8c35063a)) (q (w 0x259c29f85430206 0x198c3668b0d0166 0x2b605686c70d86 0x1f4c41c8bc50119) (w 0x16ec21e8483015a 0x25c3b882010b72 0xdc00f805900f6 0x146c2918011066a))) (q (q (w 0x4403380950a42 0x1a5405c87ea80cf 0xb0c466809b143a 0x1f143d987f10f3e) (w 0xcd428d852100ce 0x4400f807b006e 0x1ec1ac809500b2 0xcd402c8011003e)) (q (w 0xbbc2dd40678a36 0x2560088097011b 0x112c00982eb00ad 0x192c0788095091a) (w 0x7c03381b103aa 0x1454291851b006e 0x762009c01100b2 0x1df4001834d02e6))))) (q (q (q (q (w 0xa9c11d821504e2 0x8040ff8521022a 0x145400683090c96 0xc14102830b0a46) (w 0x4c163848d05d6 0xb1c5bb401f8022 0x1df201bc0130022 0x148401b801d00ca)) (q (w 0x148c28a800d0a36 0xbbc02c82eb0c36 0x7e00f80110026 0x103406780850005) (w 0x1454290801d0efa 0xbbc30d830b001a 0xbac00f81dd00b2 0x112c0088013058e))) (q (q (w 0x23401b851b0a46 0xe0088013058e 0x4607180e110d5 0x14b4298840f17a5) (w 0x1841268b748027 0xf242cd8572803b 0x140427e8b2c803f 0x97413084ea806f)) (q (w 0x16657c880a80af 0x15e28a80570fb5 0x31406385810c6d 0xbb40a0406597ce) (w 0x216282875680cf 0x314033825f1211 0x68403e80f9017e 0x2140a581b7150e)))) (q (q (q (w 0x169429985370a6a 0x1dc2042c7b9103a 0x2143b8408d8a32 0x36c0ee40858a32) (w 0x1e9441f81d0812b 0x1d5c0db86131012 0x1e403284bf0f72 0x14042828055015e)) (q (w 0x1f6202ac5370a6a 0x6dc1c64065831e 0x31c14187570f72 0x14dc29a850500aa) (w 0x15604680850d1a 0x80c42b83090245 0x97c40c80050012 0x15405f80c50462))) (q (q (w 0x13f428285150a32 0x14cc29b85350a02 0x1e62dd87f880ab 0x56c1418507047d) (w 0x15428c85a50a0a 0x14143ab87b90a56 0xd0a042c5190ee2 0x50403382e702fe)) (q (w 0x2eb4435832880cf 0x228c54585d6812f 0x96c4328097062e 0x9fc13e822d0406) (w 0x141407b80d90262 0x1e4a04bc4fd05da 0x56c29a85a105ba 0x1e204dc5190a0a)))))) (q (q (q (q (q (w 0x2074346809b0c1e 0x144c28b8aad01ce 0x1f6c282851902b6 0x2fec04b409b8a2a) (w 0x36404d877d04fa 0x13f428282ed01ee 0x1e0c3538780812f 0x26e18085f10e8e)) (q (w 0x1df43dc84fb02f1 0x2074346809b04fe 0x25c0a080f90456 0x13f428a87db00ca) (w 0x56c2d285330a6e 0x214282851900aa 0xcdc4754065811a 0x24ac2d085a30b02))) (q (q (w 0x25e3be815b071a 0x50c3fc84b30e8d 0x68c3a780f90216 0x1a3440e8a87034a) (w 0x1df455687b9012e 0x56c29a85150a2e 0x27da04bc5050a32 0x924506806716be)) (q (w 0x9fc13e822d0486 0x2140468065012e 0x14cc29b84fd0a26 0x141428c80550b4a) (w 0x1ee4472843a80cb 0x174180827b0506 0x3e40108123013e 0x1f4050806f10ae)))) (q (q (q (w 0x145c02a815b00ca 0x14dc27e85050a2a 0x134202ac5190a66 0x207436184a708fe) (w 0x14543ed84e10a26 0x17628285191752 0x17434686a70091 0x1d2202ec5050a2a)) (q (w 0x22e2032c14b1752 0x19e3a487470216 0x42c34b86a70f05 0x1e9452c88b90d8e) (w 0xbbc2dd843d00ce 0xf3c468832905c6 0x14cc11a84e1111e 0x14543ed815b0ee2))) (q (q (w 0x1f6c3fc85190a0a 0xf444740678a2a 0x19e02a85a500ce 0x56c3b8805d0f71) (w 0xf43d285190a0a 0x16940338317111e 0xad404b405d80aa 0x80c1b58b8d1506)) (q (w 0xec005803d0b4a 0x15402e888f007e 0xbbc26d807880cf 0xd9c16487db0686) (w 0x17428a800b00ce 0x19e02a888f0076 0x1be1b382e303b9 0x22cc5ba8b83012d))))) (q (q (q (q (w 0xec01e85a5062e 0x223c01f820306d6 0xca201dc05500ba 0x91c01d81c911a2) (w 0x19c004806f0406 0x17429985050a26 0x223c1e7803f0a32 0x214a01dc08d00aa)) (q (w 0xec006803d8a2a 0x165a01dc03b0646 0x1943cf403f801a 0x15c49f40559726) (w 0x341008375072a 0x145418d885280af 0xc84429405d801a 0x15c02e800d0406))) (q (q (w 0x15e28a85370076 0x202c22085a9138d 0x6cc27085150fb6 0x141401d851900ae) (w 0x15c04384d480af 0x1fa428c87710076 0xdc29f403b8a26 0x13f437088d11892)) (q (w 0x144c28a803b0a66 0xee2e3894a806f 0x84422680df1281 0x262c29f8853178e) (w 0x1d7430987aa80af 0xd2c4718bfd0bc6 0x207434680370712 0x15428a87db12a6)))) (q (q (q (w 0x17a428c81b30a26 0x283202ec5150fb6 0x1efc0ba8bfd0082 0x1ee2032c5e31136) (w 0x1b8202ec73d00ba 0xdc28a837d0082 0x248a033c2eb0cd6 0x118a037c07d0126)) (q (w 0x1a9c0324079884e 0x14543ed8037115a 0x39c40e868d0092 0x19c28a851317fa) (w 0x216314866b006e 0x1c7c0f7829f0185 0x1df404183f107f2 0x21403e852b0126))) (q (q (w 0x17401b80670c3a 0x21c03c8128810f 0x14ac0418bfd0a2a 0x19c30d85cd010a) (w 0x17602e866b006e 0x80c547826100dd 0x173c042805d00df 0x14ac033861d0c36)) (q (w 0x312a02ec66b006e 0x10c4231406797fa 0x17602e808c810b 0x4f2026c4250099) (w 0x25e00680878a2a 0xbcc0c9405d80ba 0x191c10183790c36 0x1c6403e81e91882)))))))) (q (q (q (q (q (q (q (w 0x140c14e81a50efa 0x1e2400687b3037a 0x145c0a1821302b2 0x14543ed80370a26) (w 0x186a04dc05d0a32 0x2b6101837905de 0x16443898c410ef9 0xddc057c07d0f06)) (q (w 0x1ec4af861b0406 0x341bb893e8167 0x2b40378a168173 0x171c05c87af015e) (w 0x69c4e881b10166 0x40404d856f12a6 0x146428a87db0a2e 0xdc02e866b00f6))) (q (q (w 0x2ff405c406f811a 0xdc03d837703d6 0x19e03387da8137 0x1a34033834b0711) (w 0x23403781bd103a 0x19ac02e809b00ca 0x19628a80370fb6 0x1cb43a083150389)) (q (w 0x14543ed85e300ca 0x174335803700f6 0x1e9428a87db0be2 0x2d0c039807880cb) (w 0x1940f280370332 0x704387406780ba 0x1754033406f8f06 0x8041bc80f10c36)))) (q (q (q (w 0x19e02e8065006e 0x14543ed8bfd0ff1 0x19aa039c037090a 0x131c039837b122e) (w 0x1740328067090a 0x19618a813c80bb 0xdc50982030a2a 0x1ce260806780ba)) (q (w 0x1e60d9808502b5 0x52c41a80f90c29 0x12442982e105a2 0x145403c87b9115e) (w 0xdb41a5807300ce 0x144c01b83670406 0x1e628c805d06c6 0x1e41d0857f0099))) (q (q (w 0x13602e83670406 0x8240a5814f0d19 0x212c17081b70712 0x1e6457804910a6) (w 0x185a023c211008d 0xd9c101807980f2 0xd2c02e836d006e 0x1454289806700e6)) (q (w 0x1741b187b90a32 0x1ec308805680f7 0x1cc03385150742 0x17428983670406) (w 0x15c026858880af 0xdc1b3820300f2 0x1cc1a5805d06da 0x146428a851300ce))))) (q (q (q (q (w 0x1741b187b8809b 0x25441a404d809a 0x19c01e405785a2 0xa9c1188b04807b) (w 0xb4441a801d00ae 0x186c2e78203007a 0x144c28c8073009a 0x16b201ec05d006e)) (q (w 0x17401e811b05a2 0x21c16883c3006e 0xdc02e803d0236 0x98c12c8b74806f) (w 0x13617784b4807b 0x1045fe803b1419 0x15e03787608077 0x192a02ec00d0f71))) (q (q (w 0x1ea2033c00d0a4a 0x119402f82eb0742 0x1494485844d08c2 0xb445e38ac90a2e) (w 0x30bc121809d001a 0x85404e8467042a 0x1dc42b7873c80bf 0x295c228406f8fb6)) (q (w 0x15044c982f680e7 0xe741e483a880f3 0x250403c407b800a 0x21638182f680f3) (w 0x1c03c821b028a 0xbda03cc51d000a 0x2c64210853f0df6 0xd0452b825b0b42)))) (q (q (q (w 0x242c5668b5f06d2 0x9c08c830b0406 0x149400280790042 0xaea013c3150a3a) (w 0x854617827f0486 0x21203cc00d013a 0x662042c0070a7e 0x136c2328b5f06d2)) (q (w 0xf44a08acd089a 0x15045a88bc705a2 0x86c52489930bf6 0x1e400781f7010a) (w 0x1c0068315004e 0x145c292851d000a 0xeb402387e2804f 0x145c0078005001a))) (q (q (w 0x11e013800f9096 0x212c4c9805f0a81 0x14740038027008e 0x11e03d8576804f) (w 0x24640238a491095 0x26400782151882 0xc5c007c51d004e 0x17e28b8066808f)) (q (w 0x1c29f8be905ed 0x14c203cc33d0a3a 0x102c3fa80bb0972 0x1b64376834100e6) (w 0x50c5af80ed06d2 0x3e408b801b159a 0x1df4002800d060a 0x1ec168854080f7)))))) (q (q (q (q (q (w 0x15642b08b510a2e 0x1e410d8a491326 0x9c04c851d00be 0x2f42023c047001e) (w 0x11c10a827f0616 0x3e0138099001e 0x9e002821517c2 0x1dcc312856f0e7d)) (q (w 0x20242b08a48808f 0x29242ac89d880bf 0x174145831700ce 0x1e629080270efa) (w 0xbfc096802f0059 0x1dc42dd8101093a 0xe84226873d0fea 0x86c3ed840907b6))) (q (q (w 0x29242fd8525075a 0x102c41f86910c9a 0x14003805d00f2 0xc5c03380270efa) (w 0x4e2017c51d0a42 0x1a3440e802f0132 0x1740078525107e 0xc5c03380270efa)) (q (w 0x145c02f851d0a42 0x259a007c9930a82 0x2aca013ca0f103e 0x94c4a9402f800e) (w 0x126a02fc7430eee 0x1ef2007c521001e 0x19e1c683890506 0x2fa407180df0965)))) (q (q (q (w 0x9ea03cc2d112aa 0x1ee10a82430536 0x21641f887d168d 0x202c2f880030fb5) (w 0xc405408d8bd6 0x9dc2a98404812b 0xdb45ba409980fa 0x20614680808137)) (q (w 0xae204ec2e31145 0x15845f240ad87ca 0x2ce0dd829c815f 0x1c4c0d88a250365) (w 0x2e63b287310376 0x2fe27184e51151 0x342e889c510a5 0x136c2d989288187))) (q (q (w 0x1f6c250880c818b 0x1fac0408718818f 0x171c47940818ed6 0x24fa067c00d10ca) (w 0xd8c006839506c2 0x6a44a240d18402 0x10cc4fa849881af 0x18ac02180c10816)) (q (w 0x13841c9842f0caa 0x2e7c57c858504ce 0x2ff406b817d03e2 0x7f4100832b14a2) (w 0x6c401b89450286 0xfc067834101a2 0x10e00683630bea 0x1d1407582290db9))))) (q (q (q (q (w 0xd24095812d12f6 0x198c32788ef12a6 0x89c0ef86d90da6 0xed430084930a5a) (w 0x13dc27c851d07ea 0x13842f982510086 0x1df42a18af90af2 0x35c0be8b9f0186)) (q (w 0x31416085c70a7e 0x8041958a5117fa 0x6c44a2814303fa 0xfc067834101a2) (w 0x343ed83630bea 0x343ed80370ef2 0xd8c2e38afc807f 0x202a01fca51007e))) (q (q (w 0x1743c1404390d6 0x30e1fb81888183 0x1f0a062c05d1135 0x1f4c3e2874d01a6) (w 0x34606987da819f 0x237c13f830b15e9 0x24c3be8315042e 0x34440740d380fa)) (q (w 0x692068c0370006 0x20740d180e700a6 0x1fc406989610d1a 0x34455d80f305c2) (w 0x144c01b80cf0f72 0x1d5c04880030a2e 0x2b1c01a40538ee2 0x80c5c0861904c2)))) (q (q (q (w 0xe01b8003007e 0x1a8201ac00d0279 0x21743b1403f8a2a 0xe32048c7650eee) (w 0x1a5c2f8889b00ae 0x2ab416e84050d66 0xe94012827f0efa 0x1f6c28c85170aaa)) (q (w 0x1ee202bc52b0a2a 0x2ec3768697070e 0x22543be800d1012 0x102c1a5825d09be) (w 0x33e29c86010ab2 0xe040698481034d 0x1a5c33186ad0122 0x146405d86ed0dca))) (q (q (w 0x1f6c00680370a56 0xa0c3be88090a2a 0x5c43c3806d071e 0x3540ca814300b6) (w 0x14d42058513019e 0x10b449c803f0a76 0x14e430085590862 0x1464006805300e2)) (q (w 0x2f1c232819880db 0x14c038806d06d2 0x252c1018087001a 0x14ec29a85190b92) (w 0x14a036c4270a72 0x21e28c836906be 0x2e8c03b800901e9 0x64203bc9dd07e6))))))) (q (q (q (q (q (q (w 0x93419f827f00ea 0x14ec03b85170a32 0x15c1d840758a6a 0x28416c85150a2e) (w 0x102c28b807515a6 0x23f40298235045a 0x28c01b8231046e 0xfcc1ce85190a2a)) (q (w 0x240b0899a80af 0x14ec29a83f300ae 0x322004c51900a6 0x1724004843712ba) (w 0x8c44a5831511fa 0x80c1908237045a 0xfc29c85150a2e 0x2772004c03700da))) (q (q (w 0xf429f8bed166e 0x1464029832700f2 0x14d428a85130a2e 0x7f4036803f0a76) (w 0x145401a8009010e 0xd62f6867a8013 0x5bc02d811d0172 0x1bec2db82d308ca)) (q (w 0x114300853f003e 0xe7c59b85c91382 0x14ec29c85350a2e 0x1f6c01b851300da) (w 0x146402985150012 0xfc0fe8097064e 0x1ee408080e4803f 0x1dc439e871f1012)))) (q (q (q (w 0x7c212852b007b 0x1b401f8519012e 0x1da00fc5150fb6 0x252c029837f0b92) (w 0x2400f82030642 0x14d401b851900da 0x19ac01f85390a76 0x38c016800a8013)) (q (w 0x152403580b1016a 0x16ec0cc81930a96 0x14d428c80530b72 0x10c449c866b0a76) (w 0xbac17682e30636 0xfc28a830b0146 0xbbc30083c90a32 0x19aa00fc5390012))) (q (q (w 0x10dc1f9819900a6 0xc6c29d85350a2e 0xf2428c82eb05da 0x14e400482ef0c02) (w 0x2654064401f803e 0x24177830b003e 0x2772004c5390a2a 0x1c1a00fc25f04ba)) (q (w 0x1caa016c70b037a 0xb601681cf0382 0x2628a80090dc1 0xfe209867d0539) (w 0x202a022c5bb1015 0x169c49940578892 0x1ae4a0880a80b7 0x2812036c5a71415))))) (q (q (q (q (w 0x2d9c40540758b4e 0x21e5ba880a80ef 0x202a048cbc71015 0x169c17b40979446) (w 0x28e2d383d88143 0x202a058c2711015 0xa9c405406180c2 0x2e62d382a4816b)) (q (w 0x202a05dc9431015 0x2dc40540cf91a2 0x346510880a816f 0x202a06ac2f91015) (w 0xac40540d782be 0xa6014880a8057 0x202a06cca3f1015 0x4440540418082))) (q (q (w 0x7600e880a8023 0x26204dc09b1015 0x169c01740998b4e 0xee01d880a805f) (w 0x202a03cc0791015 0x14c40540c38186 0xe001880a80a7 0x2d2206dc00d1739)) (q (w 0x37630e861b0afe 0x2a5a06fc41b082d 0x2aac2a740e18782 0x396291858281c7) (w 0xa8414d8ba11329 0x259c0ac84ca81cf 0xe3421581a481d7 0xd52076c6970cc6)))) (q (q (q (w 0x25406240ef8ace 0x68a060c0c10bd6 0x176a062c08902ae 0x1445ed40f181f6) (w 0x25bc06680150772 0x24c1fe840108b2 0x97415b40158822 0x254293405192ea)) (q (w 0x22bc2798128819b 0x2f405880f900ba 0x8d43be853f00d6 0x162c03b820f0462) (w 0x22140158a190406 0x5ec0c0836506d2 0x574043809b0696 0x26e41381a280ef))) (q (q (w 0x1cc438981bb0ec9 0xd43dc402d805a 0x19604a8064806b 0x3a2058c1c70d4d) (w 0x1641ff881502ba 0x344043824d04b6 0x17c409a879100c2 0xd2c3ee83850bd2)) (q (w 0x19c06040598f4e 0x2d2030c6b30d2e 0x23fc1c4406794ca 0x1e7436c869700ba) (w 0x20fc02c40bd80ba 0x2d4405782430efa 0x1661c68283065e 0x2d400e802b14b5)))))) (q (q (q (q (q (w 0xa0c02c80491262 0xd2c1ad8087071a 0x133403c800d0c06 0x1a5c05e8389012a) (w 0x7602e88ff0db2 0x23fc00e8b3d0a59 0x139c294809500ba 0x12624e8530803b)) (q (w 0xf1415884b70405 0x3104101405987ee 0x1f4049877d1866 0x21040a3852c812b) (w 0x1de03b80ba816b 0x14a02ac19b00a9 0x70c01f40538a32 0x7e100801e807f))) (q (q (w 0x20bc29784e50571 0x14f40f4803c8177 0xc5c2b3852b14d6 0x155424285610bfe) (w 0x1f6c00485190a7e 0x1d402980250a2a 0x3400380210046 0x7a425f804a817b)) (q (w 0xb408e40d180e2 0x1454004851901a2 0xdc207ac0370a26 0x2f42ab80f5062e) (w 0x9428c85130f0e 0x14c18282e30032 0x1c010802300ea 0x15541b84019801a)))) (q (q (q (w 0x64101823700ca 0x84182807505c6 0x660038023004a 0x1212010c3170909) (w 0x3401e40238616 0x14402540258fb6 0x7a406880710072 0x14ac0128201000e)) (q (w 0x14643c3800901ae 0x19400680530042 0x121428a87db0bd2 0x6400286230a26) (w 0x17b433d811c800f 0x8c10140198fb6 0x19400c821b000e 0x146428980370bd2))) (q (q (w 0x8424285150fb6 0x14542c1400780ba 0x1a3440e806e8033 0x117c29e81b1071a) (w 0xbbc0a18045016e 0x242c14182eb142a 0x1740048519160a 0x1ac087802b10e6)) (q (w 0x1c28a85130436 0x86006801900a6 0x20447280e90ed1 0xf14556877f005a) (w 0x93452b80731262 0x43c11d80210efa 0x14c03b80f90036 0x64407806b0056))))) (q (q (q (q (w 0x14006821b00ba 0x2428c8513006e 0x1c19785150a2e 0x144c29f8078800b) (w 0x28400280070a2a 0x107a002c0050a2a 0x188435a807f0112 0x138c27280bf0736)) (q (w 0x6647280c0800f 0x6e55589e913ad 0x8612a825d0689 0x39c011c48701c5) (w 0x148c28d8521019a 0x18a012c5610a2a 0x85c121824916e2 0x277c06e402b912a))) (q (q (w 0xdac497403986f2 0x219430f8619112a 0xf610b8439001a 0x30a4022c04d0405) (w 0x12e02c87550a12 0x33401c8aab0dbd 0x1454291851b0a42 0x80c15885648073)) (q (w 0x1d7405185090072 0x3342ef85e70096 0x1454291851b0a42 0xfdc614893c8097) (w 0x179c02588071036 0x146c29080cd0bbe 0x6a025c5150a46 0x146c29080cd107a)))) (q (q (q (w 0x11200dc5150a46 0x2d440a801b062a 0x3342ef8813080e 0x1454291851b0a42) (w 0xc5401c82028037 0x15ec5c5871d0a12 0x13a400d804b0eb6 0x494296863b09c2)) (q (w 0x146c29080cd0bce 0x242200dc5150a46 0xe61e283f70616 0x23c07d800702c9) (w 0x592003c1a30342 0x52c5438045811e 0x11602281a28097 0x14840668039176d))) (q (q (w 0x13628a85230a36 0x8e407e80f117b1 0x189450a8095034a 0x3142f384750286) (w 0x148406680a91116 0x14628a85230a36 0x532003c40f000d 0x1c84003805180a2)) (q (w 0x1ab43618b97009a 0x6c36c86cd0cc6 0x1484066840b081e 0x2a428a85230a36) (w 0x27460740079116 0x24c07c877d042e 0x198c4b781a100fa 0x12aa00dc5310db2))))))))) (q (q (q (q (q (q (q (w 0x1b41018471185a 0x12bc18a899507de 0x33401c8b1f0616 0x1454291851b0a42) (w 0x2ba02cc143101a 0x80c5b9802107d6 0x1d6c3888a15062a 0x50c0ac87ff00b2)) (q (w 0x3342ef85e70152 0x1454291851b0a42 0xc2c26c82028043 0x179c3ad871d0ac2) (w 0x16400d87fe80b3 0x1f4049877d1886 0x222c054802112de 0x146c29080cd0bce))) (q (q (w 0x2c6202cc5150a46 0xc5410182ad1846 0x52c02a875d0616 0x2e5c2ef801b0286) (w 0x148406680a91116 0x1c7c29185150a36 0x1e003880900b2 0x10440a5801b0e3d)) (q (w 0x86c1a586e880ab 0x155c1c48a15058a 0x2aac40687a5062a 0x3342ef8405074a) (w 0x304291851b0a42 0x1a5c2088515001a 0x2d1c36c86cd0d5a 0x2a40ac81431116)))) (q (q (q (w 0x1df410b80ec80b3 0x6c02c8093033a 0x104400680c10152 0x6e4458b470db2) (w 0x1df418a8af50055 0x1c440498a15068a 0x1d6c0a1815900b2 0x1d5c00d83890696)) (q (w 0x148406680a900aa 0x34060851b0a46 0x2d1c36c86970a2a 0x2bd413f401b9116) (w 0x274621821711be 0x1f404980f90efa 0x2a400d896f0342 0x2d1c36c86630822))) (q (q (w 0x179c00387ff1116 0x148c28d8521019a 0x158419640078a2a 0x202446a809d11ba) (w 0xe3414482950efa 0xfc20280f9074a 0x1b3426786970d5a 0x14c438287ff0db2)) (q (w 0x1c20980830d3a 0x179c092888b0152 0x148c28d8521019a 0x1e28a800d0182) (w 0xebc017807b08b5 0x27413f8b41013e 0x3e43be8809042e 0x2cc14182890ffe))))) (q (q (q (q (w 0x3342f38663020a 0x304291851b0a42 0x20c0528515001a 0x1a200dc0a91116) (w 0x191405580a7051e 0x26a41d3865f0062 0x22a426786430cce 0xf8c29780bb07ae)) (q (w 0x1acc36c855b080a 0xbe20980830496 0xbc08282950035 0x2a423a84130106) (w 0x148406685e71116 0x3406085230a36 0x1c25484a50a2a 0x3f427280ac8037))) (q (q (w 0xe9c1ea8a30805f 0x1b3435684050806 0x69407e802f0a5e 0x12a42528663018a) (w 0xf9c4bd402f8822 0x216414982910abe 0x133c36d81a3103a 0xf8c297839b09ce)) (q (w 0x1acc36c86ed0806 0x104425484a5005e 0x1bb41f38592805f 0x19640d04031831a) (w 0x18bc2af81530b2a 0x1b6c01881f901e2 0x139c27282b90736 0x22420884a9094a)))) (q (q (q (w 0x104437e802f011e 0xa0c5ac827e8063 0x1f4049877d0062 0xbe2ef85e7005e) (w 0x85c13f82830719 0x68440e868d0ffe 0x24c044877d015a 0xc646984e500fa)) (q (w 0xe9c01881570b81 0xc625480bf0cce 0x14840668aab0959 0xfe28a85230a36) (w 0x9d40fd8a6d0481 0x26c01f877d050a 0xe9400b84cf0ffe 0x1abc34684050806))) (q (q (w 0x69432f881d0ce6 0xc4000808f01fa 0x222c00680c10bce 0x146c29080cd0152) (w 0x1a6423a85150a46 0x12a427280bf0cd2 0x1c82000c007094a 0x198c054851b00a2)) (q (w 0x5e36686ad0db2 0x12c00b80210ead 0xbc00d84a9008a 0x222c00680c1000e) (w 0x146c29080cd0152 0x198c23a85150a46 0x14bc36686c30db2 0x13440440018002)))))) (q (q (q (q (q (w 0xbc0008b970816 0x1c23a800d0182 0x148406680a91116 0x2e7428a85230a36) (w 0x148c28d8521019a 0x17ec01e40018a2a 0x1e4f4820110d2 0x63435986ed0929)) (q (w 0x1c3be80930516 0x177c3f780a91556 0x1e242f387e700ba 0x148406685eb0002) (w 0x104428d85150a46 0x1e2418a893d1116 0x177c00087ef0bd6 0x14542918521019a))) (q (q (w 0x27fc3be40078a36 0x278c073852f0e32 0x187458c84e10ef6 0xc2c1018c2d0b02) (w 0x1c3f580390816 0x1742ef87ef062a 0x43c485e70fce 0x148c29080cd0bd6)) (q (w 0xca003c51b0a2a 0x1acc17e86970682 0x2aac0578405154a 0xef424889e3074a) (w 0x174445805b0172 0x146c29080cd0fe2 0x30b410085150a46 0xe424480230816)))) (q (q (q (w 0x14542918521019a 0x222c3be80930a36 0x3f405640178152 0x6400a84ef009e) (w 0x15ac22185d30136 0x5c3f589110516 0x177c3f7812508ea 0x179c3f3805d001a)) (q (w 0x148406685eb0f12 0x1c3f885150a46 0x1df404980010a36 0x15aa00ac0a91116) (w 0x15642b087eb1222 0x177c3f7877d002a 0x1e242f387e700ba 0x148406685eb0002))) (q (q (w 0x5628d85150a46 0x8ec03183330f3d 0x146c44a802b1682 0x26200bc21700ba) (w 0x237c03089d90ab2 0x2bd412f87eb1222 0x2f2c00b8283004a 0x2a410081fd002a)) (q (w 0x342ef87ef1116 0x1e242f387e700ba 0x148c29080cd0bd6 0x146c00387f10a2a) (w 0x1e243f78b510002 0x3342ef85eb0002 0x1454291851b0a42 0x418b873c8003))))) (q (q (q (q (w 0x14845db80cc8003 0x145400085230a36 0x148406685eb0f1e 0x1fd428a85230a36) (w 0x36c47340018a2a 0x146c28a8001019a 0x1c7a000c5210a46 0x2343c7400782ee)) (q (w 0x1f6a00bc00d002b 0x6e59d80198002 0x861858a8f010d 0xc48184db012d) (w 0x45c086190042 0xb145b28acc8007 0x311c00140238406 0x9ac06740038076))) (q (q (w 0x85c08840258076 0x69461f807d0efa 0x1852015c68d103a 0x2b340a181630d02) (w 0x1db400688730f6a 0x13d2017c80f0a3e 0x19bc3648a0f0162 0x22e440e83e10d1a)) (q (w 0xc608080eb12ce 0x6201cc001018d 0x19c029403b8bd2 0x22e4074403d800a) (w 0x146401b8477101e 0x6c270800d0032 0x1abc0038808807f 0x30c0d284790cbe)))) (q (q (q (w 0x64004849301a6 0x14f40f4811d00ca 0x144c2498001007e 0x14c28c80370012) (w 0x1e01d801b001a 0x1e6c3d784770061 0x127c28b8529000e 0x3400c8101092e)) (q (w 0x692018c01b0072 0x1ecc07980d304de 0xc43f887c50f3e 0x145c01b8001001a) (w 0x144c01c80190202 0x14643b880150036 0x8c02940318036 0x34002830b10e6))) (q (q (w 0xc4002c01500ca 0x3601d801b0072 0x439a85e30e81 0x1c3964023801a) (w 0x439a85f108f6 0x146439585130e6e 0x6c28b800d0e66 0x6c01180050046)) (q (w 0x6f402e40058076 0x43ed85c3000a 0x1cf400d85190ee2 0x1e6258018800b) (w 0x4a006c01d101d 0x1a343668a6d0c62 0x21bc40e8285050e 0xd440808093187e))))))) (q (q (q (q (q (w 0x1740e987f48027 0x401a87da8037 0x1fb402e40238a32 0xd618580068063) (w 0x28a413e8273008d 0x6941a5828300fa 0x1a5c3318389071a 0x1fd201cc8650336)) (q (w 0x138401c86d90a5a 0x1c0028c470082 0x205406f838c8073 0x102c2718a6d07ee) (w 0x20744bc808b0d1a 0x7402f82530f5a 0x4040cd8007000a 0x9c3fe401d8fd2))) (q (q (w 0x47400e87e50f42 0x30401a82030072 0x64080819b0002 0x76003803b062a) (w 0xcc0cd835701d1 0x4040d2881d0d1a 0x14ac069880f0f72 0x400e8037023a)) (q (w 0x7600c819b000e 0xc021801114ed 0x14b43f240038002 0xc40788f101d2) (w 0x50c4a9881d0d9a 0x3c1018067159a 0x66c0028527006a 0xcbc00383150032)))) (q (q (q (w 0xec000801d10e6 0x1c18a801d007a 0x24f400340038076 0x4618a8006801f) (w 0xbf429f80e10049 0x135c27c80d50086 0x311c008800f0082 0x309c3cd401d800e)) (q (w 0x193c50781a50196 0x25e436c86970cc6 0x962a381010092 0x9420583f70479) (w 0x133400c8007000a 0xe22013c80f0a3a 0x1f1c3d083510056 0x147400c8101004e))) (q (q (w 0x362013c80f0a26 0x942058a0700ae 0x133401d829b0a7e 0x1e8c009877d000e) (w 0x1fcc00c851d0f92 0x92009c0050a26 0x1f2400984c90822 0x4400780270fe6)) (q (w 0x147426680050002 0x7440785130182 0xc01d80190bda 0x465a88006801f) (w 0x2adc2fd8a4709a5 0x207400586cd0052 0x58c0b489530122 0x2b340a1816709ba))))) (q (q (q (q (w 0x3c4398011005e 0xc289801d101e 0xec00380050002 0x17c43c780190202) (w 0x3943b840038032 0xc3b8400b8006 0x4601a8014801f 0xa0c514889504d9)) (q (w 0x1a5c1c4838d0696 0x2194270852d0db2 0x1c0028c470082 0x1940088203001a) (w 0x1fd406080070016 0x409e800f0a32 0x1fac042877c801b 0xd2c1418a29112a))) (q (q (w 0x1b6434b8389071a 0x10443284e10a5a 0x1f940038005188e 0x1e7c0108b188027) (w 0x1a5c1c68a0f0506 0x30b420580490db2 0x64003806507ee 0x21cc4a440158fca)) (q (w 0xd6c1a88c2b0f3e 0x1b6434b83890696 0x1fc400a87eb168e 0x1f9408f80050026) (w 0x343d98abb0a32 0x19400780110406 0x2c00180070002 0x126a001c00308ae)))) (q (q (w 0x170a001c0030002 0x1c00087db16a2 0x12f400f8974800b 0x2e038853d0986) (w 0x14cc535803101dd 0xb400480050016 0xc0d8864b0366 0x16003803b00ca)) (q (w 0xc002851910ed 0x1e00d8002800b 0x400380050191 0x5c00280030046) (w 0x86e70e7a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h53 h59 h92 h95 h111 h117 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2075306 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4154,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z910 82),(R (R Z1979 u47 47) u55 55),(R (R Z3118 u123 123) u128 128)⟩,⟨Z308,(R (R Z1181 u95 95) u119 119),(R u59 Z2190 59),Z3579⟩,⟨Z519,(R u92 Z1375 92),Z2369,Z3875⟩,⟨Z705,Z1551,Z2794,Z4034⟩⟩,⟨⟨(R u65 Z125 65),(R Z966 u81 81),Z2040,Z3317⟩,⟨Z350,Z1215,Z2233,Z3637⟩,⟨Z563,(R u92 Z1438 92),(R u127 (R u111 Z2425 111) 127),Z3914⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1739 98),(R (R Z2909 u119 119) u128 128),Z4056⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1048 u17 17) u53 53),Z2076,Z3375⟩,⟨Z402,(R Z1259 u17 17),Z2265,Z3729⟩,⟨Z613,(R (R Z1495 u95 95) u125 125),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3938⟩,⟨Z785,(R u98 Z1827 98),Z2977,Z4078⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1115 82),(R u98 Z2148 98),Z3465⟩,⟨(R u65 Z449 65),(R u18 Z1308 18),Z2329,Z3816⟩,⟨Z652,Z1529,Z2678,Z3964⟩,⟨Z814,(R u34 Z1910 34),(R u63 (R u59 Z3023 59) 63),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4158 u53 53) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z941 u17 17),(R Z2007 u119 119),(R (R Z3199 u61 61) u64 64)⟩,⟨Z315,Z1190,(R u111 Z2203 111),Z3596⟩,⟨Z530,(R u92 Z1423 92),Z2375,Z3896⟩,⟨Z713,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z2802 u114 114) u117 117),Z4040⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z986 18),Z2053,Z3323⟩,⟨Z377,Z1222,Z2241,Z3644⟩,⟨Z574,(R u92 Z1442 92),Z2435,Z3918⟩,⟨(R u111 Z754 111),Z1779,(R u59 Z2915 59),Z4062⟩⟩,⟨⟨(R u1 Z195 1),Z1063,Z2096,Z3399⟩,⟨(R u1 Z408 1),Z1267,Z2269,Z3745⟩,⟨Z621,(R (R Z1499 u95 95) u125 125),Z2623,Z3945⟩,⟨Z790,(R u98 Z1837 98),Z2994,Z4108⟩⟩,⟨⟨(R Z272 u2 2),Z1126,(R u98 Z2157 98),Z3495⟩,⟨Z459,(R u82 Z1323 82),Z2333,Z3830⟩,⟨Z664,Z1534,Z2682,Z3970⟩,⟨Z818,(R u34 Z1923 34),(R u63 (R u59 Z3030 59) 63),(R (R Z4128 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4162,(R u1 Z99 1),(R u1 Z99 1)⟩,Z952,Z2019,Z3221⟩,⟨Z319,Z1197,(R Z2220 u123 123),Z3616⟩,⟨Z547,(R u92 Z1427 92),Z2379,Z3902⟩,⟨Z719,Z1646,(R (R Z2881 u55 55) u64 64),Z4046⟩⟩,⟨⟨Z146,(R u92 (R u82 Z1007 82) 92),Z2057,Z3328⟩,⟨Z383,Z1227,Z2253,Z3686⟩,⟨(R u92 Z594 92),Z1455,(R (R Z2460 u47 47) u64 64),Z3925⟩,⟨Z777,(R Z1793 u97 97),Z2947,Z4068⟩⟩,⟨⟨(R u1 Z212 1),Z1076,(R u34 Z2119 34),Z3445⟩,⟨(R u1 Z423 1),Z1274,(R (R Z2299 u47 47) u61 61),Z3760⟩,⟨Z630,Z1504,(R (R Z2642 u119 119) u123 123),Z3951⟩,⟨Z795,Z1850,Z3003,Z4112⟩⟩,⟨⟨Z287,(R (R Z1153 u31 31) u55 55),(R u98 Z2163 98),Z3536⟩,⟨Z497,(R u82 Z1332 82),Z2345,Z3849⟩,⟨Z670,Z1539,(R Z2695 u114 114),(R (R Z3976 u53 53) u117 117)⟩,⟨Z825,(R u98 Z1943 98),(R u63 (R u59 Z3037 59) 63),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4166,(R u65 Z115 65),(R u65 Z115 65)⟩,Z962,Z2026,(R (R Z3225 u125 125) u128 128)⟩,⟨Z333,Z1211,Z2228,Z3620⟩,⟨Z558,(R u92 Z1432 92),(R u127 (R u111 Z2418 111) 127),Z3908⟩,⟨Z723,(R u34 Z1723 34),Z2901,Z4050⟩⟩,⟨⟨Z174,(R u82 Z1012 82),Z2061,Z3339⟩,⟨Z397,Z1231,Z2258,Z3703⟩,⟨(R u92 Z605 92),(R (R Z1473 u31 31) u61 61),(R u111 Z2466 111),Z3931⟩,⟨Z781,(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125),(R (R Z4074 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1108 82),(R u34 Z2131 34),Z3460⟩,⟨(R u65 Z441 65),(R Z1285 u81 81),(R u111 Z2306 111),Z3764⟩,⟨Z634,Z1515,Z2647,Z3957⟩,⟨Z806,(R (R Z1899 u97 97) u117 117),(R Z3015 u114 114),Z4118⟩⟩,⟨⟨(R Z298 u66 66),Z1167,(R u59 Z2178 59),Z3560⟩,⟨Z512,(R u59 Z1361 59),Z2363,Z3866⟩,⟨Z695,Z1545,Z2753,Z4017⟩,⟨(R u18 Z890 18),(R u98 Z1950 98),Z3111,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4155,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1982 u47 47) u55 55),Z3177⟩,⟨Z309,Z1182,(R u111 Z2197 111),Z3589⟩,⟨Z524,Z1381,Z2370,Z3879⟩,⟨Z707,Z1552,Z2795,Z4035⟩⟩,⟨⟨(R u65 Z126 65),(R Z967 u81 81),Z2043,Z3318⟩,⟨Z351,Z1216,Z2235,Z3639⟩,⟨Z564,(R u92 Z1439 92),(R u127 (R u111 Z2427 111) 127),Z3915⟩,⟨(R (R Z748 u31 31) u47 47),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2910 u119 119) u128 128),Z4059⟩⟩,⟨⟨(R Z191 u66 66),Z1051,Z2083,Z3380⟩,⟨Z403,(R Z1260 u17 17),Z2266,Z3733⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),Z2594,Z3939⟩,⟨Z786,(R u98 Z1828 98),Z2978,Z4103⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1119 82),(R u98 Z2151 98),Z3467⟩,⟨(R u65 Z450 65),(R u92 (R u82 Z1316 82) 92),Z2330,Z3823⟩,⟨Z654,Z1530,Z2679,Z3965⟩,⟨Z815,(R u34 Z1917 34),(R u63 (R u59 Z3024 59) 63),Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z4159 u53 53) u117 117),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z948,Z2011,(R (R Z3200 u61 61) u64 64)⟩,⟨Z316,Z1191,(R u111 Z2207 111),Z3613⟩,⟨Z531,(R u92 Z1424 92),Z2376,Z3897⟩,⟨Z716,(R (R Z1630 u31 31) u64 64),(R (R Z2804 u114 114) u117 117),Z4041⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z997 82),Z2054,Z3324⟩,⟨Z378,Z1223,Z2242,Z3651⟩,⟨(R Z588 u28 28),(R u92 Z1444 92),(R (R Z2456 u47 47) u64 64),Z3919⟩,⟨(R u111 Z757 111),Z1780,Z2922,Z4063⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1071 u81 81) u117 117),Z2106,Z3412⟩,⟨(R u1 Z411 1),Z1268,Z2275,Z3756⟩,⟨Z622,Z1500,Z2624,Z3946⟩,⟨Z792,(R u98 Z1838 98),Z2995,(R (R Z4109 u53 53) u117 117)⟩⟩,⟨⟨Z275,Z1129,(R u98 Z2158 98),Z3496⟩,⟨Z471,(R u92 (R u82 Z1325 82) 92),Z2339,Z3831⟩,⟨Z666,Z1535,Z2690,Z3971⟩,⟨Z819,(R u34 Z1924 34),(R u63 (R u59 Z3031 59) 63),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4163,(R u1 Z102 1),(R u1 Z102 1)⟩,Z953,Z2020,Z3222⟩,⟨Z320,Z1200,Z2223,Z3617⟩,⟨Z548,(R u92 Z1428 92),(R u127 (R u111 Z2411 111) 127),Z3903⟩,⟨Z720,(R u92 Z1649 92),(R (R Z2883 u55 55) u64 64),Z4047⟩⟩,⟨⟨Z159,(R u82 Z1009 82),Z2058,Z3333⟩,⟨Z388,Z1228,Z2254,Z3688⟩,⟨(R u92 Z597 92),(R (R Z1469 u31 31) u61 61),(R u111 Z2462 111),Z3928⟩,⟨Z778,(R Z1795 u97 97),Z2948,Z4069⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1095 18),(R u34 Z2125 34),Z3452⟩,⟨(R u1 Z426 1),Z1277,(R (R Z2300 u47 47) u61 61),Z3761⟩,⟨Z631,Z1510,(R Z2644 u123 123),Z3952⟩,⟨Z796,Z1852,Z3004,Z4113⟩⟩,⟨⟨Z288,(R (R Z1154 u31 31) u55 55),Z2166,Z3540⟩,⟨Z498,(R u82 Z1334 82),Z2354,Z3854⟩,⟨Z671,Z1540,(R Z2696 u114 114),Z3977⟩,⟨Z826,(R u98 Z1944 98),Z3071,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4167,(R u65 Z116 65),(R u65 Z116 65)⟩,Z963,Z2028,(R (R Z3226 u125 125) u128 128)⟩,⟨Z334,Z1212,Z2229,Z3632⟩,⟨Z559,(R u92 Z1433 92),(R u127 (R u111 Z2420 111) 127),Z3909⟩,⟨Z724,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2904,Z4053⟩⟩,⟨⟨Z176,Z1023,Z2062,Z3341⟩,⟨Z399,Z1234,Z2259,Z3706⟩,⟨(R u92 Z607 92),Z1478,(R u111 Z2470 111),Z3934⟩,⟨Z782,(R u34 Z1810 34),(R (R Z2961 u123 123) u125 125),Z4075⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1109 82),(R u34 Z2132 34),Z3462⟩,⟨(R u65 Z443 65),(R Z1286 u81 81),Z2309,Z3794⟩,⟨Z643,Z1516,Z2652,Z3958⟩,⟨Z808,(R (R Z1903 u97 97) u117 117),(R Z3016 u114 114),(R (R Z4119 u53 53) u117 117)⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1177 u95 95) u119 119),(R u59 Z2180 59),Z3561⟩,⟨Z513,(R (R Z1362 u28 28) u31 31),Z2365,Z3868⟩,⟨Z700,Z1546,(R (R Z2776 u50 50) u53 53),Z4019⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1955,(R u92 Z3112 92),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4156,(R u65 Z24 65),(R u65 Z24 65)⟩,Z917,(R (R Z1983 u47 47) u55 55),Z3197⟩,⟨Z310,Z1184,Z2200,Z3591⟩,⟨Z525,(R (R Z1393 u95 95) u123 123),Z2371,Z3881⟩,⟨Z709,Z1606,Z2799,Z4038⟩⟩,⟨⟨(R u65 Z127 65),Z970,Z2051,Z3319⟩,⟨Z353,Z1217,Z2236,Z3641⟩,⟨Z565,(R u92 Z1440 92),(R u127 (R u111 Z2428 111) 127),Z3916⟩,⟨(R (R Z749 u31 31) u47 47),Z1746,(R Z2911 u128 128),(R (R Z4060 u53 53) u117 117)⟩⟩,⟨⟨(R Z193 u66 66),Z1052,(R Z2088 u33 33),Z3395⟩,⟨Z404,Z1262,Z2267,Z3735⟩,⟨Z619,(R (R Z1497 u95 95) u125 125),(R u59 Z2603 59),Z3940⟩,⟨Z787,(R u98 Z1829 98),(R Z2989 u50 50),Z4104⟩⟩,⟨⟨Z244,(R u82 Z1120 82),(R u98 Z2152 98),Z3488⟩,⟨(R u65 Z452 65),(R u82 Z1319 82),Z2331,Z3826⟩,⟨Z656,Z1532,Z2680,Z3966⟩,⟨Z816,(R u34 Z1918 34),(R u63 (R u59 Z3025 59) 63),Z4124⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4160 u53 53) u117 117),Z88,Z88⟩,Z950,Z2013,(R (R Z3201 u61 61) u64 64)⟩,⟨Z317,Z1192,(R u111 Z2209 111),Z3614⟩,⟨Z542,(R u92 Z1425 92),Z2377,Z3900⟩,⟨Z717,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2859,Z4044⟩⟩,⟨⟨Z139,(R u92 (R u82 Z998 82) 92),Z2055,Z3325⟩,⟨Z381,Z1224,Z2247,Z3680⟩,⟨(R Z590 u28 28),(R u92 Z1446 92),(R (R Z2458 u47 47) u64 64),Z3923⟩,⟨(R u111 Z759 111),Z1791,(R u59 Z2928 59),Z4064⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1072 u81 81) u117 117),(R Z2112 u97 97),Z3434⟩,⟨(R u1 Z417 1),Z1271,Z2276,Z3758⟩,⟨Z625,Z1501,Z2636,Z3949⟩,⟨Z793,(R u98 Z1839 98),Z2997,Z4110⟩⟩,⟨⟨Z276,Z1132,(R u98 Z2160 98),Z3500⟩,⟨(R Z483 u2 2),(R u92 (R u82 Z1328 82) 92),Z2341,Z3832⟩,⟨Z667,Z1536,Z2691,Z3972⟩,⟨Z820,(R u98 Z1937 98),(R u63 (R u59 Z3035 59) 63),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4164,(R u1 Z103 1),(R u1 Z103 1)⟩,Z960,Z2021,Z3223⟩,⟨Z329,Z1202,Z2224,Z3618⟩,⟨Z554,(R u92 Z1429 92),(R u127 (R u111 Z2414 111) 127),Z3906⟩,⟨Z721,(R (R Z1656 u95 95) u128 128),(R (R Z2884 u55 55) u64 64),Z4048⟩⟩,⟨⟨(R Z165 u2 2),(R u92 (R u82 Z1010 82) 92),Z2059,Z3335⟩,⟨Z392,Z1229,Z2255,Z3690⟩,⟨(R u92 Z599 92),(R (R Z1470 u31 31) u61 61),(R u111 Z2463 111),Z3929⟩,⟨Z779,Z1799,Z2958,Z4070⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1103 82),(R u34 Z2126 34),Z3456⟩,⟨(R u65 Z437 65),Z1280,(R (R Z2302 u47 47) u61 61),Z3762⟩,⟨Z632,Z1512,(R (R Z2645 u119 119) u123 123),Z3955⟩,⟨Z797,Z1854,Z3010,Z4114⟩⟩,⟨⟨Z293,(R (R Z1155 u31 31) u55 55),Z2170,Z3542⟩,⟨(R Z509 u66 66),Z1341,Z2355,Z3860⟩,⟨Z693,Z1541,(R Z2697 u114 114),Z3979⟩,⟨Z827,(R u98 Z1948 98),(R u59 Z3074 59),(R (R Z4136 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z964 u81 81),Z2031,(R (R Z3227 u125 125) u128 128)⟩,⟨Z345,Z1213,Z2230,Z3633⟩,⟨Z560,(R u92 Z1436 92),(R u127 (R u111 Z2422 111) 127),Z3912⟩,⟨Z735,(R u98 Z1735 98),(R (R Z2906 u119 119) u128 128),Z4054⟩⟩,⟨⟨Z185,Z1025,Z2064,Z3353⟩,⟨Z400,Z1235,Z2261,Z3725⟩,⟨(R u92 Z608 92),Z1479,(R Z2487 u128 128),(R (R Z3935 u53 53) u117 117)⟩,⟨Z783,(R u34 Z1814 34),(R (R Z2964 u123 123) u125 125),Z4076⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1113 82),(R u34 Z2137 34),Z3463⟩,⟨(R u65 Z446 65),(R u18 Z1297 18),(R u111 Z2315 111),Z3800⟩,⟨Z647,Z1527,Z2665,Z3959⟩,⟨Z809,(R (R Z1904 u97 97) u117 117),(R Z3017 u114 114),Z4120⟩⟩,⟨⟨Z300,(R (R Z1179 u95 95) u119 119),(R u59 Z2184 59),Z3575⟩,⟨Z517,(R u92 Z1369 92),Z2367,Z3873⟩,⟨Z701,Z1547,(R (R Z2778 u50 50) u53 53),(R (R Z4029 u53 53) u117 117)⟩,⟨(R u82 Z906 82),Z1958,(R u92 Z3113 92),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4157,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,(R (R Z1984 u47 47) u55 55),(R (R Z3198 u61 61) u64 64)⟩,⟨Z314,Z1187,(R u111 Z2201 111),Z3595⟩,⟨Z529,(R u92 Z1421 92),Z2374,Z3895⟩,⟨Z711,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z2801 u114 114) u117 117),Z4039⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z973 18),Z2052,Z3321⟩,⟨Z375,Z1218,Z2240,Z3642⟩,⟨Z569,(R u92 Z1441 92),(R u111 Z2430 111),Z3917⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1770 u33 33),Z2912,Z4061⟩⟩,⟨⟨Z194,Z1057,Z2093,Z3397⟩,⟨Z405,Z1265,Z2268,Z3741⟩,⟨Z620,(R Z1498 u125 125),(R u59 Z2614 59),Z3944⟩,⟨Z789,(R u98 Z1836 98),Z2992,Z4105⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1121 82),(R u98 Z2154 98),Z3491⟩,⟨Z455,(R u82 Z1322 82),Z2332,Z3829⟩,⟨Z663,Z1533,Z2681,Z3969⟩,⟨Z817,(R u34 Z1922 34),(R u63 (R u59 Z3029 59) 63),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z4161 u53 53) u117 117),(R u1 Z91 1),(R u1 Z91 1)⟩,Z951,Z2016,Z3220⟩,⟨Z318,Z1196,(R u111 Z2214 111),Z3615⟩,⟨Z546,(R u92 Z1426 92),Z2378,Z3901⟩,⟨Z718,(R u92 Z1643 92),(R (R Z2880 u55 55) u64 64),(R (R Z4045 u53 53) u117 117)⟩⟩,⟨⟨Z141,(R u82 Z1000 82),Z2056,Z3327⟩,⟨Z382,Z1226,Z2252,Z3684⟩,⟨(R Z591 u28 28),Z1447,(R (R Z2459 u47 47) u64 64),Z3924⟩,⟨(R u111 Z763 111),Z1792,Z2946,Z4067⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1074 u81 81) u117 117),Z2117,Z3439⟩,⟨(R u1 Z421 1),Z1273,Z2285,Z3759⟩,⟨Z628,Z1503,(R (R Z2641 u119 119) u123 123),Z3950⟩,⟨Z794,(R u98 Z1841 98),Z2998,Z4111⟩⟩,⟨⟨Z281,Z1135,(R u98 Z2161 98),Z3517⟩,⟨Z486,(R u92 (R u82 Z1329 82) 92),Z2343,Z3848⟩,⟨Z668,Z1538,Z2693,Z3975⟩,⟨Z821,(R u98 Z1942 98),(R u63 (R u59 Z3036 59) 63),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4165,(R u1 Z104 1),(R u1 Z104 1)⟩,Z961,Z2025,(R (R Z3224 u125 125) u128 128)⟩,⟨Z332,Z1210,Z2227,Z3619⟩,⟨Z555,(R u92 Z1430 92),(R u127 (R u111 Z2416 111) 127),Z3907⟩,⟨Z722,(R u34 Z1719 34),Z2897,Z4049⟩⟩,⟨⟨Z172,(R u92 (R u82 Z1011 82) 92),Z2060,Z3337⟩,⟨Z394,Z1230,Z2257,Z3697⟩,⟨(R u92 Z603 92),(R (R Z1471 u31 31) u61 61),(R u111 Z2465 111),Z3930⟩,⟨Z780,(R u34 Z1801 34),(R (R Z2959 u123 123) u125 125),Z4073⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1107 82),(R u34 Z2128 34),Z3458⟩,⟨(R u65 Z440 65),(R Z1282 u81 81),(R u111 Z2303 111),Z3763⟩,⟨Z633,Z1513,(R (R Z2646 u119 119) u123 123),(R (R Z3956 u53 53) u117 117)⟩,⟨Z804,Z1867,(R Z3013 u114 114),Z4115⟩⟩,⟨⟨(R Z296 u66 66),Z1161,(R u59 Z2173 59),Z3543⟩,⟨(R Z510 u66 66),(R u59 Z1357 59),Z2361,Z3861⟩,⟨Z694,Z1542,(R Z2699 u114 114),Z3980⟩,⟨Z828,(R u98 Z1949 98),(R (R Z3097 u28 28) u64 64),Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z965 u81 81),Z2034,(R Z3229 u128 128)⟩,⟨Z348,Z1214,Z2232,Z3635⟩,⟨Z561,(R u92 Z1437 92),(R u127 (R u111 Z2424 111) 127),(R (R Z3913 u53 53) u117 117)⟩,⟨(R Z746 u47 47),(R u98 Z1736 98),(R (R Z2907 u119 119) u128 128),Z4055⟩⟩,⟨⟨Z187,Z1037,Z2070,Z3372⟩,⟨Z401,Z1236,Z2262,Z3726⟩,⟨(R u92 Z610 92),Z1481,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3936⟩,⟨Z784,(R u98 Z1826 98),Z2965,Z4077⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1114 82),(R u98 Z2145 98),Z3464⟩,⟨(R u65 Z447 65),(R u18 Z1306 18),(R Z2327 u125 125),Z3813⟩,⟨Z650,Z1528,(R Z2671 u50 50),Z3960⟩,⟨Z811,(R u34 Z1906 34),(R u63 (R u59 Z3019 59) 63),Z4121⟩⟩,⟨⟨Z302,(R (R Z1180 u95 95) u119 119),(R u59 Z2186 59),Z3578⟩,⟨Z518,(R u92 Z1370 92),Z2368,Z3874⟩,⟨Z704,Z1548,Z2793,Z4030⟩,⟨(R u82 Z907 82),Z1962,(R u92 Z3117 92),(R (R Z4153 u53 53) u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
