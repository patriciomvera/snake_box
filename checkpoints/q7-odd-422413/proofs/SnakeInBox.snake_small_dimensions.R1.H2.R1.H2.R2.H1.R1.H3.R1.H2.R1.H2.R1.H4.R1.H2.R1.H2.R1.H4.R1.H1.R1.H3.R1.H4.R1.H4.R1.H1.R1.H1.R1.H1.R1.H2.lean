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
private def s2095307 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16912449603) (lf 155655) (lf 155655)) (lf 10805780625) (lf 14832836821) (lf 3162371)) (node (lf 43433863667727) (lf 32439284424723) (lf 104576584825608357357961242) (lf 3547567)) (node (lf 118207768879251) (lf 33539064504349) (lf 12987084341976450695200) (lf 3219847)) (node (lf 8043618172539944263818) (lf 99740291233316286277107722) (lf 2023543) (lf 117658348077086))) (node (node (node (lf 9597689991) (lf 123159932829786) (lf 9597689991) (lf 9597689991)) (lf 1433767) (lf 103367511432038939215151126) (lf 3178773)) (node (lf 7600770206283894702214) (lf 1499191) (lf 53332555817037) (lf 3539279)) (node (lf 7896026205551489900690) (lf 4228309023) (lf 16577749159) (lf 86871082516496)) (node (lf 1302559) (lf 12322920488879339946054) (lf 113643749955258445950943320) (lf 102266258800686))) (node (node (node (lf 5033287691) (lf 138554169589866) (lf 5033287691) (lf 5033287691)) (lf 90068884532266470469812234) (lf 66526426882073) (lf 3195173)) (node (lf 10134659219) (lf 1107986125593821334) (lf 139103322218653) (lf 3318163)) (node (lf 32437673631771) (lf 696393) (lf 15772442827) (lf 95667712540696)) (node (lf 122606352326799) (lf 1695889) (lf 2072701) (lf 117659958689846))) (node (node (lf 24740957921293) (lf 61026049810471) (lf 123709622395033) (lf 3309875)) (node (lf 116558702747794) (lf 33539064487979) (lf 6375989279) (lf 3391851)) (node (lf 102815008792731) (lf 7896134315035445444742) (lf 1108019665061036242) (lf 102265050841116)) (node (lf 53328528777233) (lf 120410953375891) (lf 1056863) (lf 16241868858)))) (node (node (node (node (lf 1597575) (lf 123159127523406) (lf 1597575) (lf 1597575)) (lf 8264866511433774596240) (lf 16443416725) (lf 3260675)) (node (lf 87420906365063) (lf 133603213631667) (lf 122610379350171) (lf 3342661)) (node (lf 100615582834823) (lf 68723570860061) (lf 15101321377) (lf 3441021)) (node (lf 33537051025429) (lf 129207314768011) (lf 16712130803) (lf 16241639454))) (node (node (node (lf 11208351879) (lf 136354072559706) (lf 11208351879) (lf 11208351879)) (lf 100617059360903) (lf 122609976631495) (lf 3490073)) (node (lf 1187857) (lf 65424633258023) (lf 68725987057749) (lf 3342675)) (node (lf 1253401) (lf 12617973920) (lf 16510632102) (lf 9664225296)) (node (lf 52228882915343) (lf 100949364644899552838074382) (lf 136905641107641) (lf 117659421818926))) (node (node (lf 9597722763) (lf 129205167022219) (lf 66526963769369) (lf 3211559)) (node (lf 12013723795) (lf 66524279136281) (lf 1135030266232520860) (lf 3473761)) (node (lf 50029725442059) (lf 14228717762) (lf 129207784521898) (lf 13087473688)) (node (lf 999887088878043278) (lf 1843345) (lf 14020102025499227619388) (lf 128655075131446))) (node (node (lf 10470162573) (lf 91277957943850287122169870) (lf 9150562459341049888920) (lf 3424567)) (node (lf 47830836387863) (lf 94905178124558541550665770) (lf 15101321375) (lf 3244399)) (node (lf 102814874558603) (lf 1646791) (lf 1108019114164240562) (lf 119857237147676)) (node (lf 10805829789) (lf 8929188018558074372242) (lf 1007711) (lf 13826023502)))) (node (node (node (node (lf 106662426919046) (lf 138552290541646) (lf 106662426919046) (lf 106662426919046)) (lf 811043) (lf 48934106587159) (lf 3449251)) (node (lf 96217938911371) (lf 133053390700723) (lf 999920078253867210) (lf 3342663)) (node (lf 118208171532435) (lf 16980091067) (lf 1859683) (lf 3383707)) (node (lf 121506840682651) (lf 1053962173196812426) (lf 16577880279) (lf 12214255651))) (node (node (node (lf 13356032135) (lf 16242180192) (lf 13356032135) (lf 13356032135)) (lf 1515687) (lf 9076770979996205891734) (lf 3522845)) (node (lf 1204243) (lf 93696104730989123407855638) (lf 123709890978005) (lf 3424599)) (node (lf 119307817394327) (lf 581699) (lf 197919140249672) (lf 119856431841296)) (node (lf 86441664369572614550798350) (lf 13893165199) (lf 136905708208312) (lf 128654538260526))) (node (node (lf 10403045515) (lf 128655344099466) (lf 136904298930391) (lf 3408175)) (node (lf 14161436819) (lf 12416639129) (lf 6510338139) (lf 3162467)) (node (lf 32437673615371) (lf 12027628456416746422278) (lf 7449960495) (lf 123155503644696)) (node (lf 18144022470681) (lf 50033618214931) (lf 16980549853) (lf 12482797626))) (node (node (lf 43431850270727) (lf 11745444006) (lf 67626206978131) (lf 3359035)) (node (lf 47830836371475) (lf 103916399648939) (lf 14967038159) (lf 3342709)) (node (lf 120407194820755) (lf 50033081294923) (lf 13724936101521842143284) (lf 136349911810076)) (node (lf 10805829777) (lf 5704933397) (lf 909375) (lf 14631329882)))) (node (node (node (node (lf 1543626759) (lf 128657222615126) (lf 1543626759) (lf 1543626759)) (lf 1324083581831888902) (lf 47834326425623) (lf 3383707)) (node (lf 113810124955783) (lf 4094074931) (lf 990912328639266970) (lf 3408207)) (node (lf 118209782210711) (lf 4228341815) (lf 827491) (lf 3506559)) (node (lf 8117414157133615939732) (lf 61028197556295) (lf 16577650871) (lf 15033172003))) (node (node (node (lf 110511187435657) (lf 1982565) (lf 110511187435657) (lf 110511187435657)) (lf 32438747504683) (lf 53332287348821) (lf 3473695)) (node (lf 5570224147) (lf 828762948696850582) (lf 121510733455517) (lf 3391835)) (node (lf 7969822190145161576584) (lf 1630403) (lf 13355992209000575549514) (lf 136349106503696)) (node (lf 88521357615247) (lf 15101190345) (lf 8389615675) (lf 102266795671606))) (node (node (lf 13624369291) (lf 26941189349415) (lf 136904298930389) (lf 3522863)) (node (lf 10182981059645284720658) (lf 2039993) (lf 6376087631) (lf 3211625)) (node (lf 50031738707979) (lf 13490512007) (lf 134706483716307) (lf 138548666662936)) (node (lf 53328528793625) (lf 133605092925651) (lf 139104597278908) (lf 119859250413626))) (node (node (lf 25840603750411) (lf 26941189365777) (lf 50033349713947) (lf 3506491)) (node (lf 47832447049751) (lf 103366643826842) (lf 1843297) (lf 3449251)) (node (lf 120409073868947) (lf 58829979639883) (lf 138555110105330) (lf 102265185058846)) (node (lf 123705863938201) (lf 14564368595) (lf 2015454) (lf 15705071722))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16913031292) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863905425) (lf 16443449557) (lf 3187075)) (node (lf 81605370723237347941498886) (lf 11289650596080848748562) (lf 104576584825608357357895706) (lf 3178821)) (node (lf 87421443301511) (lf 68723570860085) (lf 12987084341976450662432) (lf 3375485)) (node (lf 8043618171440365453450) (lf 129207314800843) (lf 8121147479) (lf 119857371365406))) (node (node (node (lf 10134560903) (lf 14630559834) (lf 10134560903) (lf 10134560903)) (lf 12282290311) (lf 103367511432038939215052822) (lf 3293463)) (node (lf 7600842263877932630150) (lf 31339772796967) (lf 68725987057755) (lf 3162451)) (node (lf 7896026202252887867526) (lf 4228243487) (lf 15235342503) (lf 95667175669776)) (node (lf 18144022454287) (lf 12322848423038629232654) (lf 113643749955258445950812216) (lf 11677491246))) (node (node (node (lf 5033385995) (lf 16644980856) (lf 5033385995) (lf 5033385995)) (lf 102816082649227) (lf 66526963769429) (lf 3260709)) (node (lf 12013707411) (lf 1515577) (lf 139103053717661) (lf 3375457)) (node (lf 50029859676187) (lf 11953940565911115726914) (lf 15772442795) (lf 100065759117336)) (node (lf 122606218043535) (lf 1843401) (lf 68727732084829) (lf 119858981978166))) (node (node (lf 42333143965709) (lf 61026049777679) (lf 136903761928345) (lf 3326259)) (node (lf 1237015) (lf 33539064422427) (lf 15101321435) (lf 3457387)) (node (lf 120407194837147) (lf 1646665) (lf 1108019665061036210) (lf 10469531676)) (node (lf 53328528744465) (lf 133605092909203) (lf 1056831) (lf 136351925076026)))) (node (node (node (node (lf 1204363) (lf 128656685744206) (lf 1204363) (lf 1204363)) (lf 319523) (lf 9003002018649834406036) (lf 3293443)) (node (lf 96216999387271) (lf 133602945163411) (lf 121510733439131) (lf 3162439)) (node (lf 118207768879239) (lf 68723570745373) (lf 15101305049) (lf 3506557)) (node (lf 51129237069845) (lf 1053962173398212802) (lf 2040055) (lf 136350046027806))) (node (node (node (lf 13355835527) (lf 138553095848026) (lf 13355835527) (lf 13355835527)) (lf 12282355879) (lf 135804116164759) (lf 3522841)) (node (lf 9731956877) (lf 65424633258007) (lf 68725987057741) (lf 3391829)) (node (lf 84628054252200188107210772) (lf 1540256) (lf 15168225446) (lf 13087408144)) (node (lf 52228882882575) (lf 13893198023) (lf 136905708437720) (lf 119858445107246))) (node (node (lf 10403029131) (lf 102266259726474) (lf 123709622509781) (lf 3309863)) (node (lf 14161207443) (lf 1515703) (lf 1135028616763703452) (lf 3490145)) (node (lf 50031738724379) (lf 1630279) (lf 2072811) (lf 113259898847256)) (node (lf 999887088878010510) (lf 123159128375440) (lf 114852675792889672658288700) (lf 16241836086))) (node (node (lf 1171471) (lf 91277957943850287122137102) (lf 9150593986187843141784) (lf 3473719)) (node (lf 30238247673863) (lf 94905178124558541550665754) (lf 14967070935) (lf 3285391)) (node (lf 120407060603019) (lf 14564270279) (lf 2007157) (lf 123155772080156)) (node (lf 123705863954589) (lf 8929206032956583854226) (lf 1007679) (lf 14362001475)))) (node (node (node (node (lf 1105927) (lf 119861129461846) (lf 1105927) (lf 1105927)) (lf 1315106070263595042) (lf 65426915254343) (lf 3482023)) (node (lf 113810124955787) (lf 133053122240658) (lf 8191345281055680184474) (lf 3162443)) (node (lf 118209782145171) (lf 139100906021021) (lf 1594329250314862626) (lf 3408255)) (node (lf 103914386186381) (lf 6241755211) (lf 16577880247) (lf 12482723875))) (node (node (node (lf 13745036271623) (lf 136354475212896) (lf 13745036271623) (lf 13745036271623)) (lf 1515657) (lf 9076798002144061472918) (lf 3359007)) (node (lf 1812111379) (lf 93696104703966975552176150) (lf 139103322218715) (lf 3490135)) (node (lf 101715094462601) (lf 614467) (lf 1925227) (lf 123154966773776)) (node (lf 86441664369572614550765582) (lf 14966972559) (lf 136905573990584) (lf 16241770542))) (node (node (lf 11476787339) (lf 3288703019) (lf 136903762043081) (lf 3440943)) (node (lf 15944596496403) (lf 16711622839) (lf 6510338135) (lf 3309923)) (node (lf 50029859659787) (lf 12027664485213765386246) (lf 7449731119) (lf 128653061865496)) (node (lf 18144022470673) (lf 12470386349580669698066) (lf 16980549821) (lf 13087752250))) (node (node (lf 25840603766799) (lf 11745443982) (lf 51133398278171) (lf 3391803)) (node (lf 47832446984211) (lf 103916399648923) (lf 14967038111) (lf 3252619)) (node (lf 102815008776331) (lf 43435877294091) (lf 139104933028083) (lf 138548935098396)) (node (lf 15100813471) (lf 7852499029) (lf 778303) (lf 15033172035)))) (node (node (node (node (lf 2617368583) (lf 16242098262) (lf 2617368583) (lf 2617368583)) (lf 1324087979878400006) (lf 65426781003799) (lf 3391755)) (node (lf 113811198697607) (lf 3557187605) (lf 999919527894007962) (lf 3440975)) (node (lf 118209782145159) (lf 4228341807) (lf 860261) (lf 3539327)) (node (lf 8117414157133615939724) (lf 43435743043599) (lf 2039929) (lf 1982499))) (node (node (node (lf 13490135177) (lf 16643981413) (lf 13490135177) (lf 13490135177)) (lf 32438747488267) (lf 53332287348809) (lf 3490079)) (node (lf 3422773267) (lf 1107986675685277862) (lf 139103053766813) (lf 3473755)) (node (lf 1269787) (lf 1663171) (lf 13355992209000575549482) (lf 138548129792016)) (node (lf 122606352326811) (lf 1695945) (lf 8255266907) (lf 12214362166))) (node (node (lf 13624500363) (lf 61026184060971) (lf 123709622493337) (lf 3178801)) (node (lf 10182981059645553156114) (lf 16711622809) (lf 6376087583) (lf 3309929)) (node (lf 85232590957988797898440714) (lf 14430101703) (lf 134706483716275) (lf 86871887822876)) (node (lf 53328528793617) (lf 133605361361107) (lf 1056891) (lf 123157785346106))) (node (node (lf 43433863536651) (lf 167129056116752) (lf 67626072694811) (lf 3522875)) (node (lf 84023517438318590189256710) (lf 103366643761306) (lf 53332555800609) (lf 3506553)) (node (lf 120409073868939) (lf 50033081278475) (lf 136355885498580) (lf 10603749406)) (node (lf 10805813393) (lf 14832804051) (lf 8658067577) (lf 1982531))))) (node (node (node (node (node (lf 1138823) (lf 117661569302606) (lf 1138823) (lf 1138823)) (lf 15100813465) (lf 14564368533) (lf 3195139)) (node (lf 87420906365067) (lf 11289668610479358230546) (lf 104576584825607806998102042) (lf 3195205)) (node (lf 100615985504407) (lf 33539064438813) (lf 15101321437) (lf 3391869)) (node (lf 8043618172539877081226) (lf 120410416439435) (lf 8121147447) (lf 123155906297886))) (node (node (node (lf 13355786375) (lf 128657491050586) (lf 13355786375) (lf 13355786375)) (lf 1499303) (lf 103367511432038389123694614) (lf 3375385)) (node (lf 7600842271574581174410) (lf 31339772698647) (lf 53332555816989) (lf 3277139)) (node (lf 7896026205551489900678) (lf 12685090977) (lf 16577519783) (lf 100065222246416)) (node (lf 17044242358287) (lf 12322920488879339945998) (lf 113643749955258445145505848) (lf 13087653934))) (node (node (node (lf 5033517067) (lf 16913416316) (lf 5033517067) (lf 5033517067)) (lf 129205167055019) (lf 53332287332377) (lf 3309861)) (node (lf 14161191059) (lf 31339772813337) (lf 1135030266232520916) (lf 3408225)) (node (lf 32437539397651) (lf 1745091) (lf 15772246187) (lf 102264782405656)) (node (lf 720663361889681550) (lf 15101141137) (lf 68727329235005) (lf 123157516910646))) (node (node (lf 9664831626) (lf 91276186993368266130636814) (lf 8265118743802991411352) (lf 3359031)) (node (lf 17044108140563) (lf 32439015923739) (lf 15101321431) (lf 3506539)) (node (lf 102814874558611) (lf 7047028807) (lf 1108019665060905138) (lf 113260167282716)) (node (lf 88521357631641) (lf 133605361344659) (lf 1007735) (lf 138550948364346)))) (node (node (node (node (lf 1597579) (lf 16242032718) (lf 1597579) (lf 1597579)) (lf 352291) (lf 1761367) (lf 3326211)) (node (lf 96217938927759) (lf 133603213598867) (lf 122610245066907) (lf 3211591)) (node (lf 118209782161559) (lf 11658900734476825231388) (lf 15101304993) (lf 3539325)) (node (lf 85837127663781805736230924) (lf 981897982089117834) (lf 16712130743) (lf 138549069316126))) (node (node (node (lf 11208417415) (lf 15033213024) (lf 11208417415) (lf 11208417415)) (lf 11745419399) (lf 9076798002144061571270) (lf 3244315)) (node (lf 10805715087) (lf 65424633159703) (lf 53332555702301) (lf 3359063)) (node (lf 84628054252200188107210760) (lf 1507488) (lf 16510402726) (lf 113259361976336)) (node (lf 86441664234464075638292494) (lf 13893197967) (lf 136905708437688) (lf 123156980039726))) (node (node (lf 11476770955) (lf 128655344124075) (lf 136903762043093) (lf 3162411)) (node (lf 12013756563) (lf 12416639129) (lf 1135030266232471708) (lf 3514795)) (node (lf 32437673615379) (lf 47834058006599) (lf 2064618) (lf 117657945423896)) (node (lf 999886538786652302) (lf 1728595) (lf 14020102025499227422780) (lf 136351656640566))) (node (node (lf 17043571204107) (lf 91277957943849737030778894) (lf 9150593986187708924056) (lf 3506487)) (node (lf 47832447000599) (lf 94905178124558541550600218) (lf 14967070927) (lf 3482023)) (node (lf 120409073885339) (lf 1777865) (lf 68727597867093) (lf 128653330300956)) (node (lf 88521357598865) (lf 1744981) (lf 974959) (lf 14362894422)))) (node (node (node (node (lf 1006706695) (lf 123159664394326) (lf 1006706695) (lf 1006706695)) (lf 1368103) (lf 48934106488855) (lf 3514795)) (node (lf 113811198697611) (lf 133053390676114) (lf 999920078253867162) (lf 3457357)) (node (lf 100615985488007) (lf 16980091037) (lf 16309379299) (lf 3441023)) (node (lf 121508719763613) (lf 1495245658989871116) (lf 2023639) (lf 14362001443))) (node (node (node (lf 40133852274697) (lf 138553498501216) (lf 40133852274697) (lf 40133852274697)) (lf 12349390984) (lf 9076798001593970114710) (lf 3408159)) (node (lf 3422724115) (lf 93696104730989123407757334) (lf 123709890977949) (lf 3539287)) (node (lf 6789122479188201341064) (lf 680003) (lf 61030076604459) (lf 128652524994576)) (node (lf 86441664369572064459407374) (lf 122609439662223) (lf 8389615723) (lf 136351119769646))) (node (node (lf 13624270987) (lf 4094042157) (lf 119311441666201) (lf 3457327)) (node (lf 29139004497941) (lf 136901614297241) (lf 6510338079) (lf 3342691)) (node (lf 50031738740763) (lf 13893181639) (lf 1648378493627121710) (lf 16241590296)) (node (lf 53328528793629) (lf 12470404363979179180050) (lf 139104664395965) (lf 113262180548666))) (node (node (lf 43432789811215) (lf 11745411214) (lf 51133398212635) (lf 3440955)) (node (lf 30238650327047) (lf 102816351084699) (lf 14966972575) (lf 3375481)) (node (lf 120407194820747) (lf 58829979623499) (lf 136905641320661) (lf 95668115193886)) (node (lf 88521223381137) (lf 7852433429) (lf 115457138689183988937637950) (lf 15033983072)))) (node (node (node (node (lf 4764852231) (lf 136353804124246) (lf 4764852231) (lf 4764852231)) (lf 12282355879) (lf 65426780905495) (lf 3457291)) (node (lf 113811198828687) (lf 7852171315) (lf 1810525) (lf 3457359)) (node (lf 6715326495144419672198) (lf 4228341791) (lf 958565) (lf 83572547584016)) (node (lf 8117414155484147122316) (lf 61028197556239) (lf 66528440393817) (lf 16643981347))) (node (node (node (lf 1138699) (lf 16242262122) (lf 1138699) (lf 1138699)) (lf 58827831894059) (lf 66526963769431) (lf 3522847)) (node (lf 5570256915) (lf 1107986675685277846) (lf 139103322218709) (lf 3490139)) (node (lf 17044376608787) (lf 1728707) (lf 13355992209000575352874) (lf 85772107743256)) (node (lf 88521357582479) (lf 1843407) (lf 8255266875) (lf 13087719478))) (node (node (lf 7453250302387237781643) (lf 61026184060967) (lf 136903762026649) (lf 3162419)) (node (lf 117108525670547) (lf 16711622809) (lf 6376054863) (lf 3342697)) (node (lf 87421711769747) (lf 13893165191) (lf 134706483585203) (lf 95667980976156)) (node (lf 18143888220177) (lf 120410819158163) (lf 1056887) (lf 12483076154))) (node (node (lf 25840603750407) (lf 1466419) (lf 67626072629275) (lf 3277117)) (node (lf 87421443301523) (lf 102816283967642) (lf 12987084341976450695256) (lf 3539321)) (node (lf 8043492070650799079562) (lf 58829174300683) (lf 138554908754132) (lf 13087522846)) (node (lf 123705863938193) (lf 16443416787) (lf 8658067553) (lf 1982659))))) (node (node (node (node (node (lf 1204359) (lf 119860592590926) (lf 1204359) (lf 1204359)) (lf 15100813457) (lf 16443482325) (lf 3227907)) (node (lf 96216999387275) (lf 102816619585683) (lf 122610379350227) (lf 3293509)) (node (lf 118208171548823) (lf 68723570860077) (lf 15101321433) (lf 3416479)) (node (lf 1286173) (lf 129206509461643) (lf 7986667575) (lf 128653464518686))) (node (node (node (lf 10134610055) (lf 16242131034) (lf 10134610055) (lf 10134610055)) (lf 1368199) (lf 122610110881943) (lf 3424537)) (node (lf 7600842271574581174406) (lf 30239992635415) (lf 68725718605853) (lf 3293523)) (node (lf 7896026205551422750854) (lf 1540280) (lf 16510632134) (lf 102264245534736)) (node (lf 34636696870935) (lf 12322920488879339913230) (lf 136905775554777) (lf 113261375242286))) (node (node (node (lf 80396297311661228071944203) (lf 138555109113976) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 129204361715851) (lf 66526963769417) (lf 3326245)) (node (lf 10403111059) (lf 66524279136309) (lf 1008927827197329564) (lf 3440993)) (node (lf 50029725442067) (lf 1745097) (lf 129207851638955) (lf 10201096216)) (node (lf 999887088878043286) (lf 1646737) (lf 14020102025499227619420) (lf 12214640694))) (node (node (lf 10470137994) (lf 91277957943850287122169894) (lf 9150593986187843240088) (lf 3408183)) (node (lf 30238650343447) (lf 67623924949019) (lf 15101321423) (lf 3539307)) (node (lf 120407060603027) (lf 4899528713) (lf 1099011914909499570) (lf 117658213859356)) (node (lf 88521357631633) (lf 8043744303020015894674) (lf 1007727) (lf 13825065027)))) (node (node (node (node (lf 1597587) (lf 136353267253326) (lf 1597587) (lf 1597587)) (lf 417827) (lf 65426915254355) (lf 3350935)) (node (lf 113811198713999) (lf 102266796662930) (lf 122610245001371) (lf 3260743)) (node (lf 100615985488019) (lf 12685107357) (lf 1013431976714764448) (lf 3359103)) (node (lf 103914654638235) (lf 1053955576127045770) (lf 2023667) (lf 11677319203))) (node (node (node (lf 13355901063) (lf 128657893703776) (lf 13355901063) (lf 13355901063)) (lf 12282290311) (lf 9076798002144061571222) (lf 3326235)) (node (lf 720655664502898824) (lf 93696104730989123407855654) (lf 68725987057693) (lf 3408215)) (node (lf 88520954929289) (lf 12617973920) (lf 135255098441894) (lf 117657408552976)) (node (lf 86441664369572614550798358) (lf 14966972615) (lf 1121531563521802424) (lf 11677769774))) (node (node (lf 13624254603) (lf 128654538793098) (lf 123709622509769) (lf 3309867)) (node (lf 14161240211) (lf 16711622839) (lf 1826911) (lf 3539297)) (node (lf 50029859659795) (lf 47834057990151) (lf 7449960527) (lf 119856968712216)) (node (lf 1318945) (lf 50033618231379) (lf 14020102025498824769596) (lf 138550679928886))) (node (node (lf 17043571204103) (lf 96218744414351) (lf 1794139) (lf 3522871)) (node (lf 30238650327059) (lf 94905178124557991190806554) (lf 14967070879) (lf 3309941)) (node (lf 102815008776339) (lf 1663051) (lf 68727597867061) (lf 16241623068)) (node (lf 10805829785) (lf 6241820755) (lf 974911) (lf 14630469699)))) (node (node (node (node (lf 4764803079) (lf 14362124374) (lf 4764803079) (lf 4764803079)) (lf 30239724199943) (lf 65426915254295) (lf 3547567)) (node (lf 96217938911367) (lf 3825639475) (lf 999920078253801626) (lf 3359055)) (node (lf 118208171532423) (lf 138551150198940) (lf 133056612294850) (lf 3473791)) (node (lf 8117288054694580748428) (lf 1695823) (lf 2023607) (lf 14630469667))) (node (node (node (lf 10268844169) (lf 15704342629) (lf 10268844169) (lf 10268844169)) (lf 1400875) (lf 1777753) (lf 3440927)) (node (lf 1812127763) (lf 93696104730988573316399126) (lf 139103053766869) (lf 3359067)) (node (lf 7969714099905612644488) (lf 811075) (lf 67627146371115) (lf 16241524752)) (node (lf 88521357615255) (lf 999912930287337614) (lf 8389615707) (lf 138550143057966))) (node (node (lf 11476885643) (lf 1433647) (lf 136903762043033) (lf 3506479)) (node (lf 46731190542357) (lf 1515673) (lf 6376087639) (lf 3178857)) (node (lf 50031738707987) (lf 14430052551) (lf 135806129692883) (lf 136349643374616)) (node (lf 18144022437905) (lf 120410953392339) (lf 16980353213) (lf 117660227125306))) (node (node (lf 43433863553039) (lf 96218677297294) (lf 67626206978075) (lf 3473723)) (node (lf 47830836371463) (lf 103366643826858) (lf 8265145767599913156766) (lf 3424633)) (node (lf 120409073901723) (lf 50032947060747) (lf 139104664576213) (lf 100066161770526)) (node (lf 10805813401) (lf 102762974726248130400632852) (lf 2023647) (lf 15704342595)))) (node (node (node (node (lf 4764917767) (lf 138552827412566) (lf 4764917767) (lf 4764917767)) (lf 11745419399) (lf 103367511432038939215151174) (lf 3244303)) (node (lf 6420178585566483398790) (lf 7852204085) (lf 53332555817045) (lf 3490127)) (node (lf 7895918115861830975622) (lf 4228309039) (lf 16577749191) (lf 85771570872336)) (node (lf 8117414157133615890572) (lf 61028197523471) (lf 66528305946681) (lf 100067235512366))) (node (node (node (lf 1812062219) (lf 136355146301546) (lf 1812062219) (lf 1812062219)) (lf 58827831861259) (lf 53332287348761) (lf 3178789)) (node (lf 5570453523) (lf 1107986675685179542) (lf 123709890928797) (lf 3539291)) (node (lf 17044376608779) (lf 1859779) (lf 109412288176132714901618730) (lf 86871619387416)) (node (lf 122606352326807) (lf 15101190289) (lf 8255135803) (lf 113261912113206))) (node (node (lf 15944059559947) (lf 25841409253391) (lf 136904298930377) (lf 3277107)) (node (lf 117108525703317) (lf 1531963) (lf 6376054815) (lf 3359083)) (node (lf 87421711769739) (lf 14430036103) (lf 133605898215603) (lf 100066027552796)) (node (lf 53328528777241) (lf 133605361377491) (lf 1056879) (lf 128655343566906))) (node (node (lf 43432789794823) (lf 32439284441139) (lf 104576584825608357357961290) (lf 3350935)) (node (lf 100615582834835) (lf 1548349) (lf 106390194929471084095537184) (lf 3187075)) (node (lf 8043618172539944263826) (lf 58829979607051) (lf 138555110105300) (lf 113260301500446)) (node (lf 15100813469) (lf 14295916693) (lf 8658034785) (lf 16644595832))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ca424c36d0691 0x1be432946338e22 0x213609d82f89097 0x149a427c6f90ded) (w 0x18cc37a48518a2a 0x1bdc37c86c690a7 0x215e2d1850310ab 0x17d242cc6330d85)) (q (w 0x1b0a30cc6190e1e 0x1c44387485b8e22 0x17d442ec6c30e1f 0x19c2430c50310bf) (w 0x1c3c37a46718e22 0x218e30b863c8e1f 0x17d2432c24504ed 0x185c38d48678e32))) (q (q (w 0x18e231ec63d0bea 0xeda434c6550dda 0x9143bc486b8696 0x16f43ec486d8eea) (w 0x5540d8486f8b76 0x1ed42c187a890e3 0x160c2c387cc90e7 0x20742c287c090eb)) (q (w 0x8f4134487790ea 0x21ee146801090f3 0x18fc32ec6ff0cb9 0x73243ec2130506) (w 0xc0c2e4487f8232 0x10ca440c5fb0ade 0x6c2441c36906da 0x39c0d9488590d2)))) (q (q (q (w 0x72a443c32103b2 0x2122444c4e903e6 0x138c24a850f07f2 0x22362b985649117) (w 0x223e38287070d89 0x722448c5950bf1 0x1fb40084893813a 0x1e7c04e87be912b)) (q (w 0x226636686ca912f 0x1a7a44dc6ed0d39 0x1844334469f8d9a 0x227e42c8500913b) (w 0x1e0a450c4d5035a 0xc643bc48a389ae 0x59c0b58010914b 0x22a638886b6914f))) (q (q (w 0x16dc3f248ab8d86 0x185433c48ad8fb2 0x19ce3838672915f 0x22bc35e48b18c6a) (w 0x1f4c45387d8915f 0x22ce3f88010914f 0x229c0b6816502d2 0x22d64548702914f)) (q (w 0x4245bc6c50a01 0x1f4c00848b98fea 0xd0c30786889177 0xee41a448bd8c8e) (w 0x22fe28784bd0773 0xd2238ac7150be9 0x22fc230c46108b6 0x12f41a448bf89ce))))) (q (q (q (q (w 0x230e11582709183 0x23161ef85910859 0xad232ac6130ca9 0x2c0bf48c78586) (w 0x137c402417f8302 0x13743c041818efe 0x12420c0c18109c2 0x1992464c33b067a)) (q (w 0x166415e48cb8e22 0x233e13e82ea919b 0xad4468c6150cd9 0x1be435848d38c76) (w 0x108c46bc63711ab 0x236e38886ac91b3 0x237640f8583108d 0x1efa46fc89d0c6d))) (q (q (w 0x1e02470c80f0b0a 0x42471c7770b0e 0x185c32c48e58f7a 0x108c46a869a8cb3) (w 0x161c3e7469b874e 0x23a611582c091cf 0x1f143e0843d0f99 0x23b646d86c291d7)) (q (w 0x18ea477c7070e09 0x160c419463b8c2a 0x1b2c28048f1902a 0x27413946158c2a) (w 0x23ce34183428d97 0x1f8a47ac4e90bf1 0x1e2a47bc7d70b06 0x1e2a47cc7810b06)))) (q (q (q (w 0x191a47dc7770b0a 0x17e2307c2130c1e 0x2440e446478b26 0x23fe07e81c691fb) (w 0x15cc2d7490182de 0x241618882f89207 0x241e17c805705ed 0x24263d682431171)) (q (w 0x242e04980910f4d 0x5dc0b9816f1165 0x243e1228270921b 0x24460b980910399) (w 0x244e19c833d0869 0x245604e84f50399 0x245e3e285851065 0x158a48cc6730ccd))) (q (q (w 0x139c2fc491b8ae6 0x247e1158274923b 0x1b0c34bc7110d2d 0x248e1e188c09243) (w 0x1abc492c7070d71 0x249e28a85688d5f 0x1e32494c5fb0f19 0x1fa4460492b9246)) (q (w 0x1f3a496c3bd0786 0x16aa497c7bd1246 0x24ce2c489318ae6 0xe9c49ac89b0c71) (w 0x17f42fd8832926f 0x1e142ff878a9273 0x24f6110852c9277 0x24fe3e285ff0f99)))))) (q (q (q (q (q (w 0x6ca334c84b0cd1 0x23640d9484b926e 0x1f7c2df88249283 0xc743d0486f90de) (w 0xc6c3bc49438eea 0x1dfa4a1c9430646 0x1e0234dc7810d36 0x136c40948a39146)) (q (w 0x1242451c8a309be 0x8ac2964385870a 0x1dfc2a78786928b 0x108c1d38804928f) (w 0x184430986b10d3a 0x1a6c0d986370c72 0x1a6e3d280108c27 0x1a762cc89130021))) (q (q (w 0x2082358c7e90021 0x9ca4a4c76b0286 0x253604a894b8486 0x6ca38cc6cd0e31) (w 0xa1c15e494f8c7a 0x10f43da40ff81fe 0x154441749518f52 0x129c41049538f5a)) (q (w 0x1b7a4aac76b106a 0x163c41846df8e22 0x1c1c333495789a6 0x256e37a85a492b3) (w 0x1bdc2e586110e11 0x45c08880108c23 0x16542c7881a8def 0x20724abc9570e13)))) (q (q (q (w 0xdbc435495d8b2a 0x19a633482ae90d7 0x18fc4afc6ff0c01 0x168a4b0c2130006) (w 0xbfc17c49638892 0x16542cb87c092cb 0x4e420280e092cf 0x162c4ae40e1826a)) (q (w 0x180c300800292bb 0x2c2cb81228c03 0x1722301c1cd000a 0x5d430149698ad6) (w 0xb413a46038bee 0x25b60b888b892d7 0xc9a4b7c3fb0999 0x8f43da4971862e))) (q (q (w 0xeec1a449738fc6 0x185e30b867a92eb 0x258a33dc2c90b45 0x38c0e649638592) (w 0x15c02c854892ef 0x25ee1c183b692f3 0x25f602980550a91 0xd224bfc8550b49)) (q (w 0x100c2bd4981896e 0x12742b585d89307 0x261e0bc8494930b 0x1b8a4c4c91905d1) (w 0x263633b898b8dda 0xbb24c7c23d0a79 0x1b824c6c53d131a 0x10ac24d46e18e0e))))) (q (q (q (q (w 0x1d32215c5f7039a 0xfa24c8c2c903de 0xb2c193499387fa 0x265e30b82e8932b) (w 0x266619d833d0935 0x168a351c6ff0d45 0x1bfc349499b8ad6 0x26760f981c68d27)) (q (w 0xad24cfc3110bb1 0xd5429349a1842a 0x26961ef849a9347 0xd224d3c35b076d) (w 0xd224d4c44b089e 0xdac1a4445f88be 0x25664ac86b89357 0x168a4d6c4b10691))) (q (q (w 0x262c29e49af8882 0x1d263a480109363 0xd0c001895f0d05 0x34c01a80330d07) (w 0x774095812d01ae 0x9fc140896092bf 0x26d62ea857e9367 0x132e188830f0995)) (q (w 0x7224dbc3c30691 0xa2416049b9810a 0x22f645e82129377 0xbaa4dec36d0a1d) (w 0x52c3b349bf8c2e 0x135c3d549c19026 0x101c2b049c38f52 0x240e2c48902938b)))) (q (q (q (w 0x1c924e3c31105f5 0x10824e4c79f00e6 0x17a42f281af11ae 0x272e42c84fe8bd3) (w 0x16144b149cd835e 0x137c07481ae92c7 0x27461448568939f 0x168a4e9c7070c69)) (q (w 0x13fa387c5f50e1e 0x2494389485f90be 0x275e2fa847f13ab 0x27661b8837b0d05) (w 0xbb24edc3690a59 0x27760a089cf1162 0x12542488059071d 0xac446f81b293bf))) (q (q (w 0x278e0bb82f893c3 0x5dc24d854705f9 0x108c47685028a8f 0x55418e81ae93cb) (w 0x27a60fb832893cf 0x279c35cc9d30d71 0x1a0a4e9c1550906 0x16b2341c3d1079e)) (q (w 0x116422f49eb8b16 0xde40a1848288bf 0x1bb435d49ed8b76 0x216428146e38dc6) (w 0x27c603a81b113df 0x27ce18e8141035d 0x273c074843f11b1 0x1c740e9873c93eb))))))) (q (q (q (q (q (q (w 0x13c41ad843493ef 0x16dc251848293f3 0x120445584fe93f7 0x27fe14487a093fb) (w 0xd82500c1630391 0x17dc2934a0386d2 0xc3c17d4a058a2a 0x50c3d0875d140f)) (q (w 0x1c4435b89fb02aa 0x128c2db85c70e06 0x15dc3da87b70bfe 0x1eb41a4856b0aea) (w 0x13941ab87750ac2 0x281450184f30852 0xe1c1c480590f56 0x133c3d2854906de))) (q (q (w 0xa3a1c3c5150bee 0x14541c385690492 0x1aca1c3c00b0bee 0xbe43d046b791a2) (w 0x280e46f82b091a3 0x17ec502c54b0f6d 0x108446b81b29413 0x28364f781ae9417)) (q (w 0x6ba507c4a510bd 0x236619080f911b2 0x1454508c2250a51 0xc541944a138bee) (w 0xe1e5098386942b 0x1aca509c1d90e81 0x1c6621185f50e32 0x92a50bc7130be9)))) (q (q (q (w 0x17dc2b4854910f6 0x286e257885e9433 0x1e941c385151431 0x171c45a89fa9433) (w 0x1dd43d684a302aa 0x13b427a84e70f56 0x149a45ac5b9099e 0x22d41c684eb06c2)) (q (w 0x1ed43db87a11412 0x15ac2ba857710f6 0xdbc2a085610ad2 0x17dc3d283871432) (w 0x22d6189875c870f 0x217a50cc2d1057d 0x1c1c3894a1d8946 0x1c162e385f50e0a))) (q (q (w 0x27a2344c6890685 0xc843cf4713862a 0x28861138528943f 0x17dc1c38a238a2a) (w 0x28762db8a1c870f 0x1992099c133015d 0xac427f866590b6 0x216e19080e703b2)) (q (w 0x171a45fc205117d 0x1b343594a25911e 0x3e419087188d67 0x289e124887a8e33) (w 0x1c6a514c4a70eb9 0x17d41778a2b8c2e 0x28be16b832c945b 0x19ba518c859035d))))) (q (q (q (q (w 0xac438d866f8d02 0x3b41648a338bea 0x10b4017842e946b 0x26fe0aa89be805f) (w 0x17e251bc2c30659 0x6c21c3c58f070e 0x1e7a51cc50110b2 0x28ee4a183210512)) (q (w 0xe1e3d283870691 0x6ba51ec8ab0a01 0x5dc3ba4a3f81f2 0x73c1954a418f42) (w 0x291618889429487 0x73c0ec8a2f0e81 0x1b1c46a8420948f 0x27f427f81a71493))) (q (q (w 0x16c20d3ca4710be 0x16aa525c5290462 0x29362b9834907f2 0x149c294803106c1) (w 0xa528c515149f 0x181c20f8421003e 0x1ba438886f30d5a 0x15543618153029e)) (q (w 0x291c0d384ff13fa 0x1dd43d684a312a2 0xe5c2fc84f509ce 0x16dc2d5887314a2) (w 0xff43d587a91386 0xd241ed83d907f2 0x1e3c3d1854b0f6e 0xe1c1e685330f4a)))) (q (q (q (w 0xd241fe85aa829f 0x1edc2fe87ad08be 0x53c50487b5149a 0x53e2c783870f4a) (w 0x4040d3ca130ee9 0xe1e3d280110dee 0x155618c83211481 0x120a356c15505dd)) (q (w 0x23b427e46e982aa 0x1a1c1a146f78846 0x16dc26d85f48d0f 0x270e28885608e23) (w 0x283a509c57f0ac1 0x4043a04a0f8b7e 0x290621b8449085e 0x29361d289210a01))) (q (q (w 0x22d43d04a5180ea 0x1af245ac1550286 0x5ec24d46bd8d9a 0x28ae51585f494a7) (w 0x1dd252ac0f90561 0xc643d04a3b9476 0x28ae51582ea94af 0x140250fca1f0ee9)) (q (w 0x1c46251871110ba 0x21762fa89d50901 0x5844eac30f05f1 0x296e06481c694b3) (w 0x17e252ec2f10495 0x1e945274a5f89c6 0x298e2c785f894c3 0x6c2532c13b05f9)))))) (q (q (q (q (q (w 0x24dc0d84a6780ea 0x1d4391493780ea 0x29ae16785ae94d3 0xd821f3c33d07cd) (w 0xcf41f543618672 0xe3619d838c87d7 0xe421f4c33d07d1 0xcec1c743918676)) (q (w 0xe2e19d838a871f 0x2512536c33b1091 0x13ac4d249458b2e 0x264e19e8992934b) (w 0x26d24e8c59313a1 0x162c2d549b5880e 0x27e62ca89f894df 0x15524ddc5931375))) (q (q (w 0x146c2984555863e 0x147628e85708a37 0xd4a298c5b91101 0xccc1c043538662) (w 0x83610682408703 0xa0a120c20f0509 0xcd41ea4283841e 0xf4e19a83d2850b)) (q (w 0x86210dc20b0435 0xcc41a8420b8416 0x84610885128433 0xe121a8c4d5110d) (w 0x17fc4b1438589da 0x144e26d89e687ab 0x16c22b8c4d113f5 0x1df449548818b12)))) (q (q (q (w 0x24ae4c8881c910f 0x292a301c0930c05 0xc8451f49638b16 0x21f6107887c9323) (w 0x27824e9c5bf13a5 0x134c4f249e18642 0x276619989d893cb 0x27c24eec31d13b9)) (q (w 0x134450e49e789c2 0x27d626a89f493e3 0x1bda341c3350d05 0x135450646f789a6) (w 0x27f626889fc93f7 0x24da38cc5870e31 0x1354388493789c2 0x216e26a885a8e23))) (q (q (w 0x184a506c5871469 0x182c00146138302 0x183630680028c17 0xa302c6050005) (w 0x182400146078c0e 0x182630e80468007 0x84a023c61b008d 0x1904109461b8c7e)) (q (w 0x18fe32182128c3b 0xd0a109c6450425 0x1a541ca43438d0a 0xfde35583f6872b) (w 0x17d2320c71b0be9 0x1c1c02345f58e2e 0xfde38383f6808f 0x1822313c6f90c4d))))) (q (q (q (q (w 0x1bb41ca46098dda 0x18a63668628872b 0x18c2315c6810c55 0x1bfc36846318d02) (w 0x191637f868a8c87 0x1812326c6ff0c99 0x1c0430e46058e02 0xd0e38083428c3b)) (q (w 0x1a3a303c6f30c0d 0x1bac00146818dd6 0x18fe375863e8007 0x1a9a311c6c10c45) (w 0x1b0430546858d82 0x1a1e36086868c17 0x198a317c67f0c5d 0x19fc30646638cfe))) (q (q (w 0x146419b82108c1b 0x19fe19f80108423 0x42345c77d0021 0x1fe4008468f8ffa) (w 0x1a9e39580108d2b 0x274a355c4df1321 0x7444ee46c189b6 0x1b460ed89e68d9b)) (q (w 0x27d2375c5fd13e1 0x137c38c46ed83b2 0x1be62fe87108de7 0x121421281a50751) (w 0x17d449288d51136 0x1e7a37fca170e2a 0x93a380c319059e 0xbe417b870780ae)))) (q (q (q (w 0xbe402b817c8e23 0x1c5e12782fc82fb 0x198238cc00b019e 0x5840cc471b8c16) (w 0x50c355472b861e 0x274e3ae87751323 0x15a24e2c3fb1389 0x1ed24eec56307fa)) (q (w 0x15dc2ba87b70bf6 0x27c649a81b093cf 0x29ba4fac5850f3d 0x1240cb4a1d8aea) (w 0x285a51ac15f0392 0x28a42414a3f924a 0xbf417b813b061e 0x2494370853f046e))) (q (q (w 0x29a41d24a298b76 0x28a434c8a4b8792 0x250c51d89dd0a22 0xde42a787750b1e) (w 0x129c4f64a298f62 0x219c34f8a4a94d3 0xd2450e88731452 0x1dd427284cf0f4a)) (q (w 0x1e9c1bc854f09d2 0x138c3d585bb09ce 0x28a60a787b114c6 0x121429c83cd1385) (w 0x21cc50b89250dc2 0x176452288b5143a 0x28a43db88c10aee 0x133c3d283490b1e)))))))) (q (q (q (q (q (q (q (w 0x153c274877509ca 0x16ec27387a706f2 0x1ec453184e30f56 0x1b8429c49c3829e) (w 0x144451d8a171453 0x100c2b0856510e6 0x16ec4e183f908be 0x1e9c3d5854f06f2)) (q (w 0x139427384e909c6 0x1e941a48a63099e 0x270e2c7814f0f62 0x1b5251dc0d107cd) (w 0x1732522c2110c1a 0x14c1274a7185fe 0x29d60e482fd14e7 0x159253bc2d70651))) (q (q (w 0x27c41d24a79879a 0x60a4f8c8b500ea 0x8bc34d4a7b800e 0x163c144817b0576) (w 0x29fe2b5856094fb 0x3a44e785e90c79 0x2a0e1af84349503 0x1edc2fd8a1d0f69)) (q (w 0x287225ec401097a 0x17ec3da8a8588b2 0x1c8c0e989f0950f 0x1e9c3ba83790792) (w 0x1ec453184e709d2 0x1d742f185e10bbe 0x12f42ec814f062a 0xd2454387b713ce)))) (q (q (q (w 0x1eaa25ec9c30f4a 0x12f62c784bd14be 0x270e433863b035d 0x279e24086af0841) (w 0x1eca4f8c2c30651 0x1ae42404a87897a 0x1c0638087a09513 0x17643ae84090331)) (q (w 0x2a2e09d88b50286 0x1762546c3fd0bb1 0x3b42104a8f8626 0x2a4e01480109523) (w 0x282a308c6110b45 0x282e22080e903ae 0x17e236ec60d0db9 0x1b6428d4a958b2e))) (q (q (w 0x2a661c18496952f 0x1a6a54dc0890395 0x2a76217802f018e 0x125406380590d35) (w 0x2a7e217802f0922 0x1c8c525893514cd 0x75c4e74a4b8792 0x5d40b8869a9543)) (q (w 0x50c25384809547 0x257e315895e954b 0xca2553c02b0869 0x7643a08315059a) (w 0x2aae18a875c9553 0x176254bc343152d 0x2ab61a48577062a 0x1e9424e84a50eba))))) (q (q (q (q (w 0x2ac61bc847e955f 0x275a559c14f0f61 0x13f24ebc54f06f2 0x13f255ac8671132) (w 0x107a55bc9250d8a 0x11fc1cc84fd11da 0xd4a1cccab5156e 0x41c2174ab7803a)) (q (w 0x130c1a44ab989e6 0x2ae40d187749577 0xf3424183a50a02 0x275c492869f1132) (w 0x68e1bc8a1710ce 0x275e3d3854f1565 0x2ace1d28ab70741 0xe941d0868d156d))) (q (q (w 0xcaa55bc4470686 0x16542934ab9862a 0x291c3ba4abd86ae 0x1d72560c4f3157f) (w 0x2aa60e781d51552 0x1ecc2c8854f0345 0x2b0e28a8abc8347 0x53a560cac10bf1)) (q (w 0x2b1e3d98ac59586 0x1d040d18ac98f62 0x1ed44a884370892 0x10c42918a188347) (w 0xd242bb83d90ac2 0x286608685910f4a 0x8441e986850da5 0x15c423f8539017a)))) (q (q (q (w 0x171c38188a90dbe 0xd5c112852c9597 0xde456587b71432 0x1ecc2c88ac50f62) (w 0x17b42c2859d0f3e 0x110c21e84370346 0x1ed4224874112a2 0x1ec42a78ab48347)) (q (w 0x16760d18ac70887 0xd1c2c785151425 0x1ecc2a58a19829e 0x16743d48399079a) (w 0x641d443998346 0x110a2cec34f0846 0x29121ccc1a30732 0x14e401f801d017a))) (q (q (w 0xe841d2848308fe 0x1b0c34b88a90dbe 0x1e3c3d1837909fa 0x2b143d885ed0346) (w 0x68e3d9839910e6 0x1a341e983411565 0x2f400186050d4a 0x120c23f803f003a)) (q (w 0x1a5c45483a1074a 0x2ada1ccc4fd0d86 0x153c1bc88670d3e 0x128c3db854b0f62) (w 0x12843d187af087a 0xf4e0d187b5093e 0xde455b8a290d31 0x17b41088ac50f62)))))) (q (q (q (q (q (w 0x10f434386d307a6 0x1e8c3d78951088e 0x127c25087b30f6a 0xa7c28e43d38346) (w 0xf642b0429f8b4a 0x144455e8aae888f 0x2b143d883790a72 0x1b842d2c4a30f6e)) (q (w 0x2b0c3d84605942e 0xe5c302854f13ae 0x111a302c1a30f66 0x1682223c5910aee) (w 0xd8c530429f853e 0x144410886d30d0e 0x152c3d883790a72 0x12841cb87a30f5e))) (q (q (w 0x163c25187b7093e 0x1b840d186050f66 0x152c3d8449f942e 0x128c3db849f0a9e) (w 0x2b04281449f8346 0xf4c2d286e51132 0x21cc0d185ed0b02 0xafa0d1c7b3093e)) (q (w 0x291c28143d3844a 0x277c24fc4ef0eea 0x16961cb87a50a96 0x1832302c3930741) (w 0xe9c1d080410032 0x1bbc28d829e8d1b 0x213c1a186870db2 0xf6c2d2429f8e2a)))) (q (q (q (w 0x1e9414f83630692 0x219c44c87a30f5e 0x2a5214fc7b30b82 0x3c43cf877509de) (w 0xdf430580f181e6 0x146c28886db0a72 0x168400f834b0a4e 0xfbc1f98421083e)) (q (w 0x1ecc2c7829f0682 0x235424e878f0f46 0x285c3708715109e 0x28ba079c54b0f62) (w 0x3cc3d5429f839e 0x1ecc2c7852681e7 0x181429c834b0a22 0x152c3d880f30726))) (q (q (w 0x219c34f8a170dc2 0xa1434686a881e7 0xd0e20f84230172 0x12440da84ef0ee9) (w 0x1ec429c836f0736 0xa1429380bd0a2a 0x190443183cd0832 0x163c3d58a170dc2)) (q (w 0x21421cdc34b0f66 0xdf429c43f38b1e 0x3c430683f30f62 0x1a8c108839b0842) (w 0x1a1c34488f30da6 0xd0c1a5834d069e 0x1e3c3d187af0f66 0x1b8438a88d50f56))))) (q (q (q (q (w 0x12a4433869f142e 0x1ed407987b70956 0x25443d4849d0346 0x127c24b40f190e6) (w 0x23540b583890d8e 0xf341f2841f0d36 0xd1c1a583591426 0x21cc3d4814f07e6)) (q (w 0x152c28a858f12a2 0x1a6a079c54f0f62 0x3cc3ae439b86b2 0x12742a587b7095e) (w 0x2afa079c54f0f62 0x3cc3d9441989de 0x3c60d187ab01e2 0x3ce2c7834b10a1))) (q (q (w 0x127e078854f1591 0xe1c08b810b034d 0x140c1d0834b086a 0x124424a836f00b2) (w 0x22643d983df0b22 0x127424f88670d3e 0x68c3d580f109d6 0x69e08d8a828217)) (q (w 0x3342b2840314d9 0x16454e81a70d36 0x1ecc1ef8491092a 0x42c2c085850f3e) (w 0x3c4275849d0f6a 0x2a7a085c1a30f56 0x69e27583df0b22 0x3c408584370f66)))) (q (q (q (w 0x3c60d187ab093a 0x107c2e383cd14fd 0x1b0c36288db11de 0x1ea42a587b709fa) (w 0xfcc1a585150b1e 0x21cc3d9854f0f62 0x3c44398ab501e2 0xe1e27585f88217)) (q (w 0x5ac266449f8b22 0x127c3d945a5934a 0x68c3d5810b0c0b 0xe241a385a48217) (w 0x153c38245a5829e 0x159413e8a328d1b 0x153c346856b0b3e 0x1a6c3cf85a50f62))) (q (q (w 0x10bc01780e3021a 0xf7c2c881a71482 0x3c427c85c10f66 0x1eac4a884eb086e) (w 0x42c22487410346 0xd5c4c0402f8f6a 0xf7c2c881a7085a 0x1e9401787b70f66)) (q (w 0x1eac4a884eb086e 0x10ba017c10b0346 0x1e7c3d9810d07be 0x1d0401785810b0a) (w 0x10dc4a8844909d6 0x1ed40d187ab0216 0x3c611782c0805f 0x42e0bd8389092d))))))) (q (q (q (q (q (q (w 0xe6a0d1c64b0415 0x14542a4814f0492 0xe241cd814e8b3f 0x16e41f287a10b3e) (w 0xfcc2a587b71432 0x15821cdc7b3005e 0x167e2c785150ba2 0x16961cb87a513bd)) (q (w 0x6ba247c48f0e2d 0x26ec37e80e310c6 0x1a6c161822f0b46 0x126409d817914fa) (w 0x2aa42b2856b091e 0x13bc3ba858f0512 0x1d740ea89fa845f 0xe3c24c813b02da))) (q (q (w 0xe5c117879f01f2 0x1e842da87b70bca 0x13bc3ba87b10b7a 0x25443d9839b0b4a) (w 0x8be3da802f0f52 0x1264247c05b138d 0x16d43db822f02f6 0xe6c3d885bd0f42)) (q (w 0xa24078422f805e 0x17a407180f90f3e 0x5dc3ae877503aa 0xe3c24b813b02da) (w 0x16f43d0858f0d36 0x3c61f283cd0f62 0x3c40bd848f092d 0x16d43db89510f52)))) (q (q (q (w 0xe5c3d885bd0f42 0x1ecc117802f0736 0x17642ae82f881e3 0x3c42468311091f) (w 0x16d43db87b3045e 0xe6c3d885bd0f42 0x298c3d940f1805e 0x15942ea82f8845f)) (q (w 0x175630581a28b4b 0xadc09f813d00fe 0x1e7c07c86ab0366 0x19bc2d2827d0512) (w 0x75427f86cf10c6 0x8bc27784890eea 0x1ea42f2878f0f46 0x1e843d9858f12a2))) (q (q (w 0x12ec3ae849d0b7a 0x1ec42da87b701e2 0x13fa1cdc02f0736 0x121c2fc44899492) (w 0x1ecc2c780f10736 0x1ec42db8a0481e3 0xbc07887ab0b76 0xe6e14982fc81e3)) (q (w 0x277c0d3836d029d 0xe5c3d287b307be 0x6ba0d3c0f109d6 0xf7c2cf4487913e) (w 0x16f43d987b70f62 0x15044d2459f8b72 0xd1c50984cd02da 0x1edc2da87b1029e))))) (q (q (q (q (w 0x13362c883df09f2 0x1e7c2a0c2c90561 0x10b22d2c27d0512 0x26041ab859106da) (w 0xf7c27587a5099a 0x69c2cf87a10f66 0x1eca0d3c0f1005e 0x1eac2dd87b1029e)) (q (w 0xbea266c02f034e 0x2b0c266459f82d2 0x1eac2dd87b30f62 0xbe01780f1034e) (w 0x3c61c6800b07cd 0x69e3d983c30979 0x1c62017c02f0f5a 0xbfc2e544cd81a2))) (q (q (w 0x190e32182108d1b 0x13944db844b0a1d 0x164c14482ba8897 0x1a8e49a83a48d33) (w 0x1402352ca89035d 0x12e41a446d9895e 0x1a4e34988f28973 0x173236dc61510cd)) (q (w 0x223e2808719911e 0x16ba4ddc4af0612 0x162c2fc49d7886e 0x28661fc8a6c940b) (w 0x1136229844d0691 0x114e293836b149d 0x118e231845d0691 0x2122514c2db0659)))) (q (q (q (w 0xb6c2d84a418802 0x59e0b384949493 0xa4a447c4af111d 0x298617b82fb019a) (w 0x29f60ec80e913c9 0x16c2160c2870581 0x2a0e2c58a7f85a6 0x120a543c347150d)) (q (w 0x53a455c4ff1156 0x1ecc2c4885106d6 0x14544b14851805e 0x21443d9802f1513) (w 0x2a7e1b583f2953b 0x17b43c787a30731 0xde420683998bca 0x2aa625184370f62))) (q (q (w 0x1624557c2cf0b59 0x1192559c02f0f66 0xaf40828ab586da 0x16a42ad8a9509ee) (w 0x1e7c2378ab30aea 0x1ecc2c484530b0e 0x1edc55487a9005e 0x1e941cb87ad153a)) (q (w 0xbc3d2844c9553 0x16242b98aae9567 0x161c3cf802f0f66 0x2aa65548ab30f52) (w 0x128c3d883790731 0x111456543998f6e 0x1d02222c4a306f2 0x17b41cc844505b6)))))) (q (q (q (q (q (w 0x15ac2d8840d0bca 0x16243d887b70b56 0x29fa1ccc02f0f66 0x1e7c01787b30b12) (w 0x24c41cc87a90b0e 0xbc3d985891552 0x6ba1ccca9d0f5a 0xb3c017444581ce)) (q (w 0x2a7611282ba94ff 0x114c53f89eb0ab6 0x1ecc2c483970f4a 0x18143d485870f3e) (w 0x181601783990f56 0x15d4554c3570691 0xf7c275842d0b56 0xbe2557c5890f4a))) (q (q (w 0x29fc2d84ab38512 0x2abc3d485870f3e 0x181401787b30b12 0x110a1ccc3990f56) (w 0x1eb42db84a310a2 0x298a221c4370732 0x1eac21b85030832 0x16d42a786190d86)) (q (w 0x1edc22188510f62 0xe661cc87ad0f66 0x17e220cc17705f5 0xb642d6444389de) (w 0xe64302c5730b12 0x16c21ccc02f0f66 0x29fe2c4885185b2 0xbe3d9802f0732)))) (q (q (q (w 0xe662b08a3b0ac5 0x149a017c1a7005d 0x10fc54841a786b6 0x27a40f789d29477) (w 0x12e424b49d394ee 0x215642a84fe9523 0x6ca557c347098d 0x11ec0d74ab781f2)) (q (w 0x27fc2b2447b8842 0x15d42b04abf8a26 0x26842964ac187b2 0x108c4f5834b0586) (w 0x1d0423280ed0aea 0x15ac34649a18f52 0xa244fa85a48d1b 0x2b1607c851293eb))) (q (q (w 0x197c17785310505 0x1b424180030a6a 0xe438815501ee 0x144c00180b913f9) (w 0xe2da8ac502aa 0xeda036c1e90655 0x27fc3cf40b986de 0x14c628a89a28507)) (q (w 0x6d24d1c28d05f9 0xc5453b49ff8d72 0x14c6298814e958f 0xbc3d383bb029d) (w 0x144411b853e9593 0x11e414489d105fa 0x144c0d787a10276 0x1b3c43183cd0836))))) (q (q (q (q (w 0x1e7c2f686c30dbe 0xa244ea44798b0e 0x4ec0aa875d0f42 0x1e7c23c89fd154a) (w 0x1b0c45485b70b0e 0x2afc3cf46df89fe 0x11944d080e90aea 0x25d24d0c7a90e82)) (q (w 0x268222ec7a508ba 0xdb422e846507f2 0x236c367866f10c6 0x1edc36f84ff0d86) (w 0x1eac3d98ac90f62 0x1ea427a877509da 0x17dc01787a709e2 0x25d222ec7ad045e))) (q (q (w 0x1e9422e86df943a 0x117601787a70f66 0x117421b87a50dbd 0x11763d9802f0f4e) (w 0x14c601785310f4d 0xac4161830f13a5 0x1d74144879f01f2 0x9f40aa81430f42)) (q (w 0xbe434685648dbf 0x1d0407485a48d1b 0x5543d0868d0dbe 0x1e822d2c5b70276) (w 0x159404182890006 0x171c303856b0c3e 0x6bc1bf879f01ee 0x169424186ab0362)))) (q (q (q (w 0x1e3c3d183cd07a2 0x218c2db885f005e 0x22a436786170cde 0x13fc36288ef0d86) (w 0x173414489648007 0x55407c87a10f3e 0xc4fe84210276 0x236c47785310f62)) (q (w 0x254427f86c30d8a 0x1eb422e87b510e6 0x1dd427887a90bee 0x1eac3db85b709ea) (w 0xbc3d3822f09da 0x1dd43d68a470f66 0xbc3d3822f09ea 0x55455987a08007))) (q (q (w 0x27f43cf813b116a 0x13fc42f84790b0e 0x152c00140838b76 0x216c289828281ef) (w 0x1082141c27d01d2 0x1d04074828314f2 0x16ac4f582c308c6 0x1b0c2f6886311b6)) (q (w 0x1e9427f80830d9e 0x29ba141c5730f62 0xa0e2b98283086e 0x3a44fa85130f41) (w 0xa2417787a088bb 0x1aac241879f0a6a 0x9f422e87410dbe 0x554468445d8b76))))))))) (q (q (q (q (q (q (q (q (w 0x266a23cc13b116a 0xf3415e85650586 0x6bc240879f01c6 0x213c22e84790d56) (w 0x218c33786171152 0x20c36786c30d8e 0x1ed4439895109fe 0x3dc3d885bb0506)) (q (w 0x1ea42fb87ad0f66 0x1eac27a877509e2 0xbc3d3822f09da 0x2aac52140838006) (w 0x1dd4001808303aa 0xbc3d3822f09ea 0x10f428140038f5a 0x3de1ee84948107))) (q (q (w 0x14fa141c5790815 0xf940b3423f847e 0x1e9c276822e82cf 0x1edc25187ab005e) (w 0xfaa22ec0030f5a 0x162c52443eb87f2 0x1e941dd8aac88f3 0x1ecc24e802f0f4e)) (q (w 0x1eac252875d08ba 0xf52001c7ad0006 0x13b42fc445d90a6 0xc29ac58f0a63) (w 0xe3d9802f0f4e 0x10922bcc87b05f1 0xbb223fc47f0d5e 0x9f415d45a5915e)))) (q (q (q (w 0x1e9c54383b88c3f 0xe00187a5005e 0x27aa017c0e70d81 0xdb41a482d90806) (w 0xee62ff87b50f4a 0xb642d985d3064d 0x17fc3da83b90b67 0xee63d685fd0f6e)) (q (w 0x1b92346c0e713c1 0x185c17646c18d3e 0xc28383b88dbf 0x17dc42843b9845e) (w 0x1d721dcc3b9045e 0xcac525831503a6 0x26dc1e48a8b0e46 0x13a43ba85df0f4a))) (q (q (w 0x1edc50487b106f2 0x1e9c27187ab0bf6 0x1ed42ff87ad09ce 0x142411780030772) (w 0xee43da85ff0f5a 0x1eb4282822f0006 0x8bc1dc87b50bfe 0x1c6427f40038006)) (q (w 0x15f6201857c8773 0x8b413a48538b5a 0x1f3c189875e90b7 0x1f22439c4a3094a) (w 0x153c3df48af8b76 0x15943e548b58f92 0x254612282fc91a3 0x1baa4b2c0570021))))) (q (q (q (q (w 0x14542a4499b8892 0x23462b588d09343 0x1f0a4e9c5b90f71 0x54430649f586f2) (w 0x16fc3744a09829a 0x291e25f83488dd3 0xbea525c1770935 0x163c3e54a8b82da)) (q (w 0x2ab62c7852c9557 0x1582559c4a513f9 0xd2455fc40307f2 0x9d2564c58f0a2a) (w 0x298c3e54acb8116 0x2b3e28187c4959b 0xdb4564cac90f95 0x91417d4ad18f7a))) (q (q (w 0x2b5628a8abe95a7 0x15443cf8aab1279 0xeda568cad10f92 0x163c56a4ad7812a) (w 0x125c067849095ab 0x163c1d785f895b3 0x2502568cad10f96 0x1ef4564494181d2)) (q (w 0x1efc1b6854f0f92 0x8842944ac995a2 0x1214357841e95a3 0x1abe1c68548883f) (w 0x119e233834708d5 0xcb2235c28d05f1 0x17ac3084adb83e2 0x88413846118bde)))) (q (q (q (w 0xbec06682f695bb 0x26c1d287be95bf 0x2b862f985f100d6 0x65a571c6c309fd) (w 0x136c0d84ae580ca 0xff42bd4ae78286 0x16e428e45578aae 0xa7433086ef0482)) (q (w 0x2ba614488308cc3 0x1252575c1e10eb5 0x8542974aed9302 0x324013801095df) (w 0xd24200849495e3 0x100621a842f06d6 0x10d608881710399 0x255e26789570bf1))) (q (q (w 0x17e21f5c3eb0865 0x3240084af3899e 0x125c1fd834895eb 0x2be61b48af78936) (w 0x10ca57dc28f0ad1 0x8ac15f4a199432 0x25b60ba896c95fb 0x71a125c24b0a91)) (q (w 0x2be41db4aff8222 0x2c0626385d895f3 0xd6c4d38a1913f1 0x1006489840086b7) (w 0x244e0b880cb0399 0x269e0b184bb092d 0x294c1f483fb092d 0x14005812293f3)))))) (q (q (q (q (q (w 0x187e10a861e9433 0x2bb2581c3fb07d1 0x26641a384b7151a 0x8c420185ac951b) (w 0xba2576c52912c6 0x2c1618c827f0606 0x2582583c45f0a1d 0x1c8202fc05f00c2)) (q (w 0x1cb2030c0770102 0x186030877f00e6 0x2c26191831f0eed 0x1082585c081129d) (w 0x1d92586c0f90b0e 0x2c3e3ea877f0282 0x2122588c4af09fd 0x16242b0833d157e))) (q (q (w 0x1f0c2c38812957f 0x2c5607c89e09627 0x2afe2c48abf0b55 0x120a4cbc9970c81) (w 0x178c2528a3d947a 0x193a58bc5f30bd6 0xc6445d464f8c16 0x40c04b81ca9633)) (q (w 0x2c6658c88e49637 0x2c763ec83190f85 0x23fa452c8a50eed 0xc7c52b48ff82e2) (w 0x14456f868a94af 0xbec13982710052 0x9c40288a92963f 0xc743dc4b2184e6)))) (q (q (q (w 0xde458b4b238642 0x287e5848a1e964b 0x2c82584cb231149 0x15ea593c2fb15be) (w 0x27742bf4b29880e 0x52c5924b2b8ac6 0x215642a85a2965b 0x126a597c1e11649)) (q (w 0xde45264b3181a2 0x2cce2f985f10bc6 0x14a259ac5150a5d 0x8c41384b378a2a) (w 0x7b60f68a9a9673 0xe3a54dc34b0a5d 0x1dca59dc49b013a 0x1d0259ec4a3094a))) (q (q (w 0x2aca59fc75d03be 0x1cf2559c5eb0bc6 0x1d3a5a0c7710892 0x1ec25a1c8290892) (w 0x24458c4b45964a 0x13cc2fc4b47812e 0x257e4af86ce9693 0xe925a5c5951691)) (q (w 0x16442fc4b4d86f2 0x2d460ae8afe969f 0x2bfe279816f15fd 0x25c04680910d4d) (w 0x2d4e1c7849a8d4f 0x45c5aac0970399 0x2cec21a411789e6 0x266408b801107c2))))) (q (q (q (q (w 0x91412184f302ee 0x2cee36083a4886b 0x1eb25abc4a30f9d 0x1eac3d3875d168a) (w 0x2d6614982f8968b 0x2d6e3d5831f0f85 0x14a25aec4f3169d 0xc7c3e24b5f8462)) (q (w 0x13cc1174b618f5a 0x1da4257882a845f 0x178c42a4b63967a 0xbea5b2c5f30bde) (w 0x2d9e0b981c900a6 0x279a5b4c31f0f65 0x279e2f985ef0bd6 0x2dae3e0831f0f51))) (q (q (w 0x2bc60e48af105f1 0x2d625b6c5890bf1 0xbe40648b6f94c6 0x2dc619581bf036e) (w 0x120c30083770d0d 0xc2c0c4861b0426 0x1ebc2f58b5b0b9a 0x23bc454878f0f46)) (q (w 0x35c06a80d30d8a 0xcc01a875d0256 0x3b4367862b025a 0x13fc36187230586) (w 0x2d2c5b5843f0bc6 0x17cc16b874116c2 0x298a0c4c31f0f6e 0x6243d9830b89de)))) (q (q (q (w 0x7cc0e781f103d2 0x14745b24189863e 0x2db434287b50dde 0x28ec23784ef050a) (w 0x34c2f786c311b6 0x18ac09580d701aa 0x17cc2f184ff0d9e 0x3b40f98b61087e)) (q (w 0x73c1618b4b16d6 0xc7c3a081e90eba 0x2da40c485c105ae 0x14c079824e8313) (w 0x108c5b881cd05f6 0x73c27f86c311b6 0x10fc2f985ef0bc6 0x1d0407681f316c2))) (q (q (w 0x2d2c5b582d7063e 0xedc3d3437796d2 0x6e4241836f13b2 0x1ebc2f583770276) (w 0x35c06988a90f1e 0xd40f4875d0256 0x1b3c315812d0066 0xd2c0f887230586)) (q (w 0x13fc36188db0846 0x17cc2f785e3039e 0x3b40f98b61087e 0x2dac16b831f0e82) (w 0xdde0c48b5b1696 0x2c5c159803f0ba9 0xbe44ec827d074a 0xddc27a81bb0f4e))))))) (q (q (q (q (q (q (w 0xd4019818916b6 0x4ac09680d301ae 0x1b0c315866f0d2e 0x17bc2f184ff0d9e) (w 0x73c16185f30be2 0x1d743c787a30f5e 0x3b40f8872303d2 0xb5c18f8741087e)) (q (w 0x2d2c5b581f316c2 0x123c06889928067 0x5dc24a85d905f2 0x12bc5ad87b709de) (w 0x1d74019849d094a 0x7cc5b081e9063e 0x11ac3e540339696 0xce0198b6f01a7))) (q (q (w 0x1732033c067015d 0x77c1dc418991de 0xcac17f830f0ebe 0x10fc2f985eb0bc6) (w 0x1d0c56684e916c2 0x287c5a58b6b05ae 0xcac18888730f9e 0x13bc3e184e916c2)) (q (w 0xeda159ca1f159a 0x27643d3809909ea 0x120c1b3834b06de 0x236c454812d0846) (w 0xf3c36786c30c56 0x2cfc4f384ff07a2 0x17bc2f585e3087e 0x1e3c3d782c30be6)))) (q (q (q (w 0x2dac16b874101da 0x2d6c0b0813b1696 0x5cc34d80130aaa 0x287c0b782b3063e) (w 0x26f4265832a86cf 0xc7c5438555097a 0xdde50f84e90566 0x2d84159831f0f66)) (q (w 0xb644c1436786ce 0x1764274850f06ee 0x12943db8b610622 0x1d741b3849d094e) (w 0x287c2aa816116b6 0x159a1b3c2b3063e 0x268c2b58a750a86 0x110425387b30c22))) (q (q (w 0x1ed43ae87b70196 0xc3c188812315ea 0x2dc401382ff05b2 0x178c0e381c91432) (w 0x287c5a58b6b0586 0xacc18f87410f4a 0x1bda1bbc36705ae 0x128c2a687b301e6)) (q (w 0x3b42f785e30f6e 0xc7c3a087ad087e 0xc4419543d185ae 0xddc27483d1091f) (w 0xacc50f8b4b16d6 0x26d42b387b286ef 0x32c53a89870a8e 0x9c16c812315ea))))) (q (q (q (q (w 0x71c0e48a1916e2 0xd9c1bb87ab09de 0x2d2c159831f0f4a 0x1222159ca1f05ae) (w 0xd9e2f985ef0bc6 0xcb21bbcb6715e1 0xc7c39242b38566 0xdc434143d18e46)) (q (w 0x25c42d44bd86f6 0x151e51787428997 0xbf42aac2450a99 0x175611882748acf) (w 0xc3c1954611865a 0x2394190868a8d0f 0x1bbe12285488d37 0x14aa439c56b14f1))) (q (q (w 0x8c419649838a2e 0x25565b18954936b 0xacc122848f0a99 0x26d64da827093cf) (w 0x1f124f3c9e70566 0x159253ac7850642 0xb641964a798b1e 0x2bc627285f8959b)) (q (w 0x29e259fc5551671 0x9c2235c46b019e 0x170459f4b5b8aaa 0x1f3a159c32d0566) (w 0xace19082b3091e 0x44565c21f1595 0x4259fc77d0486 0x2cfc139808b010e)))) (q (q (q (w 0xf141a44b3f8efa 0x25ae013896a96c7 0xafc15d8b6595ea 0x5ac24b4b678bee) (w 0x14c1284b698712 0x8c459c8b6f84ea 0x2dce01c813696e3 0xc9a545c3131515)) (q (w 0x8c41974b758622 0x2de64ee834896ef 0x27aa5bdc4e313bd 0xde43c14b7d85b2) (w 0x2e061bc848296ff 0x12525c1c3c70691 0x8f429d4b8582da 0x2e26005824a970f))) (q (q (w 0x2e2e1128221051e 0x2e363ad82ff0339 0x15245138b8b0a51 0x2e2e28a858f0efa) (w 0xd541a489dd0756 0x14542c7877d06ba 0x1006275840086ab 0x3c41f283890d15)) (q (w 0x3c42a58a1281e3 0x163c1a3835706b2 0xd82078c51506aa 0x1c06680c90802) (w 0xd64510868a86b3 0x27741aa838907b6 0x14543be80f10692 0x129c5c643598b1e)))))) (q (q (q (q (q (w 0x186438185c70b92 0x23ec3ba8a1f0aa6 0x16dc29482250442 0x1e342b584090bf6) (w 0xd841ec84470ac2 0x1364002804f00b2 0x27141ac8783071a 0x163c3be80f10692)) (q (w 0x1e2c1aa877f0a2a 0x163c5c589dc809f 0x1df41af83490a2a 0x163c511404f809e) (w 0xd5402780f186c2 0xdac4b1404f86d2 0x15d43be834886ab 0x13c28a8355009e))) (q (q (w 0xfcc0278515157e 0xd5601a88bc809f 0xd663bc85b90f19 0x10dc21e85b10f15) (w 0x20d42ff884686d7 0x11043a2438d9272 0x165c3e644018fc6 0x165c3a144098882)) (q (w 0x1d0a204c3190812 0x259a2e4c7cd0882 0x10262c583190812 0xf0c1a484070b55) (w 0x16ae3de84e90a1e 0x10fc3bacb4b0f81 0x2c2421b85ab0f8a 0xb7c3ba8b088b57)))) (q (q (q (w 0x7cc3e2843f0632 0xc6416f8b090b56 0x16ac2e487748b57 0xc6416f87431612) (w 0x11043a845ab8812 0x10fc4194775887a 0x1d3245ec7750eae 0xcb2511c8150892)) (q (w 0x2e362d58b8b8596 0x2e3e2ae80d10529 0x15c0c181e90309 0x61619e80cf1642) (w 0x2e4645e8a231039 0x33415e8b93859e 0x9cc21780570306 0x7cc0dc81b70376))) (q (q (w 0x60e0c2843703d2 0xc9c22482cf0f15 0x5fc0ff818f0f0a 0x16ac5c681830e7e) (w 0x60e16f831d0812 0x6162178b8f1199 0x20725c7c69d1129 0x8a415f8b4b059e)) (q (w 0x6ec0b88175171e 0x14413941bb836e 0x44c3458b8f80ae 0x29ac27581850236) (w 0x6ec3c58781059e 0x46e21b8449087e 0x2d2c16788bd0e99 0x5d43a48229057e))))) (q (q (q (q (w 0x6ee39f81b702e2 0x2d2c16788bd1029 0x6dc4b68229057e 0x46e0dd811b0f0a) (w 0x46a0ddc22b04ed 0xc7416f818314be 0x46e5c685ab0812 0x20c20c1c22b0575)) (q (w 0x2e4a3a4c755087e 0x34434e48bd9696 0x45c21782bd0122 0x45e08c84f310fe) (w 0x60c14a857312e1 0x7a416f8afd021e 0x22f408b8b9114d6 0x2e340f984090236))) (q (q (w 0x9c208bc4370b56 0x2a0c3c5411b80a6 0x1cfc21b87850892 0xaec06482948307) (w 0x10dc541442f857e 0x874217469d8b56 0x13945a782df117b 0x1a743c584410f02)) (q (w 0x10242d581830e7e 0x16ac165831d022e 0x1ea408c8882822f 0xd2454187b50882) (w 0x1e9421b8a8709d2 0x46427981848307 0x1ed43d4870114d6 0x60c3d68449087e)))) (q (q (q (w 0x16ac08b89430e82 0xc6c16f84370812 0x4660f7832c822f 0x61608b818385ae) (w 0xb5c204c2050659 0x1e2c21e87808b57 0x2bf42ccc58d0b32 0x4341b587808d3b)) (q (w 0x16ac3c285990d3a 0xc74452811705ae 0x45e16f81851286 0x18208dc11b04e9) (w 0x1e220c2c3bd0792 0x100c424436b809e 0x11122ccc5b10b5a 0x2444a5444583a2))) (q (q (w 0x127424a89548d3b 0x1e9625a888a8e03 0x21e2424c63d15cd 0xcfc28b48798aa2) (w 0xace1598b228a2f 0x69a441c4eb1189 0x13cc43f41a78b2a 0x229627789a690ff)) (q (w 0x288a462c201145d 0x162448d47758eea 0x1cae0f4872a9237 0x1ba24b6c5891581) (w 0x13bc50046e989b6 0x28062dc8b04934f 0x2c32489c4ef1225 0x40c0f64a2389be)))))))) (q (q (q (q (q (q (q (w 0x23fe27788fe83db 0x27b252fcb471611 0x136c55249ed89b2 0x299e2708a6694d7) (w 0x28ea534c4d914d1 0x136c4384a3b8b0e 0x2a1e26f8ab690e3 0x17a2552c5bd170d)) (q (w 0x23244ef45e98bd6 0x29f621f8a7c93bf 0x2bda1adc4f106b5 0x7845964ab79332) (w 0x167626e859c9583 0x26ea505c4df1415 0x135c20f49bb8b72 0x11fe26b847e883f))) (q (q (w 0x250226bc4ed15f1 0x137c540494189be 0x1bfe27086fe9503 0x2960528005014d) (w 0x29e09080070249 0x28ea090c5b714d5 0xc74438412589a6 0x28ee1908a8690e3)) (q (w 0x2a92235c28d08d5 0x160c5054a6b8aa2 0x26ee2fe89ba9417 0xbec121885b0d35) (w 0xc442bf4a87943e 0x20d40ea87728aff 0x2a9e0138aa6954b 0x2b3a57bc3191555)))) (q (q (q (w 0x17cc2f181cf03e6 0x151a567c319022e 0x17cc2f1850303c6 0x2343928acf022e) (w 0xb7c584831b0f3e 0x2bdc2fc4af98632 0x2be43e284e9160b 0xb7c58486c30632)) (q (w 0xb7c47a8b0895f3 0x2c3618c87cb0b1e 0xcac3e1831516ad 0x151c0ef875f134e) (w 0x2c343e284fd0a06 0x178c3618acf15f2 0xb7c58481170be6 0x18443cf45478632))) (q (q (w 0x14b2308c3190636 0xe9c1a5823115ee 0x151c34b85f10be6 0xc6c44b806b065a) (w 0xc6430882df1612 0x225e1e789d88c23 0x17c4038834f074d 0xd841f940718be6)) (q (w 0x120c3e5889706c6 0x12940a587c913fa 0x17cc2f585e31582 0x22a43e38791022e) (w 0x1d7c0f987c5039e 0x1c4206839703d2 0x2c2430881f10e4a 0x151c34b831905be))))) (q (q (q (q (w 0x25da058c0b1000e 0x13bc582489780d6 0x2c458e82df1612 0x216c3cf40b185be) (w 0x2c644bbc3190636 0x2c452f8b0902ea 0xc6418d879f05be 0x7344bb8122934f)) (q (w 0x184420681ef134e 0xc6c3cf80b114be 0xb7c58484ef0632 0x27f425e84828163) (w 0x2c43e184a50296 0x45c2f985eb0bc6 0x73c45487c70f22 0x7a43af81f30f8a))) (q (q (w 0x18440f8872500e2 0x1a5c18c82df1612 0x3c41f940b18a8e 0x2b043e487cb01e3) (w 0x10341cb81e90ebe 0x2c40f8872506c6 0x2c2430881f30f8a 0xd341a1831905be)) (q (w 0x17c42f780b10682 0x1e443dd81170be6 0xc642a388db0d2e 0x17e418c89670163) (w 0xc6405887c109e6 0x17e2058c2df1612 0x1453d434189ea 0x151e27a8a628687)))) (q (q (q (w 0x2c43df82df1612 0x2c618c87cb0632 0xc663d384f51529 0x9c2308c91f0161) (w 0xd8c0a7496796de 0xdc41bd86830f66 0x2d1424189fd00e2 0x52c25286971152)) (q (w 0x1eac391875d0d86 0x73c0f881e90a06 0x7340e287ad09de 0x17cc2f585e31112) (w 0x1ea43d7878f022e 0x45e058887f0636 0x2a5405881bf1715 0x45e0588611022e))) (q (q (w 0xc6c08b891f0f4d 0x88c55141178162 0x26ec3db854b168a 0x1eb409d80b10be6) (w 0x53e0e7831b0eba 0xae42c980cd0529 0xb7c0a782cb057e 0x2c20a7c1b70162)) (q (w 0x2e2a0a7c14f1716 0x7cc5c5422383d2 0x1844111814f10ff 0x2c208bc0b1022e) (w 0x2a54058414f8596 0x2c432387b28c23 0x247c08b84f50636 0x70430841178162)))))) (q (q (q (q (q (w 0x45e08b814f065a 0xafc15c85930529 0x1e2214ac007004e 0x3c5b385f90b26) (w 0x9d408d82950d16 0x2c408b8943029e 0x17e20a7c2df063a 0x8ac0a742958a12)) (q (w 0xb7c08b89430162 0x45e274899c8163 0x28520a7c15f0391 0x17c0c6431b83d2) (w 0xc7625288aa831b 0x14fa308c59715f9 0x178c18e464786f2 0xae218ec5f30bd6))) (q (q (w 0xc9c10e827105e2 0xae605887790596 0x2c43bc8b7516b5 0x284290897c8d17) (w 0x2b428483bd0bf2 0x29d2455c24504e6 0x1534455888f911e 0x1e343ad868b043e)) (q (w 0xc9c5ba82ff061e 0x1de42f985eb0bc6 0x1a2e15c81cf0162 0x1534455c245163d) (w 0x25de0588779064a 0x6442ec856b10ad 0x17bc2f18b3f0412 0x1de416181cf0be6)))) (q (q (q (w 0x29d43c584490162 0x1e0a4d3c2d70e7e 0x176424e84bb1666 0x26c3bf88570ad6) (w 0x2cfc543820900d6 0xb643c58449134e 0x17cc2f785e3000e 0xb5c39f82c3039e)) (q (w 0x29d419288ab0f0e 0x2856058877912ee 0x8241dd8abb0339 0x9d405680a100ca) (w 0x1a6c118800f0186 0xb5c17d82f90486 0x2b40b2820894bf 0x1de41188275134e))) (q (q (w 0xb6452f82d70162 0x2c43bc8977064a 0x25dc34549a7942a 0x1ac59d853c92ef) (w 0x1e0c13a823706f2 0x155c4ef82311672 0xef42ec85f90efe 0x17c42f588870a12)) (q (w 0xb6445587870be6 0x1a2c15c8325134e 0x2c43bc89770b82 0x1a2e5c589e68573) (w 0x29c443c59515e1 0xb2c4d382d70572 0x22ae05887790d16 0x2dd406380c90acd))))) (q (q (q (q (w 0x1de434582b91156 0x81444749778162 0x17cc2f585e3023a 0x2dd43c682ff039e) (w 0x22ac193830f0eb6 0x1de434582b912d6 0x2d6a15cc9770162 0x2dd415c868b843a)) (q (w 0xae605887791156 0x223e4ca83110d15 0x87415d85930fc1 0x2c4064888f0596) (w 0x22ae17f8326911f 0x1f240d683790d45 0x9cc3e182450286 0x1efc050898700ea))) (q (q (w 0x29c27283bd0a1a 0x17c410382050e4a 0x38c15c83210be6 0x73c065800b12d6) (w 0x2c920d6c88f1612 0x13ac24d46a38286 0x1f241c786a30f86 0xf0413987bf048a)) (q (w 0x2c0538209015a 0x2c240e780cb018e 0x29e19087c50ebe 0x29c16b8b750acd) (w 0x6b458480c9018e 0xae4190888f0ebe 0x29c18780d2814f 0xae4190888f1612)))) (q (q (q (w 0xb2c15940a7818e 0x8ac08d40d3865a 0x34c053896b1176 0x1a2a0d6c0b10572) (w 0x6b616581ad16ea 0x50c14989a50f85 0x1f3c25788a105fa 0x1f143af807500aa)) (q (w 0x9cc5908b750e4a 0x80410281f70f7e 0x344a6824305ae 0x2c244728127023a) (w 0x38c4b580a7035a 0x34c0e783210bc6 0x178c2e640a78572 0x7dc3af84af0bd6))) (q (q (w 0xc9c17f8b750f9e 0x2c2410287c505ae 0x49e15c832101a6 0x178c09386150e15) (w 0x7dc3af84af0be6 0x1f1416b8b750f9e 0x34c0e78b09040a 0x8d2093c2b90642)) (q (w 0x6b615c80d3064a 0x14342ec85771305 0x12ec4fa42b3936e 0x15ac34b85d915c2) (w 0x112428188570d86 0x2d6c15987c50412 0xc9c16182d90f9a 0xac3e487bf035a))))))) (q (q (q (q (q (q (w 0x91404d80210116 0x178c10f827104ea 0x34c0e785f30bde 0xc8409387431612) (w 0x1f0a045c0090572 0xf1c2ec86a31302 0x6b619087c90a9a 0x822159c09b10b5)) (q (w 0x1532192c3c1077a 0x7fc0b2832714be 0x1a6c15c80d3061e 0x1a2e0458b090486) (w 0xae409380d3064a 0x5e41ee84988e17 0xf1c3e185d10692 0x1f1410486a3035a))) (q (q (w 0x1d7c00787c9039e 0x6b6584854d0642 0x2841eec22104e9 0xc441c781ad040e) (w 0x1a6c09380d30a9a 0x1efc0458b090486 0x1a2c15c83210e16 0x2c2402882fa835b)) (q (w 0x5944d187ca8933 0x2c2418784990d36 0x9cc04582b90642 0x1444e3854c8933) (w 0x1a2e0d682731612 0xc9434580ad0141 0x34c0d682730932 0x6b604581270572)))) (q (q (q (w 0x9cc15c80ad01a5 0x1a2e58481ad048a 0x9c44be85210529 0x1264345820904e6) (w 0x34c58481ad048a 0x28214ac1270572 0x12643458295064a 0x22c0d6824504e6)) (q (w 0xae40698b09024e 0x22c16586108117 0x1c1c17c40a7814e 0x49e28a8b2a81a7) (w 0x6b60538b8b143d 0x1e2214ac6e30a7d 0x89434c42b98512 0xb2c19187b30933))) (q (q (w 0x1a2c24c87888d17 0x29c50f89430596 0x1dbc2538826814f 0x1a2e16c8326894f) (w 0x1a660bc8b3105f1 0x183234dc4ed0935 0x125a306c13f027a 0x164c2b246a382da)) (q (w 0x1c1e1c48a528dc7 0x287a385c1fb0655 0xd7c296408b8116 0x223e08988cc90b7) (w 0xc9a466c59707a5 0x21cc2e5494385e2 0x214c54148738902 0x25f41d680a092ef))))) (q (q (q (q (w 0x5e459043ad8a92 0xc441b5854c9307 0x164427885f89347 0x269e0278786934b) (w 0x28562da89f58f12 0x15f64f5857d0b61 0x2b72529c2d90b16 0x2bb44d54a5f848a)) (q (w 0x12c44db49ab92c6 0x17bc20e81b294f7 0x17dc1688afc883b 0x13ac2788806950f) (w 0x2b0610f82709547 0x2b3e00180b10f41 0x21c4570c1410ed1 0x174c2d64aed8362))) (q (q (w 0x16b257bc3270b16 0x2be62c485738ae6 0x16f411e85511319 0xde4410498d8162) (w 0x16f41764afd9012 0x2c418f87b8960b 0x2b860aa8ae0961b 0x2bda58cc31105ed)) (q (w 0x1dc4064b1f85b2 0x3e4073874c9647 0xac448c82ee964b 0x2cc62ff86da965b) (w 0x1d542ff844910bd 0x1c72599c9571062 0x19259dc1e103be 0x67e0cf81990096)))) (q (q (q (w 0x1d6a59fc5ff10c1 0x1d825a2c14b02aa 0x3a43eb4b478286 0x1f025abc7450ef2) (w 0x2dbe592874301d2 0x2e1e3e48b4d0f7d 0x2e360eb81d90e65 0x220e1b4836d1105)) (q (w 0x11125c9c0f90569 0x7c41954b958282 0x28ae0588a2a972f 0x206a331c6630de1) (w 0x15ac4eb46f18b0e 0x202a4ebc5cb09fe 0xa3a5ccc5530aa2 0x29a52eca5d0016))) (q (q (w 0x81c1954b9b89d2 0xcf41a28a12973b 0x279c3ea4a13867e 0xa243714b9f8162) (w 0x11a620184688dc7 0x120a5d0c58f1239 0x6c22d2c5bf0b4a 0x7225d1c15500e6)) (q (w 0x1e025d2c4e903e6 0xddc0e34ba780e6 0x12ac254868886ef 0x12ae1c485488953) (w 0x2a62344c3891129 0x14543784a9982da 0x2eae04681c89753 0x9ca043c0871295)))))) (q (q (q (q (q (w 0x12bc3b34095812a 0x2eb604081b09297 0x2cda4dcc15f1371 0x5443004baf842a) (w 0x2ece28a8ad09763 0x19025dac1410ecd 0x5542b846df8dbe 0x15c61b783831026)) (q (w 0x228e0c083831145 0x12fe28784bf16c5 0x2ede3b384af0db5 0x18d25dcc215056d) (w 0x17f444f41898312 0x2a144db4bbb8946 0x23bc4928872950b 0x2ef60fb832a90e7))) (q (q (w 0x1d9c25a81ff1115 0x2efe3f6813b0282 0x259a5e0c1f7145d 0x17dc5d98bc38442) (w 0x2f1e25785cc978b 0x298a5e2cbc514c5 0x185433c4bc9899e 0x2f2e18b832a8c2b)) (q (w 0x1d325e2cbc51035 0x6d25e6c7671782 0x2c41768bcf9162 0x5545df881297a3) (w 0x2f4e1b48360977f 0x204c4e08873116d 0x12bc2fe85b90886 0x180245bc7670612)))) (q (q (q (w 0xe425c4bd581ea 0x3240618167026e 0x144a01cc7ed051e 0xa3a09bc4d51776) (w 0x1c0c5e3416781a2 0x7845e64bbb8ce2 0x2f0a5e3c72f03c6 0xed42974bcd8a96)) (q (w 0xb9c30c4bd784ea 0x2f6631980b1035e 0x2d8a5edc4e30929 0x1d325b1c50f08b6) (w 0xb0c1648329040a 0x2f7e2a58b7097bb 0x20625f0c2d7064d 0x129436d4be38a96))) (q (q (w 0x2f9e05885bf17cb 0x166c4ae87ed0b31 0x2fae2888a6a97d3 0x2afa542c7ed1509) (w 0x26ac1f9496992d2 0x84453549ab8a2a 0x25a628a896897db 0x504257861505d9)) (q (w 0x18562fe85b90162 0x26260588989055d 0x206c5f7c709024d 0x1f044c48bf184fa) (w 0x20642f6881f0b72 0x2cdc40c4bf38aa2 0x206c5e287a90aa2 0x1f5c5f982150e12))))) (q (q (q (w 0xaba5f9cbc50f52 0x268413e857112b2 0x256640f80b1024e 0x98438485ed1036) (w 0x1f5c3e08bf3046e 0x20142a88819102a 0x2fce5e287a90aa6 0x73c0fb86150ecd)) (q (w 0x1cba30ac81512ae 0x9945fac0730782 0x9f417486770caa 0x16e4058858f024e) (w 0x154440c87d7103e 0x206c3d48553100a 0xdb401c4bf7978a 0x1cbc25c858f024e))) (q (q (w 0x13b40ed84971036 0x204c3b381b30ae2 0x5540a0863b0d7a 0xba45e886790276) (w 0x2fdc13182a3054a 0x16e405887ed0c2a 0x20544ab87d7103e 0x154c40285511032)) (w 0xb243a68bc50f52 0x1f0440e878117e6 0x73 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,95663820357678),(23,227808473021290068920909422617),(25,36889890439082396214408305104420814911),(28,2810231492345568864990788637366590287250849834),(35,126033247002113479417102347),(39,133606434652190),(47,2028404384167642876792489273040902),(48,927828394320977935),(51,5903660744853049917576),(54,12617769117),(56,12322816897840499007495),(65,106390195037559124554080288),(67,102816082436235),(69,12215107647),(74,113811198918795),(82,927837191354318991),(83,1294399),(88,516155),(92,999912930018443339),(105,8633923006042299809963),(112,55616491363022193669849224),(120,1094503916430278856),(121,16309379143),(123,8191345281055881117843),(127,9076640358562769608851),(133,8670969634721742938251),(139,123705729695894),(140,12349333657),(141,11745411211),(144,12765709898993713274909),(146,12618009843415447429145),(147,9298276041113441493170),(153,55918722804413952234209420),(155,37782510941167465194053654),(167,8191075032089131860107),(179,116010960470195),(190,539798683541831705747122258066),(191,981886983952629915),(192,117661569892447),(193,1302681),(194,123705661710351),(196,10589007627789250822204),(198,25942769225118331704216394937337061905981616824326),(207,8117414157133615890576),(209,222104436137990),(211,15168364751),(214,10738712639),(221,100617059385486),(246,999886538719502471),(261,161631296610310),(262,10994736881380184383498),(264,2900067),(265,1819509228529090594),(268,1468216364308684806),(269,161631833481222),(273,12282224797),(279,118209178230830),(287,896305464738879200474060775435),(288,1378133375302656018),(293,8670987639222433071242),(321,623996742129862807912986591380),(322,1522266157712302098),(330,104878816352577855496470570),(335,1253409),(345,13892968583),(348,842273747646005278),(352,9076640358011872919699),(389,16309248159),(396,824254399991365678),(397,139100570247325),(398,240187873930720264126225162266),(402,932333644156207256),(416,16510476447),(417,981886983818403975),(424,10551974489564368805902),(425,1468220762355195910),(426,16617053857904990317674203731435069449),(428,1135009371282956318),(429,1108003719725891726),(432,963883583378350214),(435,240188176162233725026115518486),(437,15771877406),(443,67102541172092063523791002),(448,12175328519691929477130),(450,990912328639307915),(451,16510574807),(453,128657491869899),(454,138555109933185),(455,128656686538890),(456,128657491845258),(458,1914080424335327244),(460,74357941011906633402073300),(461,8929066404872709161106),(470,71032730596379588467744902),(476,2596457951153051749319410840993824),(488,819750799357239312),(489,135252279746710),(490,13872496542762679066649),(494,1433742),(499,981902380739747986),(500,1089988771796639890),(501,4990071992580751785762063203352722),(505,16309379270),(507,126034796753829742013726740),(512,9150422813659485626426),(516,15101001881),(524,986391685037899935),(526,708137671482750790520034025486),(527,2474746153001084556514479980462106),(533,74659250003492617552347278),(535,9076888057641853968550),(538,8080642281020750913695),(545,16510574751),(546,708130114515642441191771029529),(547,1139544311555875029),(549,1013430876867412128),(550,136903762043074),(553,9076816017092259725506),(558,10588976097642378879001),(559,136904298930370),(560,123709622337689),(561,136903761871001),(563,1117015867454570648),(564,9150688561780017922200),(565,1099011912359174291),(572,16711876761),(573,3813816732415768103091356063246359810049040406),(575,2474746153303426691882579531448342),(579,2596388618048186419132697921404950),(580,21270041497080665636292930020198055958),(583,16980074656),(588,133603213639863),(591,16309248215),(595,1089990967061094493),(596,123315045737123898500644930),(597,1058470171944239243),(604,995415927595483293),(606,2028466291749516073564784185065478),(607,68010268680575800996765841),(613,11745353863),(614,1053958323832209555),(619,8080606260471344087182),(649,10551947470165694996502),(651,16242262243),(653,24160051272),(654,1675407238955171892),(664,16510574799),(666,16309248207),(672,767559398716689967782268444694),(675,16309149855),(682,138551015891115),(683,136356019740883),(691,1135009922381373594),(696,57493877713855375860888194889378390047),(697,1139547611433164984),(700,73449401725068866288173190),(702,1135044011805786296),(703,1117027411990913211),(716,136905708028088),(718,6937411064062484277705970576605191),(719,846779545692643467),(722,1906774311216278323433512003518490),(725,1843353),(729,16980582616),(740,9150404799260976144438),(746,12416573582),(756,304559849242337851056201089046),(762,128150859795137595272052798),(768,14351864145614343323654),(769,74659249998991766704029835),(770,16980582643),(771,14647012050793696149510),(772,128451098641342737766514699),(773,14942159955973048975366),(774,123615100178952994481725446),(775,1842027226665943074),(776,101167352111254),(777,291315936910127690783318195367273813950478),(778,37222724716295764573343391467725733919),(779,3547451),(780,124826313791197365041610814),(781,1747451634491162658),(782,1769969632628015138),(783,1107986675684237351),(785,3318039),(787,3449113),(788,3514649),(789,3547417),(791,3350811),(792,3547421),(793,3383583),(797,3514655),(798,86745150473336546038366270),(799,1805998429646979106),(800,130568711434366853621465150),(801,3186787),(802,3187015),(803,896305464738879200475201789994),(806,3186987),(807,11031450212346624032774),(810,3481903),(812,3547439),(814,3186995),(816,14905523218638552064018),(817,3055923),(818,2892087),(820,91580484546663522352119846),(823,3547447),(824,3383611),(825,3416379),(829,930969599633477189229053665305),(831,124804368777350),(832,3285319),(833,2028466291749516060052333485178886),(834,3318099),(835,12550668445),(836,71032472540145679284093014),(837,2039996),(838,2393557082885273603167948818817038),(839,133050705985670),(841,12212194982943049449538),(842,1053922586415644778),(843,3383631),(844,8191340768108727459987),(845,986403781008244890),(846,102816082550923),(847,3514703),(849,8191345281055143190685),(850,20272633710031183635254380965589630998),(851,788217355763310608),(853,10551929453568162258970),(854,777463220266303735857462722591),(855,8670987648019868237962),(856,927821796849270862),(857,3514711),(859,2810167),(860,2842911),(862,3514715),(864,2974031),(869,113811198918815),(870,302083665936084429574922018841),(872,316941969755165780562046828561),(876,106390195055573523063111709),(877,2596450522304369846280947382075424),(878,13318846477486608433158),(879,21270122678717397669908923731241418778),(880,3416427),(881,1099011913835569335),(884,12765561280205473407007),(885,309520677191744295699076333600),(886,292183168932524154519998906393),(887,1058470170803527855),(888,133055269232695),(889,316949526353235657380768178207),(891,316948316947818711784551399446),(892,309520677191744295697331257375),(895,1427413770109361527243751217473391537794039839),(896,76170591776981236353024093),(898,2596457951153826611659594451877950),(899,8670969634171383144587),(900,2023510),(901,12617752721),(903,21270122686147456569133365357963624504),(904,1053945679448522926),(905,139100570230937),(906,126941933975522966097346622),(907,8633918497494601515146),(908,13023977845518911635516),(909,11326598117525976858630),(917,990894733030301844),(932,1089994265327247447),(954,1008923974476701785),(978,8302021228151058964634),(1060,174244844984052921712963823354959966216206),(1061,2231297813007937158925895378059278),(1062,103366643826715),(1063,3449209),(1064,16712122584),(1065,9298280544713001607352),(1066,21270102396309607517792518952217673760),(1067,2596448046424512636449281829961760),(1068,2892063),(1069,135254359982215),(1070,21270122678717397670044048764036431898),(1071,21270122678717397780733520955706949664),(1072,2596450522304369846280947113639968),(1073,3547423),(1074,1058448728514674830),(1075,129359785614752224446758974),(1076,2482463),(1077,999912926259798087),(1078,8670739917045080899614),(1079,128657491705979),(1080,10551947470165694996494),(1081,4650040252121596086284948347598748770292432922),(1082,136351656632407),(1083,136353804632183),(1084,91277847263391892245962766),(1085,8965991420966902775942),(1086,3689592037712513564690),(1087,15100993695),(1088,136905506881720),(1089,133605361377481),(1090,91579599102934788543299598),(1091,1843415),(1092,123705729663118),(1093,8302025745496863408282),(1094,9335174032860487762098),(1095,968375087236792467),(1096,1818839),(1097,8191286710067912761498),(1098,963850593868234838),(1099,999886538785611791),(1100,3514721),(1101,3481935),(1102,3449143),(1103,10589007612394208985120),(1104,316941969902528046926471020558),(1105,1058463573800632415),(1106,1139531115805270173),(1107,707150362641645626),(1108,3383643),(1109,1507389),(1110,1135026965348048954),(1111,1053942376617959478),(1112,2580767),(1113,981864992377716826),(1114,1053955574717079606),(1115,2743322449440373348463414557005290846961492000),(1116,1008886590141939808),(1117,837749804301860922),(1118,9076888057641853968559),(1119,1139534414675984537),(1120,1139534415615557826),(1121,12282355882),(1122,1253521),(1123,93698576846899878155304982),(1124,122060556427459),(1125,3383607),(1126,12349530262),(1127,94907281323600021660590106),(1128,9076743940254351663158),(1129,86744781268205005653196822),(1130,3449175),(1131,2810143),(1132,2393557092557860841790336626057242),(1133,3383639),(1134,1135043459901522039),(1135,2547999),(1136,1117005969500332110),(1137,963870386419589150),(1138,819735405792378934),(1139,1135007169977966679),(1140,1107986125593895062),(1141,9150593984536427307062),(1142,2892119),(1143,3416445),(1144,1117015867252465760),(1145,14315123807345938333762),(1146,16510623903),(1147,1117010367815278650),(1148,1117010365936230430),(1149,1116992773750186014),(1150,8191142586633432547467),(1151,986376289995923603),(1152,8191196629828960985235),(1153,1139547611231617208),(1154,139100771729562),(1155,103366643826827),(1156,67706745750898610778406958),(1157,716150965162065966),(1158,842260551895662682),(1159,129205167055014),(1160,8191196638075298168971),(1161,986404327542382734),(1162,932341340804694166),(1163,1117015865104982112),(1164,2580791),(1165,1139547611231699122),(1166,16510623951),(1167,12282355854),(1168,2892111),(1169,139103322218690),(1170,3416411),(1171,1108019114768220338),(1172,1134993976173994014),(1173,74961296747737513472761911),(1174,139103322218574),(1175,1013431424408059958),(1176,1139547611433165016),(1177,139104933011672),(1178,2744607),(1179,272370687510544460494508605457),(1180,136354475286653),(1181,1117015863494451230),(1182,16510402735),(1183,1117015865105063990),(1184,2393542236974530736983432948293646),(1185,102816686694571),(1186,13289054383),(1187,1053955573106466846),(1188,8265123215508995563547),(1189,7895909093815544946774),(1190,113812004266123),(1191,21270122678717397669908908336199417870),(1192,1058448728716075162),(1193,1053965469784858720),(1194,1135030266030686301),(1195,1835103),(1196,12656157518217340783488167329753554320910092444660007608565791),(1197,124524082331790107717861432),(1198,16576872534),(1199,3936217655110472940055403155513522409217073162),(1200,247607957051759257103510880262),(1201,16711958744),(1202,873792346357121158),(1203,128655344132262),(1204,940909694455336055701867806780),(1205,11745288327),(1206,1121529913046393045),(1207,1135030266232463516),(1208,138550948855964),(1209,9150422825756194070571),(1210,14228775106),(1211,9298280544713001337015),(1212,129207784136843),(1213,8670969634171181908110),(1214,129207784038539),(1215,106692426492474327390945336),(1216,1139532216458084546),(1217,8080547705428576125083),(1218,139100838338653),(1219,8191345281055680061587),(1220,2474746143630839403718395256193062),(1221,3481963),(1222,3947936531135578103834),(1223,109412288176132713290883119),(1224,86441553801710807428620317),(1225,1103514963975757970),(1226,1540279),(1227,21270122678717397669908923731241484330),(1228,122060489121946),(1229,2535600817613336264246904549015577),(1230,1013431972620615830),(1231,139104597278907),(1232,133606435012778),(1233,103916399476766),(1234,16309215439),(1235,133601266843678),(1236,123709622509762),(1237,1121531563454849218),(1238,1013431426891710658),(1239,930969599633477189228986564633),(1240,15680281962287978856490),(1241,2028404386284037923462672724082694),(1242,11745444000),(1243,15101231298),(1244,8191075032089131884683),(1245,4612122919272249032733),(1246,1013431976714641568),(1247,1072092949616224241833814147103),(1248,8043744272225300602907),(1249,21270122678717397669908908336199450646),(1250,1108019114164330709),(1251,139100771664026),(1252,6715398548333900587023),(1253,86745150360733360006561824),(1254,21269615559050744104900861743958540310),(1255,86441406115155582617075737),(1256,1094498968359362743),(1257,837769594638655542),(1258,102816283861146),(1259,34714589156726000643415838341438329666260538196000),(1260,2028466290842674116885172300431366),(1261,16510427302),(1262,1108019114164265138),(1263,8634076146574324023502),(1264,2393557082885273603167948818792462),(1265,986391685037965471),(1266,316948316947800696835144941590),(1267,102816552321087),(1268,103366442328217),(1269,16712106168),(1270,104576031414278396255133725),(1271,10589007612394208952352),(1272,12617777209),(1273,86441664356061815668711446),(1274,10604068894),(1275,5756068777307792465944),(1276,4908892835657731691631724427624587),(1277,316941969755089202875707113494),(1278,2596450515956845183492593700569114),(1279,104877783118695159373676558),(1280,11585118260682304167978),(1281,86744781268205005653295126),(1282,2040030),(1283,102815746990234),(1284,123615100291544634567647238),(1285,299607786669183913019509448718),(1286,21270122686145037905733796470563684377),(1287,174244180207763565984792705282789303648285),(1288,16510632119),(1289,1135043462049980611),(1290,86869808209950),(1291,125733008155908336922640446),(1292,963870386017198219),(1293,174245343525700791347576193596172657754141),(1294,136905506881749),(1295,100067236364351),(1296,16510632071),(1297,12617969311018801094687),(1298,13023977845518911832156),(1299,73450914385104509913620614),(1300,16711418009),(1301,2596450522304369832751454587600922),(1302,21270122678717397669908923180881625114),(1303,1310873),(1304,106691171848117653227126806),(1305,21270122678717397669908921531949793302),(1306,67103500276667713489895563),(1307,1310777),(1308,2596388618048186419132697921404942),(1309,10551929453568162258958),(1310,2596450515956918974974136896716826),(1311,104879037767555983658958910),(1312,14832836802),(1313,1540129),(1314,3652752582862803386374),(1315,1013431425616593053),(1316,136905708208281),(1317,8191340772507713495199),(1318,2596420805395976125840942247968782),(1319,9076816015442455363778),(1320,21269879237803836422888998895360401425),(1321,16913473778),(1322,767558490878627124790486777887),(1323,102266258841655),(1324,102816283877533),(1325,8191160601031942029459),(1326,6973707029460473462955),(1327,15772115119),(1328,1089974476467519658),(1329,1990878),(1330,102816283967515),(1331,86441110967250403264249873),(1332,104576695564619044209549341),(1333,1630361895557357615),(1334,14564360395),(1335,16712106200),(1336,14020376746725966037084),(1337,128654538793103),(1338,1008906382693105727),(1339,12617777305),(1340,134156727763122),(1341,123709890977986),(1342,38689980096166526353399833),(1343,16712098008),(1344,174244180207741280948133225608828426600473),(1345,16711876791),(1346,1121529912979275862),(1347,1004403333962866838),(1348,136905507037400),(1349,1139531114798727325),(1350,9335052420825128337562),(1351,1139544860908806301),(1352,67103463572353292891824282),(1353,873790146729861258),(1354,1818807),(1355,3874266661626332119106),(1356,71032583247640519492722845),(1357,135255098179655),(1358,135252279746738),(1359,133606435135689),(1360,86441406115155032525709329),(1361,122609975640142),(1362,9298167905236373741599),(1363,9076798001593969664135),(1364,118211728695490),(1365,16577380406),(1366,16309076134),(1367,1008927827197239452),(1368,856691383371008017142481829967),(1369,240187873930756292923244126234),(1370,1008925627905638552),(1371,999919527357120666),(1372,16979853469),(1373,1139532215182966941),(1374,15168364745),(1375,136905574211810),(1376,11745443975),(1377,133606435119305),(1378,86441553801713007995387935),(1379,139098959618201),(1380,119309226336310),(1381,11745239175),(1382,2039968),(1383,102266259095598),(1384,16510632111),(1385,1058449279075868826),(1386,133606435135701),(1387,8191286724913870004363),(1388,999920078253801619),(1389,12349333649),(1390,1433770),(1391,103366643761299),(1392,981870484633411611),(1393,124524082223690521716129824),(1394,66496823744058005491155082),(1395,86441553689108172293513230),(1396,1008909133150576736),(1397,5829873742162616893457),(1398,5801308935653081399160779732934670),(1399,135255098441767),(1400,16510623959),(1401,2015327),(1402,873796744135131270),(1403,16980582584),(1404,139104933011640),(1405,74357904041848494076903570),(1406,8265123242997524987979),(1407,968376734960574611),(1408,76473561110659443088392348),(1409,1089992620221554834),(1410,94904624722236330264051738),(1411,9187491980684071288992),(1412,102266796490815),(1413,174244844984052921712521101505437341310998),(1414,102266795712559),(1415,7600896314770914394139),(1416,871548477895258300936769241117),(1417,981902378725728346),(1418,2393557092254485621197366150553614),(1419,29319808766377181814431770),(1420,139100771729578),(1421,8191142586633432539271),(1422,981886985562701887),(1423,2072825),(1424,873794546387083410),(1425,1089984362675576847),(1426,963853886832238615),(1427,873801694353678506),(1428,136355885498589),(1429,9298276041113441419442),(1430,20273120413575596552402615038329962518),(1431,264948488215860274008162517009),(1432,2474753588802381252976714076110880),(1433,40213690508615571774412528589986054176),(1434,1108019114768122022),(1435,135256239595686),(1436,12416573610),(1437,684626314707345437),(1438,1134992874514653275),(1439,2474753588802381252976713807675424),(1440,9150287705671201398812),(1441,9150566928848098377817),(1442,711654509138894875),(1443,6862891406993494630427),(1444,16510541983),(1445,1761439),(1446,100949364703454595472023566),(1447,16309272791),(1448,8191322730618527391891),(1449,70730351788228314701971594),(1450,8191142586083341156487),(1451,7896044219949998620695),(1452,8929070911221920907410),(1453,138551015891110),(1454,16309215391),(1455,16510632121),(1456,1008906383766847551),(1457,68010268698590199506215057),(1458,873796745745850506),(1459,67404772608979124291420298),(1460,8670969634721742692491),(1461,963870387493060671),(1462,16712098014),(1463,963870386016215063),(1464,128655344214191),(1465,65289410570967669760229521),(1466,16980074680),(1467,12617834656),(1468,9076892583232787726514),(1469,70730462473201304657838274),(1470,2040052),(1471,8043492043707663343646),(1472,856691383371008017142481805338),(1473,14228668561),(1474,8191345281055680061597),(1475,6774904225824438300010909658431502),(1476,8670987639222433071251),(1477,1499296),(1478,1008885483583037465),(1479,11745321099),(1480,1117015867252736089),(1481,767558490878627124790486679583),(1482,708130114515660468784554287129),(1483,12617769105),(1484,128656685785135),(1485,15101321279),(1486,15101034641),(1487,927841589534507071),(1488,16309297359),(1489,5801001906877113450976767297970193),(1490,123705729695886),(1491,7895918079570966880271),(1492,1058470721364090935),(1493,8191142586633432547473),(1494,708130115142863273691581767706),(1495,135256239595559),(1496,963137300016918435382201303046),(1497,135256239595695),(1498,7895909072372517560347),(1499,2386392093709918877597670382224334174214930464),(1500,93697912764113224611545110),(1501,95207631224151947293982749),(1502,12617752729),(1503,8301998650772515184667),(1504,1286297),(1505,15704998063),(1506,117660227854422),(1507,963849491604750369),(1508,1990751),(1509,138550948659356),(1510,16980066479),(1511,95206376561778125976027150),(1512,2474686722508953642401609564733454),(1513,117661570228358),(1514,963137299869344482792256454666),(1515,9076816020390324592806),(1516,68623991723012647552116078188739944470),(1517,1013430877135978650),(1518,68009973406529694936277047),(1519,139100704678063),(1520,1540249),(1521,139102583078998),(1522,21270122678717397780733520404206059549),(1523,2596440616365724295151123026935837),(1524,136903560462422),(1525,1630427866859003951),(1526,1630497685847367727),(1527,9298276039463636713558),(1528,9298276035064180162611),(1530,7896138755952708149263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2095307,get4 s2095307 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2095307 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0c35f89bf1025 0x49c4d0827d0ae2 0x207c2dc80b10b1e 0xe411b881b054b) (w 0x206440a87810fae 0x1ea42a988050aa2 0x2fc44f04039978a 0x2dbc39782c900e6)) (q (w 0x73c0fb81fb0e9a 0x20642f689570f82 0x9924dfc81d0aa2 0x17b43e08baf0cd2) (w 0x9f42a888190b1e 0x2c42c7812717ea 0x154c40285511032 0x1f5c5e287a90f02))) (q (q (w 0x26fc17f89f11036 0x207c01c83090ece 0x1f5c5e287a90f02 0x163c4f8895884cb) (w 0x99411b82611036 0xbfc1848767137e 0x207c3e087d70072 0x20642f688150f02)) (q (w 0x1ea42a988050aa2 0xc243b34039978a 0xa3c2b88b8884c3 0x9f4157866d0d7a) (w 0x207c3e080b1024e 0x20142f688150fae 0x206428a858f0aa6 0x9965e287a90aa2)))) (q (q (q (w 0x207c4df82610c29 0xbfc52e82a484c3 0x1d341308127065e 0x163c13282c30592) (w 0x206440a87c10fae 0x1ea42a988050aa2 0x97440d881d178a 0x1ea43c0803904b6)) (q (w 0x162c4d54039978a 0x154440c80391036 0xe65e287a90fda 0x13b424b849d0b99) (w 0xbb409d81551026 0x2682093c5b90162 0x17f42b88127046e 0xba413e8bee84b7))) (q (q (w 0x97640f85b90162 0x9864d0836f0749 0x2014040825d046e 0x1af434f87a904b6) (w 0x1c0c320861710ce 0x255c2dc88770c32 0x2c440f88150bfa 0xffc4e2819c84b7)) (q (w 0x13457d84d707ce 0x92c005897d00ae 0x1fb42c785151342 0xbfc026c571178a) (w 0x1f5c40f83090ece 0x8543848b36833b 0x1ea43eb80b104da 0x3d44b0425d978a))))) (q (q (q (q (w 0x8ec17181b501de 0x674402808104ba 0x1fac12d83070606 0x1ea43e08795102e) (w 0x219c35e863b178a 0x16e443b86410cb2 0x207c40a85fd12ae 0x25d20cec7d70162)) (q (w 0xdbc29f851113ba 0xba413e87ed024e 0x8f4058881f0b72 0x2fb2093c58f1032) (w 0x85c504825b8daa 0x49c402808104da 0x2c43ca87eb160a 0x96a12ec819047a))) (q (q (w 0x1e5440b825b8c1e 0x8f45008a170dc2 0x17f42dc86410c2e 0x28b2132c3070162) (w 0xa96058814d0502 0x183e03c807d12c1 0x67440c826504b9 0x19645e287a90f82)) (q (w 0x186438186410c2e 0x16e443b8a170dc2 0x255c40f88150bfa 0x1e0440d87d70162) (w 0x15c426b419d8072 0x1fb40358081100a 0x9760aa88130276 0xd443a682db17d1)))) (q (q (q (w 0x97640f825d04cb 0x6d2026c04d0fad 0x18561368571854e 0x1d9c02688050102) (w 0x28b417682ff0612 0x18ec5e287a904ba 0x185c32c88670d7a 0x2c42fe85b90c82)) (q (w 0x9763eb881f0f82 0x49c402808104c9 0x9b2093c81f0bfa 0x1e5440b87eb0c1e) (w 0x1e42b88a2c8c1f 0x85c30d860102a2 0x97409383070c1e 0x185c38186e11402))) (q (q (w 0x285c152863b0cb2 0x1fac43386410c32 0x1f040588795102e 0x1f5c2dc8bc50f52) (w 0x992093c81f0bfa 0x99632b825d8c76 0xaa4174825d0cf1 0x16e4058826504da)) (q (w 0xf04402425d903e 0x204039872f04cb 0x2f143d4825d054b 0x9763e081270fae) (w 0xbba2b8c14d1761 0xaa430d8571179e 0xaa60588217055a 0xd443a682db13d1)))))) (q (q (q (q (q (w 0xaa413686570c76 0x2c43ca88170fd6 0xbfc3e085b90f52 0xc243b38303060e) (w 0x1ea4093825d054a 0x49e3eb881f178a 0x1c0c11e89691031 0x17f44ab85b90c32)) (q (w 0xcba12ec0b1102a 0x6c43a681cf05b6 0x13440242a586a2 0xb8c3b382a50102) (w 0x1af412e82ff0612 0x1f0405888670c76 0x206440f85fd0b72 0x255c40a8127047a))) (q (q (w 0x1365e287a90fae 0x15d41a48a9f12c5 0x20640268ba9157e 0x1f5c3f68127047a) (w 0x255c5e287a90f82 0xe40ce881b102a 0x2e8440d40398f02 0x1363d48553100a)) (q (w 0x19cc50b8ba10301 0x207c40e85fb0b72 0x2f1401c804d10ee 0x2c417687d70162) (w 0x1e0401c8bbf0b72 0x26ca093c81f0fae 0x185403c819d80fa 0x1904516863b0cb2)))) (q (q (q (w 0x1e5440b87eb10ce 0x16e43d487c10162 0x1e045df8bc5009a 0xc1c40e85fb10ee) (w 0xe43eb881f024e 0x49c1de8180824f 0x3d44d941278072 0x1e5440b87eb036a)) (q (w 0x219c31d82390476 0x17ec2dc8a2b0162 0x205c3f58a2b033a 0x8ec5df87c10f2a) (w 0x6062fd85b90472 0xada077c0ef17a9 0x186c07781b504be 0x19bc0c0830305c2))) (q (q (w 0x1fac43386410c76 0x1f040588795102e 0x8ec2fd8bbf0b72 0x228c4d041818472) (w 0x8dc11e88190302 0x1ea440e8877024e 0xe40268781103e 0x26ca026c7d7178a)) (q (w 0x49e11c823b042e 0x206c01c8a850099 0x154c2a388048073 0x7a4538832a809b) (w 0x16e440989c10946 0x60640a830b0bfa 0xc2419581e90ecd 0x2c40c082ed05fe))))) (q (q (q (q (w 0x2e4450d41818b72 0x73c0f481ef0ece 0x67640a85fd12ae 0x60212ec2ff0655) (w 0x13450b88ef0ce6 0x20542fe89570b72 0x128c2e641818162 0x298c277881304bf)) (q (w 0x13450b88ef05c6 0x20542fe89570b72 0x23bc12f42a58162 0x26ca154c5fd142e) (w 0x1440b888950026 0x205c3f581c70396 0xaa440984ef0f2a 0xcb416182b501c6))) (q (q (w 0x205c3f58a2b024e 0x134320866f0f2a 0x20542fe89570b72 0x97411c823b0162) (w 0x1f5c40f80390f82 0x6041528bc50f52 0x1ea4058804d033a 0xe43eb85b9178a)) (q (w 0x4e40d8877103e 0x2b340f484431381 0x4c01c87d70b12 0x6062fe8bba809b) (w 0x604175827d116d 0x73c0f487670612 0x172a0c0c5b90162 0x604566419d8946)))) (q (q (q (w 0x207c3eb8589009a 0x4c40a89570072 0x154411e89968027 0x4c40d404d8162) (w 0x6062748a628027 0xad2152c7090bf1 0x60400942a9946e 0x38c46340138072)) (q (w 0x9b40358889065a 0x4ec582403983e6 0x1ac3338ba50ce6 0x8f4058826d0072) (w 0x4e009881a8073 0x2f143d4855117c5 0x85429442ad8026 0xbae2c78b3685c7))) (q (q (w 0x1e02181c0430a79 0xc543b381410306 0xb243a68327060f 0x110e15a832f8586) (w 0x7340f484ef1381 0x38c0d28781038a 0x110c2a3c06b0276 0x2c411e8b0504da)) (q (w 0x15c616183268887 0x9b42a382b5060e 0x1a22183c0b105da 0x14a4409822707ca) (w 0xb944d0836f090a 0xf543a68307046e 0x15a42b183cd0ad6 0x213c43386bd04fa))))))) (q (q (q (q (q (q (w 0x206428a858f0e2a 0x285c33986590886 0x17fc05886410cde 0x28ac19782ae860f) (w 0x17fc320866f060e 0x1b4c5f643078162 0x2064181832f8c16 0xa0409382eb05da)) (q (w 0x2c43ca88170fd6 0x2f8a1f2c217042a 0x19cc18383e5009a 0x17fc0588a170dc2) (w 0x1f043eb82ad1036 0x255c0098bc50f52 0xc1e40a881d10ee 0x2064221c54b0025))) (q (q (w 0x18563eb860f8b7a 0xc1a32bc5bd17c5 0x1e430543078c2a 0x2c7c183407980fa) (w 0x8e4133407d8026 0x9b2133c0b104aa 0x190432c8a2d0a8e 0x24ac19443078162)) (q (w 0xc1c11d80ef0f02 0xadc16182c70c36 0x1e41ea80fa860f 0x158c369856b0c46) (w 0x206453585110422 0x15c415a80190886 0x9f414082e104da 0x1b8417f87950fd6)))) (q (q (q (w 0x1c54427866f142e 0x17fc32086590e12 0xab440d80b1103a 0x255c40a807d10ee) (w 0x1f5c3e08bc50f52 0x6418382ae8033 0x1e5440b87eb04ce 0xbfc5e287a90f82)) (q (w 0x1904337865900fa 0x20742ff8877055a 0x1f5c0588957102a 0x29ac0208a448033) (w 0x2c412a88790a7a 0xb84175881904b6 0x205c3f5827f0502 0x10610b82150f2a))) (q (q (w 0xcba03cc5770bb1 0x1e543f582b1016e 0x1d9a07dc3030162 0x84617f830513d2) (w 0x180433e81450619 0x1d34108861b0c7e 0x3ec16182c9058e 0x28b417588190606)) (q (w 0x17043ca88170fd6 0x19043378a170dc2 0x8f45f140fb8162 0x1b8402080fb028b) (w 0x2c43208659142e 0x6440d8217042a 0x207443b85ff055a 0x2f143d487c10fae))))) (q (q (q (q (w 0x1f440a89570026 0x1f5c3078013163e 0x1065b787808033 0x2efc071899d0f01) (w 0xbb415a84cf0276 0x1954339889d0bea 0x1f605886510ca6 0x19bc17685470569)) (q (w 0x2c450b86410ce6 0xbb448c82b481f7 0x3ec3c081a90356 0x2c403e826d0072) (w 0x1b841f2407d847a 0x206c0588a170ce6 0x2f8c03e870915e6 0x45c3c0407d8f82))) (q (q (w 0xad409d8bbf01c6 0x194c339889d160a 0x61207dc0b10ca2 0x2c407d826d0072) (w 0x2045e84039847a 0x139c3c08805177e 0xe41538a6309d2 0x17842a58819047a)) (q (w 0xe63e0881b00fa 0x1e0203ec20514ed 0x15dc4db40fb8302 0xbfc49187ed0bb2) (w 0x206c43b87ed0072 0x1d341028a368073 0xab401c81818592 0x2f143d487c10fae)))) (q (q (q (w 0xe640e80190026 0x14b4012803b06c1 0x1fb445f82d7046a 0x2dbc47a8780804b) (w 0x227438482b1004a 0xba44c48675042a 0x6040a287c10162 0x2dbc59640258f82)) (q (w 0x3ec3e080b1177e 0x152c03e8819047a 0xbfc5ee802505fe 0x1ea43e087d7004a) (w 0x207400c8013178a 0x9640d803910ee 0x9201cc8c10a1d 0x4c32b8013163e))) (q (q (w 0x55443940138fae 0x135a012c5b90946 0xee2a4897d00ae 0x2c40aa88cf0049) (w 0x46c5b240258b72 0x1f611586110576 0x284207dc11b16cd 0x20443841458b2e)) (q (w 0x16fc1bc898e8303 0x80c5b141a98aa6 0x128c4e58ba28357 0x4a108c5fd0162) (w 0x203212dc32d0596 0x2092133c83d0a9e 0x210a153c5b50b6e 0x1c6c12042ad8b06)))))) (q (q (q (q (q (w 0x211c2518828855f 0x16d42a7886085c3 0x28ea181c7bf0f92 0x13b4407430580ea) (w 0x15444fa43079052 0x2411480fa861b 0x8a6121859e8013 0xcbe3c1830d0dd5)) (q (w 0x10f441484a30a01 0x18b40ad43e58d9e 0x20418344438c0e 0x9b2183ca3b1322) (w 0x8dc2a3c1b310d2 0xaf417e821501c6 0x20c22b8c5f70576 0x20842db859f90e6))) (q (q (w 0x22e431a817b12aa 0xaf40718109035e 0x17dc07f813b106a 0x180656484788bc3) (w 0xa140ad862f0d51 0x17dc4eb40bd817a 0x18cc361863511de 0xcc419a842482b7)) (q (w 0x83c05d82ae8c0f 0x18427687308177 0x13b440542af80e6 0x91439a882500ea) (w 0x2b8a307c2af0006 0x2b244304615886e 0x106c518461b886e 0x106e2f289fd09fe)))) (q (q (q (w 0x106c20784170d49 0x1a5c20e83a68c47 0x17b436786c310c6 0x105c209884a883b) (w 0x1efc03a841d0a06 0x161c39285ed09da 0x10762fb85b0882f 0x209a238c4710bd1)) (q (w 0x16d441e462d8b6e 0x210412287b68c5f 0x251a31fc54f0aa6 0x13bc3b44651809e) (w 0x2cf425786538eb6 0x199e4e58a3a8caf 0x10ee1a6843b13c9 0x1d428088591475))) (q (q (w 0x254c1ae8b348cd3 0xd7444e8bb886bb 0x1cc51d894f0c6e 0xd7607c85870f5a) (w 0x18d233ac5531615 0x20844a489910b3e 0x1dac41a85f712aa 0x19f62a988088b3f)) (q (w 0xbce16d82f3064d 0x1cc15781430e3d 0x56c5648a3b035e 0xb6c17d82ff08f2) (w 0x1a9616d89428d13 0x3e4354c61b08f1 0xc17986a50d12 0x1a2621b8a4885e7))))) (q (q (q (q (w 0xbce2fb82f310be 0x18d420789250241 0x27240a18ae70836 0xbcc2c38b130ebe) (w 0x1cc45042f3881a 0x1cec415814301f2 0x255417987730f9e 0x185452442f38006)) (q (w 0x185651d840f8c66 0x154c3b287bf095e 0x3e436c875e8d4b 0x1a9430c894f0d86) (w 0x3e433a46a58bee 0xabc35287cf1022 0x1a9623784ed082e 0x9ca179c00305e6))) (q (q (w 0x253417888b30136 0x9ca04dc28d0d16 0x1b5603586d39286 0x28ec38dc8ab02b5) (w 0x1b4e0e786d300d6 0xbfc34546a98d52 0x10dc2d7856b0b96 0x17dc30c885f0e06)) (q (w 0x172e21b88508b5f 0x2c4c3af81430836 0x205e206841b8b0e 0x20ac0a180f9090d) (w 0x1aa4425c7730f9e 0xbcc2fb8955102e 0x73c0fb820103de 0x297c3b646a985b6)))) (q (q (q (w 0x21a63b288178a9e 0x21a425786d30c01 0x2b72300c1f705b6 0x1804408863f8c7e) (w 0x1ac10a82748c03 0x3e4369ca3b056e 0x12bc2d7486984fa 0x19bc434875f0f9e)) (q (w 0x180443386410c76 0xbcc35484ed082e 0x7bc10081f7039e 0x156c29442f385b6) (w 0x9c22d7c5f713d6 0x16bc422460185e2 0x18dc44e82b7042a 0x9f441586a99322))) (q (q (w 0x14b2439c0f90ee6 0x22de10a88a38696 0x227444d82b7074e 0x1d451d86370c72) (w 0x21cc2768811118f 0x17f43e7873b01f2 0x73c17985dd0bbe 0x9f410081f70bee)) (q (w 0x268c19342f385b6 0x7bc16d82f310e7 0xabc21e866685e7 0x272c4c846679052) (w 0x1cc38f48cf887a 0xf9247ac9911476 0x18cc36184ff10c6 0x1b0c27f843d108e)))))))) (q (q (q (q (q (q (q (w 0xe3433388f50c66 0x216457343e592aa 0x1d7c4e487c309fe 0xc1f2891991d6) (w 0xf964aa838d081a 0xadc19382150c01 0x3e413e8637113a 0x73c36a8a3a8c03)) (q (w 0x2392300c2d70c02 0xa344a68275043e 0x218c57387cb00d6 0x1d7c3e184ff0d9e) (w 0x13dc1f2860111d6 0x7dc0e7840d12aa 0x21d41c681ef0402 0x1b0c36c421f85e6))) (q (q (w 0x19d431987651022 0x2cc21f2c0f91476 0x1f3c3df84af0aa6 0x1841f2875f0f9a) (w 0x19bc36943e590ea 0x3e40e786cf10c6 0x1b4e04187708c03 0x1b4c2578083108d)) (q (w 0x297c18140838a02 0x20c30088eb0f9e 0x87c27683e50006 0x8040fb81cf081a) (w 0x21d41c6827d03de 0x13b43bf421f85e6 0x2f82179c32f0aa6 0x87e0f7821f1346)))) (q (q (q (w 0x1852300c68909fd 0x103a369c5f7055e 0x103c47a46d58bee 0x103e00185f70da6) (w 0x27243e186d515cd 0x1a944aa840f0ebe 0xb6c38d440f8006 0x1aac09d85668d4b)) (q (w 0x1a960e786a50acf 0x20ac369c143090d 0x73c07c86a50ee6 0x186c52446a583ee) (w 0x17dc0e786a50c37 0x17dc20689550836 0x8040f7821f081e 0x159a20dc1cf03ee))) (q (q (w 0x227c30d8567839e 0x253a30dc5f7039e 0x1d9407c8075102e 0x253a352c75f0e3e) (w 0x204407c80750c7e 0x1a9425787cf0e76 0x106c27684170c36 0x8040fb81cf081e)) (q (w 0x1662207c21f03de 0x21142b48417867e 0x20ac0a18481079a 0x106e3b985f712aa) (w 0xe9c1a584170a4d 0x226c20d84ed1022 0x28ec31a8639124a 0x105e39d85f700e6))))) (q (q (q (q (w 0x2b04139833f0759 0xc2a682450b32 0x177c2fe87cf082e 0x8040fb81cf081e) (w 0x87c16d85f703de 0xeb60f782db10e6 0x4841e689271085 0x10f441f88470ee2)) (q (w 0x1b0c43384ff0aa2 0x18d4319863b124a 0x255448c866711ea 0x21d41c685f7081a) (w 0x13b41f241218006 0x4861c680030242 0x227c51d806b07b9 0x23442e343e5839e))) (q (q (w 0x1b144fe88ef079a 0x1d7c3e184ff0286 0x73c20683e511d6 0xf964aa838d0bee) (w 0x1dcc3e788cf1055 0x25541f2840f908e 0xc0a1f2c38d039e 0x4ec17e87cf048a)) (q (w 0x23ac39287bf0da2 0x20c36788630ace 0x103409083e509da 0x48643a838d039e) (w 0x217c179886d0a99 0x1e2c32b82f7087a 0x21d4090878d1346 0xb7c10f83ad071a)))) (q (q (q (w 0x7bc10081f7039e 0x13fc21b8a888243 0x87e51d86330d86 0x209c04d800300e6) (w 0x16dc41287c30e62 0x1aa204dc5db0b6a 0x1dcc3e7882b01f2 0x10344aa84f70136)) (q (w 0x26e13e82db0bca 0x1dbc1d385151535 0x180425787650eda 0x226c36182b7042a) (w 0x18dc31c8633113a 0xe9a179c0f91476 0x1b0c34b80f381e6 0x1f2c25783038a02))) (q (q (w 0xbcc3af87bf0f92 0xbce13e85f7055e 0x1f2c03a824504c1 0x21a439287bf0f92) (w 0x1b0c431866f0d2e 0x10dc20e42618d9e 0xbcc00182610a06 0x17942f385db0b6a)) (q (w 0x3e4463426185b6 0x9843e7873b1022 0x9f404d846f09da 0x26e2f285e70bee) (w 0x209400182af043d 0xecc139421f904e 0x1f0c10f824504c3 0x73c2da85b7104a)))))) (q (q (q (q (q (w 0x212c2ed81ef0402 0x176c206895509ee 0x73c0fb81ef0242 0xbce2fb8614843f) (w 0x1efc3e483030f95 0x2992179c2af05e6 0xc0e51d86ab0c1e 0x1f24533824514c9)) (q (w 0x218c18187250f7e 0xbcc00185010d9e 0xbce2f385db0b6a 0x1f3c39d86691021) (w 0x2202179c5db05e6 0x18cc3618503086e 0x12bc3af876f0606 0x140a1d6c5db0b6a))) (q (q (w 0x28ec31986c30d12 0x1f3c39d881100ea 0x11bc27682f3075a 0x17dc0e7809b043e) (w 0x176c0f7820103ee 0x1e3204dc2db0242 0x7bc04d821f942a 0x2534549409b8242)) (q (w 0xa34122827104e6 0x199c41380031426 0x16d42db88250f86 0xbce2ed85f7039e) (w 0x1f0c181843d1395 0x16d42db82f31052 0x10344aa84f7081e 0xa179c5db039e)))) (q (q (q (w 0x1ac030860f04e6 0x3ca181c1cf1476 0x1efc3e487cb00ea 0x179c2da83030e4a) (w 0x1cec182881081e7 0x218c34b80f30f9e 0x13b404186cf0d86 0x176c0e782f308de)) (q (w 0x7dc090809b043e 0x7bc04581ef0402 0x26e2fb8a488117 0x17dc166828910a6) (w 0xaf40988a4881e7 0x22c07985f7059a 0x486316884481e7 0x87e0d980e31199))) (q (q (w 0xa179c43d1085 0x1ac0398303923e 0x218c39b821f060b 0xa241c680830d9e) (w 0x1dc43698828843f 0xc1439b43ad887a 0x1b3c43181b30932 0xaf407183ad09fe)) (q (w 0x87c1c689550bee 0x1ac0308302875b 0x20c36788630366 0xc0e2fb82bd01c6) (w 0xeb21d9c1431399 0xe3410f830309da 0x8040fb81cf01e6 0x3ce04582cd03de))))) (q (q (q (q (w 0xbe417b810912c9 0x268c3be82b9057a 0xb3407f81ef01e6 0x9c2045c08b0bee) (w 0x29c04540f39286 0x9244d0408b83de 0x87e1ae89531172 0xadc10a85af1061)) (q (w 0x264415cc637113a 0x161c53a876b1042 0x9f43c287c501f2 0xc487882e8607) (w 0xd7643386750a9e 0x202403a82b91475 0x29d4399830309da 0x1e143e280f90b0e))) (q (q (w 0x3cc10f42b984fa 0xdbc10a8831051a 0x249444e8483056e 0x26444e186350c6e) (w 0x13dc41089490b6e 0x20d42fb840d12aa 0x3e42c38a750ed6 0x3ce13e87850f8a)) (q (w 0x20ba10fc5f7166d 0xd7410f83038b6a 0x20c4404838d106a 0x18ec44e82b7042a) (w 0x202403a8a3b0c6e 0xae41c680f309da 0x3e42c38a750e66 0xb5c13e87850f8a)))) (q (q (q (w 0x16dc455859e81e7 0xbf210fc8351042 0xc41782451306 0x1fd443386750a9e) (w 0x220215cc4ed1012 0x1fd42fb851508a6 0xae42da882f1062 0x202403a8a3b0c76)) (q (w 0x20d4206821f09da 0xd763e280f90b0e 0x2774246857f05f1 0x20bc28a85690ac6) (w 0x28ec31d82b90b6a 0x87c276880900ea 0x161c39988350bee 0x1ccc1ae883101f2))) (q (q (w 0x17dc2cc421f8f8a 0x1fd410f89390573 0x3cc53a8785106a 0x7dc10081ef0116) (w 0x15c2079c2d7039e 0xbf4124890912a6 0x87417f85e1060a 0xaf408488b9120e)) (q (w 0x17dc16682bb01fe 0x4c404d838d014e 0x3cc1668ae9057a 0x7bc04587330f0a) (w 0x17dc0e781f70402 0x6540c882f88117 0x4262da87ce81e7 0x10345b780ed0e7d))))))) (q (q (q (q (q (q (w 0x6462a986ea8263 0x3a40cac0810365 0x217c2a9880c843f 0x272a15dc1210006) (w 0x120215ec991094a 0x20f2182c6bd0822 0x152c412435d8b76 0x152c41f43ad8aa2)) (q (w 0x103e14e80ba87cb 0x217c43383051385 0xc142f28622860b 0xece25283b2860b) (w 0x270c35984730841 0x20ba208c86710be 0x93c56f44178b76 0x152c5cc441b8016))) (q (q (w 0x201c2dd880a883b 0x1e2c18387708acf 0x15141c743078f9a 0x15c22cfc05b0aff) (w 0x218c57345718102 0xc122e3c70d0b5f 0x270a2f0c1550b7e 0xcba300c1550b7e)) (q (w 0x13b43c5878d087a 0x193c106432f89ea 0x18562dc882a8c1f 0x1dc230dc225085d) (w 0x1f0a311c75f0b0a 0x2462316c81301f2 0x149a31fc75f094a 0x11c2327c33f0672)))) (q (q (q (w 0x236c23d447188ee 0x11de36786c310c6 0x11c623b847109fd 0x185223bc35d104d) (w 0x128c2f0447b8b7e 0x20fa30ac829108e 0xb441e9466792e6 0x187e30f826c8cd3)) (q (w 0x19642fb823d009a 0x187c174404d8c82 0x17dc5af461f8bee 0x13b427a87828d13) (w 0x1dfc27788068d4b 0x114c4b146a98d4a 0x1b4e2fb852888a7 0x1b563bb84ef0f85))) (q (q (w 0x2102156c2ad1035 0xa9e153882b0b76 0x207a36cca41032d 0x8f4582470d91ce) (w 0x15840b385628e37 0x56430541678bee 0x114e2fb8452902f 0x2a6a0abc157102d)) (q (w 0x115c4b14817842a 0x1ab2229c4531097 0x12944f646ad847a 0x8f414a86e890a7) (w 0x17dc33442958aa2 0x21a60f783288cd3 0x20f2436cb810f0d 0x6c2439c7e10b7a))))) (q (q (q (q (w 0x29da440c1d50282 0xc3c5de48b98622 0x23365db881e918f 0xc41e81a90fc1) (w 0x233e4398a170dc2 0x1e2404082e304d9 0x1964467882709de 0x145c5cc85f70c82)) (q (w 0x1f8411e8873101a 0x210a171c003107a 0xb8c37885851096 0x2112171c7cb0a2e) (w 0x7bc45c8a7714e2 0x1c0c49288530f12 0xd742528619142e 0xd76463876f107a))) (q (q (w 0xd2c425caef04d9 0x226c1d283a70a6e 0x28ec33a86390caa 0x1e2407c808103aa) (w 0x209c27584ef1036 0x1f2c00185f706ba 0x145c463876f107a 0x14de2d786be86bb)) (q (w 0x16be040885303aa 0x13cc2758789104e 0x231c3b7835d0de2 0x1f2c406883d05c6) (w 0xb8e41880031732 0xd764208b1f107d 0x17f440184530719 0x114c58f884288a7)))) (q (q (q (w 0x20c417185170bfe 0x114e0308b4c85c7 0x1e1c3b680811101 0x2bb2440c7df1016) (w 0x1e0c3b4808103aa 0x2cfa45cc7d9100e 0x13ac00c8307087a 0x233e32088631172)) (q (w 0x16f43dc8a3b0ef1 0x16f440548d19102 0x7545f248e58faa 0x23ae16b871291cf) (w 0x114c3ea8aed0efd 0x218c44d846f1102 0x2e6432085f5119e 0x2af41e5445380c2))) (q (q (w 0x73c100845310ee 0x60c00188eb145e 0xf8c21848cf963e 0x174113867f0202) (w 0xd5c034838b0a5a 0x17dc1e5824d08aa 0x13ac51781f70402 0x13ac0bf8b1f10ee)) (q (w 0x804052845310ee 0x233c51781cf03ee 0x60c1718003163e 0x129444f8ae680bb) (w 0x20a42c287c280d3 0x20fa080c069014b 0x240a0bfc7e30b7a 0x10dc21e817f05b6)))))) (q (q (q (q (q (w 0x1e1c2de8778844f 0x7540ed871e8717 0x1844f788d088a7 0x89c51781cf0402) (w 0x23ac27584ef0032 0xb8c001805d10de 0xd2c32a884a80bb 0x5040d889370c72)) (q (w 0x1dc44b987391276 0x17fc2fb87e3101e 0x2e6458f800300c2 0x17042ff835d0006) (w 0x18d43708a6a844f 0x1dc449d81410362 0x2c7c00180610fc6 0x8040f782270a22))) (q (q (w 0xd7451781cf03ee 0x1762e0805d0bfe 0x89e41f85bb1051 0x174171c2d716e9) (w 0x1156100832a80bb 0x153233fc5b90fbd 0x2b9c45c405d80ba 0x16f42da87e49097)) (q (w 0x1ee42de87c8919f 0x1f94438878c91a3 0x1e1c2da878c91d7 0x26cc1be86089207) (w 0xc04140821700be 0xbbc134826d04aa 0x18e43398655160a 0x1840a081b10c6a)))) (q (q (q (w 0x7bc3b587330f0a 0x20b40e781f70402 0x16f440487f30f32 0x2e643ed8a2f047a) (w 0x1743e2882f0006 0x29a2180c2e305df 0x205427588210a6e 0x18418088350116)) (q (w 0x8040f7876b0f0a 0xbbc51781cf03ee 0xc02e8809105e 0xbbe166832c80bb) (w 0x894334812f0469 0x174097c2cd05de 0x8d6100832c80bb 0xbbe2298aeb0e41))) (q (q (w 0x18d4339823d0c3d 0x462180c6390caa 0x22ac1804119859a 0x2c3456743018b7a) (w 0x114e50f81ef13ce 0x6b229bc1ef014d 0x17422985370232 0x46623d88ac80bb)) (q (w 0xc5a0d6c1d513e5 0xcb42a5832703ee 0x212c3b0447b80ba 0x16fc3c1453795da) (w 0x16e442246098ef2 0xb5c23d461f8fc2 0x26c22b87ec88f7 0x171c2e644578572))))) (q (q (q (q (w 0x154c40887651546 0x40431145c78db6 0x18427b89550b8e 0x154c4664101871a) (w 0x4042758877100a 0x3640c64101871a 0x173c310856d0ade 0x1f0c398882901de)) (q (w 0x1da441588230f2e 0xccc23e8043003e 0x2dc2f383a5074e 0x20442db8aa2803f) (w 0x6c400f81b281b3 0x218c318869711de 0x140436786c30d8a 0x3be2db8730803f))) (q (q (w 0x13dc4aa801f01b1 0xbfc0e788c50252 0xc9c22b838d1346 0xcb40458183118e) (w 0x3d4307401f85c6 0xe941298045016e 0x9ac13681b10366 0x1b0c32c88630d2e)) (q (w 0x206c2808baf0d9e 0x20143ca87eb095e 0x13ac3b3881f0f82 0x17dc08085e7003e) (w 0x231403082df0a66 0xe344d182ff039e 0x60c463832708ae 0x7e171832d0116)))) (q (q (q (w 0x13ac41085b71091 0x20d440a85530b0a 0x20243e288330ed6 0x268c22b838d003e) (w 0xcb419381cf0116 0x231c462818300c2 0xc02e82d705c6 0x1cea00fc47b08a6)) (q (w 0x74c3b5404581de 0x2de5da87d680bb 0x2f4200fc12f003d 0x8f407c814100e6) (w 0x4060ea82bc81df 0x1f643b4862d0359 0x6b621e8100831b 0x13d435284a50eb5))) (q (q (w 0x63447a863e857b 0xc1c21e885f057a 0xc27688670c76 0x21dc00c84f505de) (w 0x3bc39c418d89e2 0x24fc3f18771107e 0x21bc0c685ff1276 0x13b419382ff0a96)) (q (w 0x2314229800309ea 0x13c400c82d70e26 0xb5c5ba8b1f003e 0x20940d687c88033) (w 0x152c1ae87870eda 0xb5c38985c109da 0xc2a885df09ea 0x6600f801908a6))))))))) (q (q (q (q (q (q (q (q (w 0x13c400c8b750025 0x1c6a00cc2d7003e 0xc9c41787db05fe 0x18d4339854b16ea) (w 0x1f1427689490d56 0x1dac462873303a6 0x13d43c282d70e26 0x7c00c84f1102a)) (q (w 0x239a00cc4530006 0x115c2fe85b710ee 0x268c3b3881f1026 0xc9c0fb83170116) (w 0x13b427882d7065a 0x64229801f09ea 0x1cbc039806881df 0x22c4d187671026))) (q (q (w 0xc9c0e781f7062e 0x177c46282d7065a 0x13d427684f101de 0x642298003003e) (w 0x7dc045831681df 0x3bc40a832d064e 0x7c27882d70032 0x17845a383048033)) (q (w 0x660978018803f 0x1e0405388f9065d 0x842045c4f109ea 0x16fc3f040ef83b6) (w 0x1d3c3008744825f 0x4be0978826831b 0x6b63a785bf0e89 0x1ee2108c5f70ae5)))) (q (q (q (w 0x11c2182c7c30b7e 0x10fc0748411087e 0xcbe1678af6860f 0x1e22208c3151329) (w 0x84647c82cf0422 0x115e41483b30ee1 0x160c3b383b31025 0x17dc1e9445788ae)) (q (w 0x115c07182cb08e3 0x95c00c832f1722 0x27ea22bc4f9014e 0xc1c3b487d90282) (w 0x129400f418d831a 0x3a439e874f035a 0x283c3eb401f831a 0x2e4400f87671026))) (q (q (w 0xc444ca401f89f2 0x115c197801f031b 0x29c27684f10822 0x7e27c82570032) (w 0x217c30489a31329 0x1cfc15e843f0422 0x95c00c801f0f02 0x13b420884f1014e)) (q (w 0x75439e401f89f2 0x77c3ad41ad83b2 0x7c0d6c1ad0e7e 0x13e412b80190822) (w 0xaf62a5876c803f 0x115e1d980e308e1 0xb2c2a882bd075a 0x13b427880a71722))))) (q (q (q (q (w 0x95c00c801f061a 0x640d6832f09f2 0x7e20884f904ae 0x160c47b89730d99) (w 0x16f44e142bd8bca 0x1d9415e87d5161e 0x2042de804c857b 0x1d5c3a587450b06)) (q (w 0xaf607482bc809b 0x13415e89ef043d 0x95c00c8b91014e 0x2dc5d6404d89f2) (w 0x152c440804d100a 0x29c28186cf10c6 0x13e412b80191722 0x2bdc193831105fe))) (q (q (w 0x1124407404d8596 0x29c29b40b78e96 0x1d9422b8aa2857b 0x2044f782bc861b) (w 0x265418880a7061a 0xaf602684eb0596 0x2dc5a1808100d1 0x95c00c82bd1682)) (q (w 0x13e402684eb014e 0x16ec5c0404d865e 0x2cfc2a5838a80d3 0xb2c19389a30422) (w 0x1cfc3c58449014e 0x95c00c841d009a 0x22a4436421189f2 0x52c27f86c306d6)))) (q (q (q (w 0x13ac3c18609094a 0x1cfc3c584490422 0xb2c19389a30ef2 0x1074026877f0eb6) (w 0x2bdc27c82570032 0x95c00c81ad0596 0x5543f1404d89f2 0x11243f142119052)) (q (w 0x7c208804c857b 0x1360df8470803f 0x10ba0dfc2cb065a 0x896112852f0a2a) (w 0x2cec39e81e30e3d 0x7e0df801e861b 0x1f52197cba30e5d 0x23da1d6c7d709e2))) (q (q (w 0x10342f685830c2a 0x6cc03987268823 0x1d642248846883b 0xaf615e8744885f) (w 0x1e3222bcaa31009 0x2d0a238c759043e 0x11ee27c8b9109d6 0x2554275894b103d)) (q (w 0x87c39e447d89f2 0x6423884af0cae 0x1dc229bc4f904ae 0x12bc4084573895e) (w 0x273c38e45c78eca 0x10722e7c1551746 0x107620685cf16ae 0xcbe1d6832f0f01)))))) (q (q (q (q (q (w 0xeb628084a3085d 0x10be3ac843f103d 0x140a2b9c573108d 0x3a422b43ad875a) (w 0x6c40d780810e96 0x173e0fd8acc88af 0x178627c84eb1569 0x178427b87f10899)) (q (w 0x17dc54185ad0806 0xb2c27c82570032 0x17b63be82b88bc3 0x183e16585f70b59) (w 0x218c477819d11d5 0x11bc08c86cf0d8a 0x6742e58502833b 0x1842f0860f0ad6))) (q (q (w 0xc3c17f85f70b9e 0x11ec281419d932a 0x95c00c819d0b97 0x7ec19645e189f2) (w 0x6cc07183d28c1f 0x178430ac6cf10c6 0xb2c30780610bee 0x16e42a98b3e8bc3)) (q (w 0x1de43bf878b11f2 0xc3c27585e10f1a 0x640ce847b132a 0x140a2f0c4f904ae) (w 0x11ec2f087830c2a 0x13e412b80190bee 0xb2c3078061033a 0x23bc12f88ea8bc3)))) (q (q (q (w 0x46436786c510c6 0x1842f0846f075a 0x13e412b8019033a 0x183c4ca830f05fe) (w 0x1fc415c419d8596 0x1074197425f89da 0x10bc251815a865f 0x56e31986c30a06)) (q (w 0x97c0ad832f0bd9 0xe5c27c82570032 0x56e276811909e2 0xd2c2a882251049) (w 0x3a42088941129e 0x17dc157874f1026 0x95c00c8b910232 0x27bc197422589f2))) (q (q (w 0x56c0458b91044a 0x6741cb84ed09e2 0x95c00c830f0c1e 0xb2c4ca82ff09f2) (w 0x11f429b85c68117 0x207c238881082b7 0xcf44e88976833b 0xb2c2fb82b9067e)) (q (w 0x97e0408ae6844b 0xc5a157c7731022 0xcbe4ca808b044a 0x64197846f0b95) (w 0x2caa1d6c4f904ae 0x202c14482fd0a86 0x87c3aa4411901a 0x10442b882891036))))) (q (q (q (q (w 0x17dc2e685e70b6a 0x23bc19782cb05fe 0x13ac0ce815b0d8a 0x1b3c43184570276) (w 0x22c18b89a3075a 0x95c00c846f132a 0xa242b8415b89f2 0x115c2a9813b104e)) (q (w 0x25541dc419d900e 0x67415785b709f2 0x227c18b89a30596 0xbfc045815b12aa) (w 0x13e412b8019132a 0x2dc12f8b40833b 0x6444f819d08f6 0x265418b89a304ae))) (q (q (w 0x13e40ad8955065e 0xf04104415b8116 0x22c0ad82cb065a 0x22e27c82570032) (w 0x56e0ed81e30e7d 0x56c39081d90e39 0x22c0d6860f02b7 0x13e412b80190596)) (q (w 0xaea0cec2230117 0x2e4424c8257055a 0xb2c4ca8317044a 0x95c00c819d12aa) (w 0x13d427984ef09f2 0x77c3b2408b8116 0x73c5c5419d8e96 0x132045c08b0447)))) (q (q (q (w 0xcb404580a70596 0x19fa00fc01f0596 0x7c54a404d919e 0x89631788448117) (w 0x136467804d1081 0x97e16585970c35 0x124a12dc1fb04b5 0x8f4420416b82d6)) (q (w 0x18644ad42af8fca 0x1f542df88068577 0x1d840a187d8865f 0x92e1c1824a875b) (w 0x8940858b030e0d 0x2214134410b8242 0x125c4b7869a8773 0x2c43f044118706))) (q (q (w 0x2140ba81c8883b 0x10be591873682eb 0x4c200cc4cf0031 0x13c406c41318542) (w 0xbb605882ec81b3 0xd6a174c0b105d1 0x2c443c435b8b2a 0x11c6276897a88af)) (q (w 0x2eca23dc0b11609 0x79c4dc447d8b16 0x5d627781748927 0x2e4a222c3210889) (w 0x160c4d744cf8b0e 0x15c62ca885a8a6f 0x29522e5c3211729 0x2c08545e18b0e))))))) (q (q (q (q (q (q (w 0x17b60588aec8217 0x2c522d2c0b10b49 0xc8c5d1461589be 0x3be26880ee8c37) (w 0x87a093c20f024d 0x137c46c421f89ba 0x406268810089bf 0xa52316c5bb0d59)) (q (w 0x266454842958b7e 0x18c62ff88568c5f 0x121a019c033143d 0x83c4d9448789aa) (w 0xece26883b289ab 0x1b7a270c4e10ce9 0xb3c4bb463f8162 0x20e26980828caf))) (q (q (w 0x92180c5510601 0x163c2b0402589a2 0x17cc22944d18a2a 0x133e19084ce88a7) (w 0x178203ec59700f9 0x136403444d38642 0x42e085861e80d3 0x186a26cc5870c29)) (q (w 0xc8c10f44db89b6 0x137e2c384de843f 0x279a2f0c0b10c59 0x7541d940338066) (w 0x138619184e08767 0x92180c0b10601 0xd1c1e540258bfa 0x2a9c01583ea8be7)))) (q (q (q (w 0x1d4c2de874487d7 0x186e19e85608c2b 0x28a200c4010fad 0x75c38f462d80a2) (w 0x1cc0e98ae68ceb 0x1e2439b88270ede 0x27dc39f467f814e 0x1e340e887728d4b)) (q (w 0x1b7e0e889f28d5b 0x19d635281d10ce9 0x45a383c4610a1d 0x1d4a316c8890c5a) (w 0x243a38dc8190882 0x10f43ed471d843a 0x1743c247318fae 0x207a02ec2ef0e66))) (q (q (w 0x1daa177c835087a 0xf7c248479583a2 0x1d540e8876e87bf 0x1f6165807c8f2f) (w 0x21f432480010435 0x29aa000c20f0c3a 0x95414c80010a32 0x115c2f0847b04da)) (q (w 0x1b8432a8001847a 0x154431a86390ce6 0xb2c45e420f82aa 0x95613e85e08437) (w 0x1a943ad81dd0e41 0x10f440d42998cea 0x1c6a22bc8311086 0x1006200817f0b7a))))) (q (q (q (q (w 0x11ee3ed85bd105d 0x223a28cc4b30921 0x5841bb461d850e 0xf3424e84888c93) (w 0x12aa244c49b092e 0xf642b244ab848e 0x1a9625d84948ceb 0x1c6e34a85bd1175)) (q (w 0x1e6606680cf0ad1 0x2ada3ebc9c50989 0x7fc55c47f18706 0xfae00383ea900b) (w 0x15a233ac5770ce9 0xa2e2c9828b07c6 0x164e005817b13f1 0x208e19e83390859))) (q (q (w 0x261a07bc17101ed 0x7cc287482d87c2 0x10609880409093 0xbf2228c4511045) (w 0x28640e64435886a 0x206c26e880c9047 0x4b406a835489bb 0x9f42a040d58256)) (q (w 0x2f242ca84dc86ab 0x13764ab83bd15e6 0x2c822a0c5850f91 0x1202425c0570016) (w 0x1e12240c4dd02aa 0x20bc3a88afd005e 0x2e343c2402f8f8a 0x169242bc15b0ea2)))) (q (q (q (w 0x169626e8379168a 0xd422a0c541107d 0xf0c523485b80ea 0x21e62728a6290db) (w 0x29322d2c23d0b49 0x201a43ec4dd00ee 0x2440c8250a9e 0x14543eb40018556)) (q (w 0x137444f8a668557 0x1644155854c8faf 0x19cc01242ab90f2 0x185c12a8562804b) (w 0x1a414a86bf0a22 0x1e1a034c15506f2 0x1ba43c242559562 0x95214ac82f15fa))) (q (q (w 0xa5212ac4dd0902 0x219c49288990a02 0xb7c43780b1142e 0x153c41746e989ba) (w 0x234c0d748859012 0x221451f488f89ba 0xb7c43780b1052a 0x2c4598429589ba)) (q (w 0x208441482df10de 0x1374412854f09ca 0x145422384c6913f 0x12062df84809157) (w 0x208440480690f09 0x17fc31e48ad905e 0x2c441480a51172 0xd7231ec4dd05be)))))) (q (q (q (q (q (w 0x17fc49d880f00d2 0x1a645685ff1052 0x22e640485ff101d 0x8f433385ff105d) (w 0x22ee26e82df159e 0x233641485ff1041 0x1dfc4708a3f0901 0x120626e80b1100e)) (q (w 0x2c412a815513fd 0x148c4b348cf89ba 0x19d414780c90862 0x13942c884c7138a) (w 0xa540d686e891b3 0x23842d788fa852b 0xa5448b85410c46 0x174445680690c7a))) (q (q (w 0x236456780191732 0x17040588591093a 0xb7c43784f309ca 0xfec263429589ba) (w 0x298c27282ab052a 0x298c27282ab1156 0x16be5ef8326852b 0xb7c1558295062a)) (q (w 0x3242e885648c47 0x10c4296802d023a 0x64279859106ae 0x18f655d811d89ca) (w 0x5540408001119d 0x285c2a088fb0bc2 0x249432c86171316 0x120412a86bf0d76)))) (q (q (q (w 0x2b3c5cc863d079a 0xaac058849d0c46 0x21bc14a8a6309e6 0x223a000c4dd05be) (w 0x17fc10a875701ce 0x73c0fb802f12ce 0x1274193832b0586 0x177418a82df0162)) (q (w 0xbe49d8155127e 0x1a42ac8abd1575 0x40178acf0c7a 0xaac2e08591093a) (w 0xa5453184f309ca 0x227a000c4dd05be 0x440380a51486 0xa5418a8a63093a))) (q (q (w 0x6155854b0556 0x174445680690115 0x164424e807d159e 0xaac27985c105be) (w 0xaac45584dd09ca 0x434543402f89ca 0x40178a6280d3 0xc544ca8000805f)) (q (w 0x164449882ab005e 0x113c46040018556 0x65208000805f 0x284c26284e508a1) (w 0x15842e883450b22 0x4086c33f067a 0x8a42bc40018b22 0xa5626e8a5084ab))))) (q (q (q (q (w 0xcf618781e90c91 0x113e40485fd1021 0x42228c93506a1 0x596114825502ca) (w 0xa52114c2310a59 0xd443a2425583b6 0xfec20386e2852b 0x219c35e8852880f)) (q (w 0x2d3c2798b090ef2 0x153c43787d90ec2 0x1ee42c287d50fbe 0x21e43ed87e30bfe) (w 0x1c9a240c4dd0002 0x13cc3bc82550e16 0x17fc2408315169e 0x21e43ed849d0fc6))) (q (q (w 0x1f643ef83790a9e 0x2c7c15580010faa 0x152c15544818556 0x234c0ca44818902) (w 0x137459844c589ba 0x20242b3880f11c2 0x27b42dd8a3e8af3 0x13743b5882f0f0a)) (q (w 0x8b611685708bc3 0x1d3a0b2c31302ca 0x1f0a2b8c7530b76 0x245c2f04623915e) (w 0x2c622f0c8211012 0x21720bec31102fa 0x15740be463d89ba 0x17fc3ab455d87c6)))) (q (q (q (w 0x2045bf87868c93 0x1aee26e83a70742 0x178626e85010bc1 0x6c434686491291) (w 0x177449d893f0102 0x1a5c43186c30bc2 0x2e642bc86bb0d42 0x2b41a582750006)) (q (w 0x19d413e82310a5a 0x12740e78209098e 0xc4419382c30b22 0x1394188832b09ba) (w 0x2d3c155848109e6 0x2b6155848105c6 0x596155848102ca 0x3cc2af836d0239))) (q (q (w 0x2d3c0b2832b157a 0x120418880ad1576 0x2b6155854b0556 0x2b45a784f3014d) (w 0x1c2a056c2ab163e 0x22a44298761062a 0xaf40ec84ff0d86 0x2b3c39380690e8a)) (q (w 0x1de42ff801f04aa 0x17e427284f30fb6 0x164424e854f06f2 0x7e26e87e30faa) (w 0x1f6400f854b0fbd 0x605682ab0002 0xb34291846d0861 0x1874089828b0582)))))))) (q (q (q (q (q (q (w 0x2c04557817d0aba 0xc4420382890b22 0x7c0798b8a803f 0xaac5a784e509e6) (w 0x2c7c05680010512 0x62c8810d0556 0x20fa00fc5851085 0x2102034c80f0a9e)) (q (w 0x28e2056c8110a9e 0x137451e84dd073a 0x43626e885481e7 0x6ca089c4dd035d) (w 0x1374281411d89ba 0x6be26e84fe82cb 0x6d20d8c4dd0361 0x137424141b389ba))) (q (q (w 0x95626e8500836b 0x108a145c4dd09f9 0x137421242ab89ba 0xb0626e8420857b) (w 0xe921cec4dd0909 0x13741d343a589ba 0xe8e26e83a2874f 0xea21d0c4dd0741)) (q (w 0x13744a743a989ba 0x108626e89e0880f 0x27ca211c4dd10bd 0x1374519442589ba) (w 0x11b626e8a0c8863 0x1c3a240c4dd0c31 0x1374320448389ba 0x131e26e8714890b)))) (q (q (q (w 0x219a27ec4dd142d 0x13742fa44ff89ba 0x140e26e89c28a03 0xa2aec4dd1375) (w 0x1374430400389ba 0x15e626e86308abf 0x11122f0c4dd0db5 0x13745c3444589ba)) (q (w 0x186626e87048beb 0x2b3a2f6c4dd0bd9 0x1374515461d89ba 0x172e26e85ca8c63) (w 0x2f42320c4dd167d 0x13745f3464989ba 0x1af626e8bd88d77 0x181a31fc4dd0c7d))) (q (q (w 0x1374183460789ba 0x1a3626e868c860f 0x22a1dcc4dd0771 0x13742a3408b89ba) (w 0x1afe26e86de8a8f 0xaea36dc4dd1621 0x137430042bb89ba 0x65626e81948c03)) (q (w 0xafa244c4dd0911 0x211226ec21d1672 0x7cc3c446df963e 0x1ba613980028dc7) (w 0x1ff44db845910a1 0xb642be44598b16 0xcfc30d457d963e 0x1c1635982aa8c37))))) (q (q (q (q (w 0x1065b780410eed 0x29fc2c485070bf1 0x235c15e445988b2 0x1c3e5d3872e8a0f) (w 0xfaa38ac0750239 0x216412a43eb804e 0x7c2c0857c90a7 0x7c54187ca803f)) (q (w 0x2a522bec7fd08be 0x1f2c2be82ad09ca 0x2041d342ad803e 0xc3fe807c8afb) (w 0x7c3e585dd0116 0x7e2f782ad1062 0x59203ec1410361 0x79c0e342ad9132))) (q (q (w 0x2cc089458182c2 0x1a3a059c0e50256 0x1a3a072c1c702ba 0x1202044c089010a) (w 0xa2c40686c30aa6 0x229242ac01f0782 0x4bc30f88730712 0x13fc44c828a8713)) (q (w 0x217e2ff843d10bb 0x210c16d831b14a5 0xe22430c01f10be 0x5ac4134389867a) (w 0x37c42283e90946 0x12740cd8a35062a 0x114c40d838910c2 0x1d542a98105020e)))) (q (q (q (w 0x1540f187b3101a 0x1cdc04880930092 0x2c249814f02be 0x1a3a024c1cf0ffa) (w 0x2ba02ac10301fa 0x724011832b0326 0x1cdc0e780890d1e 0x12402a875503c6)) (q (w 0x187c2fe88548047 0xcac1878315108a 0x24e04687b3063e 0x21142518495104d) (w 0x24c24e8199062a 0x206c3e581c90e92 0x32c060810f018e 0x78c39b80230222))) (q (q (w 0x73c02480550eaa 0x4cc11a402389f2 0x15404281c90096 0x77c0f087550e6e) (w 0x8e0e780230ede 0x1d52024c0df1705 0x2160ec804b945e 0x8e0e780230f12)) (q (w 0x4d2024c7fd0091 0xb5c0248037806e 0x76c0ea87370ede 0x8c0e781c70f12) (w 0x1dbc16b860e8093 0x24e0ed81d50e6e 0x10dc2fe84a310b9 0x7c18d8139108a)))))) (q (q (q (q (q (w 0x1ecc406855305ae 0x25c04c80210162 0x1a3c3f08827025e 0x1440ae816102c6) (w 0x231439b40af8396 0x2bc3b781e101bf 0x73c02480930f12 0x2240e540498046)) (q (w 0x1cdc3b781c702ba 0x7640f181df0f12 0x73c01180490eaa 0x1260ae80888047) (w 0x6cc049c8630909 0x187c5c28120815f 0x8c1e48830820b 0x19bc09382b48267))) (q (q (w 0x154c23684850c7e 0x9d209ac0ed0162 0x8c409a8003012e 0x17ec19687cb0586) (w 0x2114090868f1716 0x4ec0ae81630162 0x2b943f082ff062a 0x28d4395819f101a)) (q (w 0x26dc40d8405077a 0x1fec41c87fd0896 0x20c45668843003e 0x1cdc0eb87890046) (w 0x142c0e787550266 0x143a099c0231062 0x73c3fe813310da 0x1f82099c0231062)))) (q (q (q (w 0x1cda09ac0b113ce 0x4cc3b781dd0792 0x4ce01188310eaa 0x20c209cc12704d5) (w 0x8e09980230b56 0x21ca099c0cb0111 0x4145c2814f8a96 0x2a3c097416b87f2)) (q (w 0x414201816b0327 0x4cc0e4410587f2 0x4ce0b081e70b02 0x29b20a7c14f0c3d) (w 0xb242bc4105820a 0x1a8c090416b8ad6 0x152c23b419b8c3e 0x4140cd86a30713))) (q (q (w 0x21cc2a5819a8927 0xbea082c1050926 0x5a409083130492 0x13520cdcb69025e) (w 0x643aa4249842e 0x147433182408927 0x14760f781c68a17 0x8a2c0c1e70edd)) (q (w 0x7643c444938926 0x1a8e36f88428cc7 0x27ec36fc5ff0bfa 0x145c10e86d28e57) (w 0x2ae43b746d38e3a 0x86a38ec1cf03aa 0xeda10dc6d30bee 0x32c5a943918722))))) (q (q (q (q (w 0x163c29743b782f2 0x1b6c47682aa8a5f 0x1b4e2f785e3087e 0x215612a89210749) (w 0x21760b7817909ed 0xfa21cec6b90739 0x218c0d846b99226 0x263400148618d42)) (q (w 0x93c02d859290cf 0x21e62c5864e8b27 0x227e26081fd0a1d 0x22ae26081eb0a1d) (w 0x299a01cc3c30071 0xe92456c3a5126a 0x164c126486190c2 0x18e444d83a48b27))) (q (q (w 0x233e1bc8860915f 0xbb2469c0730361 0x260407b48b19162 0xda429340f78692) (w 0x81c19648d7949e 0x110407482c091b3 0x87408d80a091cf 0x3a438a48eb923e)) (q (w 0x81c102871f0e7a 0x50c22248f5839e 0x23e612289b491ef 0x1e0234dc3830d35) (w 0x77c0e8881510fe 0x1d9c19682cd0e9a 0x96e0e7801304b6 0x1d340ef83c91029)))) (q (q (q (w 0xcb4187876705ae 0x96e12d81cf0656 0x2052166c9b10a01 0x1d3243fc25b178e) (w 0xc3c3b381dd0b56 0x1cbc11180131486 0x1c1a12dc87f04b6 0x6ba397c3c3148e)) (q (w 0x2ac36c487f8946 0x20642c387c88157 0x93c53988228db3 0xd8601583609047) (w 0xae2483ca2510fd 0x298c43b82d90fda 0x1402378c7c10de2 0x280c22249099316))) (q (w 0x1bc43e087810082 0x81400c490f8e9a 0x9f40698b189227 0x96c3a682c90d1a) (w 0xc4440e86f10f82 0x62069c7810026 0x91989d2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094496220117393614),(1,11677450286),(4,1004403884255731847),(9,117660227911766),(12,123160269013145),(15,1982583),(17,16242163745),(18,8458373944668930638387599567708191),(23,9335065932723790733506),(25,549702203856146279192094523455),(27,6789122479188201341073),(28,9335065933273479266464),(29,71032730817082912136511627),(32,963870386419859479),(34,1135026962529476624),(35,126033247002113479417102347),(36,8928940290338240733327),(37,16241655832),(38,138554170097787),(39,133606434652190),(42,1089958531266961546),(46,1008893188419747873),(47,2028404384167642876792489273040902),(48,927828394320977935),(51,5903660744853049917576),(52,1117021364273741935),(54,12617769117),(56,12322816897840499007495),(60,1139544311153205436),(62,86440483764441098257408014),(65,871585959133831127644051791904),(66,1089959077263712287),(67,102816082436235),(68,1089958530797150351),(69,100613904670767),(73,10589007626139715092542),(74,113811198918795),(77,136904164704409),(82,1117012566570098778),(83,1294399),(85,537324615855771602222075486351),(86,1135035762783256687),(87,2596450522304369688620321378320398),(88,516155),(89,5801462419665033234209012604674067),(91,9150512885652569923662),(92,999912930018443339),(93,19949416080169151672434694),(94,27203930368164196423786506),(105,42041865983700292727153944550380847118),(106,209530010094338696736556621852831749666599765115322385),(108,1135029716073275470),(111,16241598480),(112,55616491363022193669849224),(114,599230080300786927219910983814),(119,309514329630174494103362068497),(120,1094503916430278856),(121,174244844842043867441917877270553649471514),(123,76472749431392304918421651),(125,8228121656369522008230),(127,9076640358562769608851),(128,316941969865886791146456473629),(130,8929224051753542197371),(132,1135007169910759478),(133,9298249006319590793339),(134,2596448046424512636448182318333984),(137,10551816850933027127318),(139,123705729695894),(140,138553096355963),(141,11745411211),(142,10551816850933027094542),(144,138554707230843),(146,12618009843415447429145),(147,247607957310063223079140941863),(151,133055538217083),(152,711652309847171095),(153,73148203391416128494608529),(154,133053122084927),(155,37782510941167465194053654),(156,3367562265836258047163505322140769285803696142),(162,1851575),(167,16241868923),(171,122407096840672632358789126),(173,711652313672720417),(178,1585337444088872992),(179,9003105606939492958390),(181,606627193609748176174617722905),(186,986376289995858059),(190,76472601713312430122303634),(191,1117021362931589240),(192,86441553765684210439553055),(193,1302681),(194,123705661710351),(196,10589007627789250822204),(198,16980074679),(200,2535593383625538982174657308123168),(201,76473561191725336295088251),(202,86441110967258649668608022),(205,73148683056319782651519099),(206,7600761203479598972961),(207,8117414157133615890576),(209,222104436137990),(211,15168364751),(212,13355924644558925160495),(213,8302034753245873905809),(214,711654513232846881),(215,12987084341976316444704),(216,10551816850933027127310),(217,10551816850382935736334),(218,12765696388745191309338),(221,100617059385486),(223,14966775967),(246,999886538719502471),(261,161631296610310),(262,10994736881380184383498),(263,5821316502921786541291711223816206),(264,9150566947541339070491),(265,1819509228529090594),(268,1468216364308684806),(269,133055873736879),(271,86441406191725022686732313),(273,1499169),(274,138554707361915),(275,1117021365079072888),(276,16510402745),(278,14429839495),(279,118209178230830),(282,12349284497),(287,896305464738879200474060775435),(288,1378133375302656018),(292,2028404386284037923464322662850570),(293,71032730817082911062605962),(298,1585337444088905760),(301,14362001441),(302,1310781),(303,16241868983),(304,122609439465642),(306,117657475661902),(307,133056612122735),(321,623996742129862807912986591380),(322,1522266157712302098),(325,1585337444088905816),(330,708157923130096676960009969678),(332,711654513233231905),(335,1253409),(338,1818710),(339,138554170359931),(340,93697654509696192677724182),(341,12618104419557713690646),(342,1932114615396401184),(343,9298212957725321977899),(345,13892968583),(348,136904164524216),(349,2596450523211359417449391061450808),(350,12618104419007622332438),(352,12618104419557713788950),(358,316949526648482652747307925546),(368,9298276025712023183453),(369,16980074649),(372,11585104750433446281258),(373,16309379238),(374,11585104750433446215706),(375,9298167937122211668057),(377,1117025755005132887),(384,710644986953477830053342863374),(385,1053965466496622688),(386,981886985562972214),(387,21270041529268013315179522645159043097),(389,16309248159),(390,702645114417979425),(396,824254399991365678),(397,139100570247325),(398,240187873930720264126225162266),(402,932333644156207256),(407,981897980947685454),(414,999905782454804637),(416,16510476447),(417,981886983818403975),(424,10551974489564368805902),(425,1468220762355195910),(426,767576928252007049775317983254),(428,1135009371282956318),(429,118211392749710),(430,128651182932074),(432,963883583378350223),(435,240188176162233725026115518486),(437,15771877406),(443,67102541172092063523791002),(448,12175328519691929477130),(450,990912328639307915),(451,16510574807),(452,139104463044731),(453,1053944577990287390),(454,138555109933185),(455,128656686538890),(456,70730351783723065270190218),(458,1914080424335327244),(460,74357941011906633402073300),(461,8929066404872709161106),(462,10588980587497104424986),(464,1504262753983479878),(465,1504245711217672206),(466,1504262753983479822),(467,1504262753983447054),(468,12322920480632667160590),(470,8043618171433854951451),(473,316941969865886777400950497302),(475,579423041849148329194480099466),(476,2231218575475399152275542543384590),(488,819750799357239312),(489,135252279746710),(490,13872496542762679066649),(494,1433742),(495,8966117539901095993546),(498,139104864895082),(499,981902380739747986),(500,1089988771796639890),(501,74357867130350348140667015),(505,16309379270),(507,126034796753829742013726740),(512,74962034856206089942163545),(515,2596450522304369688620871469678606),(516,15101001881),(519,35363515455182450766987270),(520,623992812456875282562744025242),(523,1053965466362183771),(524,986391685037899935),(525,1053945679448490131),(526,16241868863),(527,2474746153001084556514479980462106),(528,292170776262191395368325005326),(529,2596450522304369846279847602012192),(530,10551803340134145040406),(533,74659250003492617552347278),(535,1089984369185382415),(536,2596450522304369688634067220054038),(538,66196621566123641020866714),(541,316948316947796188837672386582),(545,1825580289944514897476308764278790),(546,10551785325185745502233),(547,1139544311555875029),(549,1013430876867412128),(550,136903762043074),(551,1135030265225158734),(552,12359755408787904864270),(553,100067236323391),(554,12617719953),(555,1117025763528982617),(556,2040033),(558,10588976097642378879001),(559,136904298930370),(560,123709622337689),(561,136903761871001),(563,1117015867454570648),(564,9150688561780017922200),(565,1099011912359174291),(566,2596450523211064165938328320229401),(568,1058466322848465038),(571,133056612221051),(572,16711876761),(573,1053965470590263392),(574,136905507037359),(575,2474746153303426691882579531448342),(576,15237587132714522099774),(577,2596450523211359444474287360557112),(578,15938563407515485061182),(579,316941969902663155465383526422),(580,302207133539606031787214812046776286314518),(583,16980074656),(585,1089994266803183640),(588,133603213639863),(591,16309248215),(595,1089990967061094493),(596,123315045737123898500644930),(597,1058470171944280203),(604,995415927595483293),(606,2028466291749516073564784185065478),(607,68010268680575800996765841),(610,19607715401707689469509943051329724438),(611,15495841549746455822398),(613,11745353863),(614,1053958323832209555),(615,11437373169657520111647),(616,134156727967954),(617,11437373169657520209951),(618,247607957310063223078939344902),(619,8080606260471344087182),(620,26296202859679909463449614),(621,86441553675605619815735313),(622,1107986125392527510),(623,26599578080272879938953242),(624,316949526648343008170691780630),(638,15348267597156779409470),(639,15790989454925808648254),(640,15643415502336132235326),(641,2596450522304369688620871469711382),(643,10588962570899571654678),(645,37481017324501010477375506),(649,10551947470165694996502),(651,16242262243),(652,9335065933273680724170),(653,24160051272),(654,999886538786676886),(663,133605831000230),(664,16510574799),(666,16309248207),(667,113643749955257344492765209),(672,1117021362663121002),(675,2231218575172983211916749644677134),(682,138551015891115),(683,136356019740883),(686,563003283694944285),(687,316949526648482647250689310752),(691,1053962173397557326),(696,1053962169773678616),(697,9298275991627162722397),(700,36574359997414816984006688),(702,12322920480632398536735),(703,113263322161290),(704,1089959631181193244),(713,73148646162831089302093995),(716,136905708028088),(718,6937411064062484277705970576605191),(719,13826089131),(722,3205006987011381251101328037863471),(725,1843353),(727,139100838903983),(729,16980582616),(739,9298086840441269624910),(740,9150404799260976144438),(741,10551803352778528759833),(743,16711393425),(746,12416573582),(752,316949526648482647250957746208),(756,304559849242337851056201089046),(758,86446239585456102966550542),(761,123159598186640),(762,827014676003959753419098865678),(768,2596440616365502790089456438468630),(769,74659249998991766704029835),(770,16980582643),(771,1540295949585768470),(772,981886983952359454),(773,14942159955973048975366),(774,123615100178952994481725446),(775,12349317265),(776,101167352111254),(777,291315936910127690783318195367273813950478),(778,1053944577587634200),(779,3547451),(780,316950433490457350056102821950),(781,135256306770115),(782,12483674158),(783,138554706968699),(785,1053962171786944566),(787,3449113),(788,3514649),(789,3547417),(790,68009678195595015816872070),(791,8191340768109532520602),(792,316949526648482626907777941530),(793,3383583),(797,3514655),(798,2596450522304369823761299306692634),(799,316949526648482626907777875994),(800,302093943945603180294606143520),(801,3186787),(802,3187015),(803,896305464738879200475201789994),(804,302075505649831975439258796046),(806,3186987),(807,2015427),(808,1094487969752801310),(809,1004388484850630684),(810,3481903),(811,1135044011805786295),(812,3547439),(814,3186995),(816,14905523218638552064018),(817,1089957977752084505),(818,2892087),(819,9150639005139001606187),(820,122607828672662),(823,3547447),(824,3383611),(825,3416379),(826,9335160520410459185330),(829,930969599633477189229053665305),(830,1008919573678522415),(831,86447125308449252069998639),(832,3285319),(833,2028466291749516060052333485178886),(834,3318099),(835,12550668445),(836,15168430265),(837,2039996),(838,292170776262191395368325029902),(839,133050705985670),(841,12212194982943049449538),(842,1053922586415644778),(843,3383631),(844,8191340768108727459987),(845,1058466323049865370),(846,102816082550923),(847,3514703),(849,16241361016),(850,9335052420824926757018),(851,788217355763310608),(852,122601586933790),(853,10551929453568162258970),(854,9297870667660967288857),(855,8670987648019868237962),(856,927821796849270862),(857,3514711),(859,2810167),(860,73148092724476232504434830),(861,316948317427456577346524676125),(862,8376952114625567170508783421218838),(863,10551803339584254976022),(864,2974031),(869,113811198918815),(870,302083665936084429574922018841),(872,316941969755165780562046828561),(873,2535541387120799571299611384684566),(874,1004402778501988382),(876,1053959972763656298),(877,106390195055573522660458525),(878,13318846477486608433158),(879,16241401953),(880,3416427),(881,133056007774238),(884,93468018327598),(885,309520677191744295699076333600),(886,292183168932524154519998906393),(887,1058470170803527855),(888,117659958960214),(889,316949526353235657380768178207),(891,316948316947818711784551399446),(892,309520677191744295697331257375),(895,1427413770109361527243751217473391537794039839),(896,76170591776981236353024093),(898,15827837888383175671830),(899,8302034753245873963161),(900,2023510),(901,12617752721),(902,1135024766056366199),(903,7895918111459421577231),(904,1053945679448522926),(905,139100570230937),(906,86441110967250403264217105),(907,8633918497494601515146),(908,13023977845518911635516),(909,8633913976300372017275),(910,1139543753141526559),(917,599192298712155905552707436566),(919,8302034738949941076121),(920,8265105217604838694970),(932,1089994265327247447),(954,1008923974476701785),(970,8264843959342521901081),(971,1089956881931444255),(972,1108019114163789971),(978,8302021228151058964634),(1003,2596388617443243893979466885709841),(1016,8670969634171181924506),(1026,16980385949),(1035,135255097401383),(1041,4746633557316180335991557213864088),(1046,8191345281056015605907),(1060,1013431976714764447),(1061,106664373215371),(1062,103366643826715),(1063,3449209),(1064,16712122584),(1065,1292603468309823520),(1066,316945899096179477577526935566),(1067,1008893188151312417),(1068,2892063),(1069,86441775126610894857117713),(1070,67708074110159690749141139),(1071,302093943945603180294874783806),(1072,272370687658118413084185018382),(1073,3547423),(1074,1058448728514674830),(1075,52592221089768604256657434),(1076,103366442344601),(1077,999912926259798087),(1078,123709890773149),(1079,128657491705979),(1080,10551947470165694996494),(1081,133056611958907),(1082,136351656632407),(1083,136353804632183),(1084,2040003),(1085,8965991420966902775942),(1086,2596420805395902280315101662937105),(1087,106390195055573522862243872),(1088,1053962173397459034),(1089,133605361377481),(1090,1053965471932342368),(1091,1843415),(1092,123705729663118),(1093,8302025745496863408282),(1094,9335174032860487762098),(1095,2393477854722759284787159746428950),(1096,1818839),(1097,8191286710067912761498),(1098,963850593868234838),(1099,999886538785611791),(1100,3514721),(1101,3481935),(1102,3449143),(1103,9335065933273478963345),(1104,316941969902528046926471020558),(1105,16510140487),(1106,1139531115805270173),(1107,707150362641645626),(1108,3383643),(1109,9335065933273478979741),(1110,2231260673295306039985643670609934),(1111,1292593571497066510),(1112,10588980570453130428442),(1113,981864992377716826),(1114,1053955574717079606),(1115,16509362215),(1116,1117015866715676750),(1117,74962034901235487602073643),(1118,9076888057641853968559),(1119,1139534414675984537),(1120,1139534415615557826),(1121,12282355882),(1122,1253521),(1123,12550643865),(1124,122060556427459),(1125,3383607),(1126,1117015867520983130),(1127,2231330003076068079050257051369486),(1128,1053944579600900150),(1129,86440483710397902728937489),(1130,3449175),(1131,1108009767510065346),(1132,15101001873),(1133,3383639),(1134,1135043459901522039),(1135,2547999),(1136,1117005969500332110),(1137,963870386419589150),(1138,1053955574985613390),(1139,103367622220589222437576729),(1140,1107986125593895062),(1141,7600882813318015877254),(1142,2892119),(1143,3416445),(1144,1117015867252465760),(1145,14315123807345938333762),(1146,5801326268327076177869042587263004),(1147,10551947467966604615705),(1148,129205167055008),(1149,1116992773750186014),(1150,8191142586633432547467),(1151,986376289995923603),(1152,8191196629828960985235),(1153,1135035759562022942),(1154,139100771729562),(1155,2596457951153752739105010887622688),(1156,13392912725343566938174),(1157,716150965162065966),(1158,842260551895662682),(1159,35560540677029358972638754683616469018),(1160,8191196638075298168971),(1161,122607224758425),(1162,932341340804694166),(1163,1117015865104982112),(1164,122607224742041),(1165,1139547611231699122),(1166,16510623951),(1167,12282355854),(1168,2892111),(1169,139103322218690),(1172,1134993976173994014),(1174,139103322218574),(1175,1013431424408059958),(1177,139104933011672),(1178,2744607),(1181,1117015863494451230),(1182,16510402735),(1183,1117015865105063990),(1184,2393542236974530736983432948293646),(1186,13289054383),(1190,113812004266123),(1192,1058448728716075162),(1194,1135030266030686301),(1198,16576872534),(1199,3936217655110472940055403155513522409217073162),(1203,128655344132262),(1205,11745288327),(1206,1121529913046393045),(1208,138550948855964),(1210,14228775106),(1211,9298280544713001337015),(1212,129207784136843),(1215,106692426492474327390945336),(1216,1139532216458084546),(1217,8080547705428576125083),(1218,139100838338653),(1219,8191345281055680061587),(1221,3481963),(1222,3947936531135578103834),(1225,1103514963975757970),(1226,1540279),(1229,2535600817613336264246904549015577),(1231,139104597278907),(1234,16309215439),(1235,133601266843678),(1236,123709622509762),(1238,1013431426891710658),(1243,15101231298),(1246,1013431976714641568),(1251,139100771664026),(1252,6715398548333900587023),(1255,86441406115155582617075737),(1257,837769594638655542),(1258,102816283861146),(1260,2028466290842674116885172300431366),(1261,16510427302),(1263,8634076146574324023502),(1265,986391685037965471),(1266,316948316947800696835144941590),(1267,102816552321087),(1269,16712106168),(1274,10604068894),(1277,316941969755089202875707113494),(1281,86744781268205005653295126),(1282,2040030),(1283,102815746990234),(1284,123615100291544634567647238),(1285,299607786669183913019509448718),(1289,1135043462049980611),(1292,963870386017198219),(1294,136905506881749),(1295,100067236364351),(1296,16510632071),(1297,12617969311018801094687),(1299,73450914385104509913620614),(1300,16711418009),(1303,1310873),(1307,1310777),(1309,10551929453568162258958),(1313,1540129),(1316,136905708208281),(1317,8191340772507713495199),(1321,16913473778),(1323,102266258841655),(1324,102816283877533),(1325,8191160601031942029459),(1327,15772115119),(1328,1089974476467519658),(1329,1990878),(1331,86441110967250403264249873),(1335,16712106200),(1337,128654538793103),(1340,134156727763122),(1341,123709890977986),(1342,38689980096166526353399833),(1343,16712098008),(1344,174244180207741280948133225608828426600473),(1345,16711876791),(1347,1004403333962866838),(1349,1139531114798727325),(1350,9335052420825128337562),(1354,1818807),(1355,3874266661626332119106),(1356,71032583247640519492722845),(1358,135252279746738),(1359,133606435135689),(1360,86441406115155032525709329),(1362,9298167905236373741599),(1364,118211728695490),(1365,16577380406),(1366,16309076134),(1369,240187873930756292923244126234),(1370,1008925627905638552),(1371,999919527357120666),(1372,16979853469),(1373,1139532215182966941),(1374,15168364745),(1377,133606435119305),(1378,86441553801713007995387935),(1379,139098959618201),(1381,11745239175),(1382,2039968),(1384,16510632111),(1385,1058449279075868826),(1386,133606435135701),(1387,8191286724913870004363),(1388,999920078253801619),(1389,12349333649),(1390,1433770),(1392,981870484633411611),(1394,66496823744058005491155082),(1395,86441553689108172293513230),(1400,16510623959),(1402,873796744135131270),(1403,16980582584),(1404,139104933011640),(1405,74357904041848494076903570),(1406,8265123242997524987979),(1407,968376734960574611),(1408,76473561110659443088392348),(1411,9187491980684071288992),(1412,102266796490815),(1414,102266795712559),(1415,7600896314770914394139),(1419,29319808766377181814431770),(1420,139100771729578),(1421,8191142586633432539271),(1422,981886985562701887),(1423,2072825),(1424,873794546387083410),(1426,963853886832238615),(1427,873801694353678506),(1428,136355885498589),(1429,9298276041113441419442),(1431,264948488215860274008162517009),(1433,40213690508615571774412528589986054176),(1434,1108019114768122022),(1436,12416573610),(1442,711654509138894875),(1444,16510541983),(1445,1761439),(1447,16309272791),(1448,8191322730618527391891),(1449,70730351788228314701971594),(1450,8191142586083341156487),(1451,7896044219949998620695),(1452,8929070911221920907410),(1453,138551015891110),(1454,16309215391),(1456,1008906383766847551),(1460,8670969634721742692491),(1461,963870387493060671),(1462,16712098014),(1463,963870386016215063),(1464,128655344214191),(1465,65289410570967669760229521),(1466,16980074680),(1467,12617834656),(1468,9076892583232787726514),(1469,70730462473201304657838274),(1470,2040052),(1473,14228668561),(1474,8191345281055680061597),(1477,1499296),(1478,1008885483583037465),(1479,11745321099),(1480,1117015867252736089),(1483,12617769105),(1484,128656685785135),(1485,15101321279),(1486,15101034641),(1487,927841589534507071),(1488,16309297359),(1490,123705729695886),(1493,8191142586633432547473),(1495,135256239595559),(1497,135256239595695),(1502,12617752729),(1504,1286297),(1505,15704998063),(1509,138550948659356),(1510,16980066479),(1513,117661570228358),(1515,9076816020390324592806),(1517,1013430877135978650),(1519,139100704678063),(1525,1630427866859003951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2095307 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2302492c0d10525 0x1d9a0d5c1ab078a 0x16ec409490f921e 0x24ae04b8780924f) (w 0xec613a83b10a55 0x96c40a87750abd 0x14ac1b483609263 0x1cba49bc22104ea)) (q (w 0x1a7c27f472f83f2 0x5b45464939874a 0x13b454c43138626 0x1c3c06949438972) (w 0xcac58f81f3040e 0xc9c2a587a905ae 0x24c24a3c0130622 0x1bc441184ef124e))) (q (q (w 0x20643d4855116d6 0x20542ff824f00ae 0x204132870e9047 0x251c411878101a6) (w 0xb5c58f881d0f52 0x4c18883270a96 0x22541a8892a81a7 0x15ac367846b10c6)) (q (w 0x2e442ff857902ca 0x1d3440e825b102a 0x143403c426580d6 0x9d408d8265136e) (w 0xb0c1958b1f0fda 0xc44193823105ae 0x2a2c20c890e84cb 0xbdc13e82fb0276)))) (q (q (q (w 0x120a17bc0130622 0x204c2dd8423130a 0x20545c885ff05ee 0x1ea44a380d30aa2) (w 0x152c40c826516d6 0x96c19382c305ae 0xc4440d86f10f82 0x34e58f881d0026)) (q (w 0x153c2dd83790599 0x47407a860c84cb 0x33c1f342cd8362 0xc9a067c3fb0916) (w 0x2de217bc2c3061e 0x15341f9851506d2 0x289c2a442fb8fda 0x145446b8a210756))) (q (q (w 0x1fb417d854d07e6 0x206c06987090026 0x2c840b780a08027 0xd82069c2731096) (w 0x88449e827513b6 0xeae494878a85f7 0x24fa1fdc54b0f9d 0x11ae3e685fb125e)) (q (w 0x233a245c3bd127d 0x1d44ef87c30286 0x7cc39287770aae 0x1efc19581cf040e) (w 0x17dc23585d90916 0x20143af85e30bbe 0x24fc3e685fb0f9e 0x1f342fd83fb0f92))))) (q (q (q (q (w 0x1ddc03a88ce88d7 0x73c10381f30e4a 0x263430e8bdf065a 0x20143af83790296) (w 0x1922245c7c90f72 0x1040c2823d0282 0x24dc0f9879f0eee 0xf5c1fc85170a1e)) (q (w 0x1d7c2ed89b707b6 0x1f242d587b9100a 0x122c3e188c916f6 0x17dc17f83110f7e) (w 0x1f3c23583fb0bae 0x178c49f87cd0bf6 0xf5e49f83bd0bbe 0xfee05889e70f71))) (q (q (w 0x21f2235c0751159 0x2c7c3e7448b8aa6 0x163c28b852a8a1b 0x10ae02d842a8a93) (w 0x1aba306c70509fd 0xbfc32446af8a2a 0x1bc62cb88e88c93 0x1f2a29fc9090a7d)) (q (w 0x28ea382c78909be 0x1c3e3e587890046 0x15322d8c58b0b61 0x14e43fb47818bae) (w 0xaaa19bc333066e 0xd6c40d439f873e 0x210a3d4c0e301f2 0x1fb62fd87c188b2)))) (q (q (q (w 0xea409c1410edd 0x1ff41a4403b8706 0x7d418781989047 0x6640fb8ae48333) (w 0x23b40b241998c3e 0x3a443ec2c11097 0x66444ac7550e92 0x13e41e685db003e)) (q (w 0xe9444b82c08333 0x594361869711b6 0x4cc57281e50e92 0x7c27c81990f12) (w 0x206c01185e70bb6 0x20341e6836f0216 0x18bc1a483ff1286 0x12e430f8b85044a))) (q (q (w 0x2b920ccc7fd0242 0x1c52099c1eb0266 0x7e43aa80e9115e 0x17ac39b8ae500ea) (w 0x222a0fcc0230bce 0x4cc3c481f903fa 0xd241ff81991062 0x2e144a1836f101a)) (q (w 0x187c08584b90c5e 0x206c3fe82250242 0x152c18988728217 0x2aec41183fd0326) (w 0xe22085c7fd0216 0x42c3fe8abb092a 0x115c07c85e88217 0x63c3e5850f1036)))))) (q (q (q (q (q (w 0x8c50285d9152a 0x4ec09784bb020a 0x125c45287891326 0x12ec24883cd15b2) (w 0x592099c891025e 0x7943a483a51242 0x22ac0e3806b1062 0x8c2f385db0d72)) (q (w 0x206c40684bb020a 0x42c1a383e90196 0x163422b418f8d4a 0x218c361870f02ca) (w 0x176c1d286a10d2e 0x20c440d80230bce 0x22540fa8b728327 0x17942ed889f1062))) (q (q (w 0x1d40c941998046 0x4140cc873703f2 0xf3440d880d0976 0xd1c1f480c50196) (w 0x63c3c486a50216 0x21cc1c188910bf2 0x316097813306de 0x3e413b822b0f95)) (q (w 0x281422b89fb0a8a 0x1cdc3d9889f1062 0x2184235806b0102 0x8c2f385eb0bb6) (w 0x20341b784bb020a 0x206c09788730706 0x31409d81630f12 0x31609781331122)))) (q (q (q (w 0xee2082c1eb1379 0xe24090410b80e6 0x4be12282728243 0xea2099c8db0249) (w 0x139c00c41638102 0x3e42838a3a831f 0x6662c689768327 0x4820f5c3790a7d)) (q (w 0x13b440641f59496 0xb4c0cc41f98242 0x22c41841998512 0x1ecc0c6838d0512) (w 0xc9c17888c30512 0x6360c681990596 0xb2c0c685f71539 0x127c4d28000831b))) (q (q (w 0x87416580fa8333 0x22f430d80fa83fb 0x17dc2e9821d0596 0xa260c6899504ef) (w 0xb4e0b288590239 0xb2c45e8a1301f5 0x3ee14485f7043a 0x21c2144c0e90239)) (q (w 0x13c440a40938126 0x242e788ea8627 0xb3c4ca8277062e 0x63407d84f109e6) (w 0x3ee0c680fa8713 0x70c00781f7023d 0x9dc18b8009057e 0x265410e891f03fa))))) (q (q (q (q (w 0x2e2c1c480fb059e 0x2ad207dc18d0bee 0x2a0c2d686570aea 0xb3c2fb80fb0032) (w 0x47c2138a82823f 0x2c7c16785f707a6 0x20240748312823f 0x22a0e1c1810a26)) (q (w 0x20820fec7851276 0x14540a2421d8b7e 0xc04417825f84be 0x87c04087db04ef) (w 0x187408f81bf03fa 0x3ec00c8751031a 0x13ac40a84ed1012 0x152c41742bf8596))) (q (q (w 0x25c417f82ed047a 0x16fc165860f064e 0x70c31a867302aa 0x6fc0fe82bf1042) (w 0x643a88223023e 0x63407d861d0fb6 0x70c1658276859f 0x1d4411182bf1042)) (q (w 0x1ccc03987db0032 0x47c0df81fd059e 0x70e0c680fb0c3a 0x2074366825f0ccd) (w 0x643ab85db09d6 0x265418a877105fe 0x1f8c0df81fd071a 0x18740e1808b0bfe)))) (q (q (q (w 0x88e08f818d01f6 0x70c045854b0719 0x47c07d818d0c3a 0x207427888b884bf) (w 0x22ec41f86cd0b4a 0x88c41484a504be 0x265417f83150ee2 0x176c1c687e30eae)) (q (w 0x7f40e1808b0bfe 0x63430e811f037e 0x1f6a07dc0fb0032 0x47e33388bb0bfe) (w 0x63645c8b1f089d 0x6c20dfc5fd0f19 0x11920e1c155041e 0x16c4201836d136e))) (q (q (w 0x150c2a441fd93d6 0x88449e8add0a56 0x68405380ae841f 0x88e07686d2815f) (w 0x10fc12fc0ed0555 0xafe04e83dc84ef 0xb3e32f86810431 0x1f52180c2bf014d)) (q (w 0x1532189c0b114be 0xe2605887d50622 0x2c0427781770911 0x17cc2bf85790ad6) (w 0x4c076854d164e 0x2dc16483891696 0x1fa42f785e3101e 0x20240f481f1039e))))))) (q (q (q (q (q (q (w 0x2e7c0f7874b03e6 0x2c43ea869d0542 0xea658f854c8713 0x29c18083130712) (w 0xc4e38c82548603 0x73c2f585e305fe 0x2c418f87a113ce 0xc721c4c4af0542)) (q (w 0x1eac21f822310d6 0x4ec0dc81770026 0xe2419380331696 0x73c229874109ea) (w 0x7cc3d681e90eba 0xa8405887a113ce 0xc7c111c7b7063e 0x88c3d343898a96))) (q (q (w 0x2d2c5b54223863e 0x1eb42298741087e 0x2c43d089e703e6 0x13d45a787b28773) (w 0xdd41bf895e87a7 0x1eac252831d035e 0x2dd4019813b02ee 0x1e8c3c785e30592)) (q (w 0x73c22987410f5e 0x7a43ae81f10e46 0x1ec44f381f30f5a 0xee405887a10622) (w 0x1ed2019c2a1063e 0x3b427a803316da 0x1d041c483d30026 0x1ecc18f82a108a6)))) (q (q (q (w 0xc7c18087a70446 0xc643cf4033814e 0x2022111c033014e 0x22c54a84e909ea) (w 0x2aac1a0408b8bc6 0x88c04583018f7e 0x29a045c0a70066 0x2a54019c0330602)) (q (w 0x22a111c0a709ea 0x1bc2180c033123e 0xc0404b86b1050e 0x29c05882230faa) (w 0x1372143c0330116 0xa1c48882430bee 0x1f54019808b014e 0x6ea143c0b10446))) (q (q (w 0x43c358890b0486 0x88c3ea8287022a 0x29c04582570066 0x7c30640338162) (w 0x1d9c03982888117 0x1f43ad871f0e7a 0x4563f68844821f 0x43e08e810f16ad)) (q (w 0x6ee39985ff0e71 0x203a085c1410215 0x14245c542238bf6 0x1862143ca9501f6) (w 0xb0c5ba42898946 0x18dc44e82b50603 0xc662f285eb023a 0x89218ec7d70f11))))) (q (q (q (q (w 0x155c4ef43418ba2 0xd062fc84770682 0x261c1c282b30d1d 0xd04594857b07fa) (w 0x89458f887308ee 0xdd658f82248683 0xd0427584ed126d 0x8944cf84770a2e)) (q (w 0x5dc21a434190e6 0x1c541e3873686ff 0x7540d786cf10c6 0x1e243e5843d01f2) (w 0x13ac277821b1036 0x210c2f585db03f2 0x1ff44c0849d06ea 0x12ec3b784b31062))) (q (q (w 0xdd623b82250682 0xbe409d81770639 0x20341c786990526 0x90c5c189750e6e) (w 0x12742f585db14c2 0x12cc41884b70ffa 0xd042eb83750046 0x2a54112847710e6)) (q (w 0x138c07d431d86ea 0xd0654a847701f7 0x133402d82930e2d 0x93a1bac495092e) (w 0xdd6530837502f6 0x21cc23b84b30622 0xe161a0831d044a 0x21cc18e834106e9)))) (q (q (q (w 0x894439831108ee 0x3d4348835286eb 0x65438782cd074e 0x1b3c36188630d2e) (w 0x179c2f585db04aa 0x8c3e587fb0f36 0xc7400180810342 0xe1441883410bd6)) (q (w 0x1dbc4c08363093a 0x11dc3fe83750976 0xeec40640f5844a 0x1ff41ba898101ea) (w 0x10aa07ac22508ee 0x17e42c9824f14e6 0x3d43c481770832 0x89423b83750bae))) (q (q (w 0x250207ac31d10e6 0x20438e8319102e 0x20c43a487550082 0x138c00c881b0f12) (w 0x17dc0fc84eb09de 0x17941a087cb01ea 0x21cc11284770a2e 0x3d62f5831d0006)) (q (w 0x5e60bc817b0d1d 0x2b420bdc43d035d 0x213c29b41f98b16 0x126407a42258c6e) (w 0x3ec54a424f8596 0x159207dc24f10de 0x1cd2127c57707b6 0x29e2165c7270b7a)))))) (q (q (q (q (q (w 0x13407a857707b6 0x23244db82cd90de 0x13443784b309c6 0x18540c1838a8633) (w 0x2e0c16581e303b6 0x5d438d431d88f6 0xb3418e41ed83da 0x16f43b642cd8632)) (q (w 0x23fc0f6431d8ec2 0xb2c0ef861510de 0x73c0ea838b03c2 0x12ec46482cc83db) (w 0x21bc02681ed063a 0xc720f6c31908f6 0xe2c166c1d51572 0xc6423d81ed09de))) (q (q (w 0x7b6437804d039e 0x138c1c582cd08f5 0x21bc02681cf09de 0xd0620b8820859b) (w 0xd4e0f681cf091d 0xd8e0bb84ef1755 0x7440ee89030e6a 0x73c3b682d70ea6)) (q (w 0x1cea1bac30f054e 0x1d640ee86ad06c6 0xdd42da877305ae 0xc3c15381cf065a) (w 0x5dc0ba871686c7 0x774356873b06eb 0x73c3b982d70eb2 0xdd439a4385861e)))) (q (q (q (w 0x1d4c0e881dd1206 0xe142da876d05ae 0xc3c1a982a7039e 0x73c1b1832d03da) (w 0x73c19581ed06a6 0xd4e27583de83db 0x20b21b1c4f51125 0x1c4019437589d6)) (q (w 0xe162fe86da80e3 0x15f20cac3230329 0x13a408243898aa6 0xe3e2c188e6820b) (w 0x58a1dcc5fd10fd 0x13bc52541638aa6 0x1f6058807c878f 0xca13bc58704ed))) (q (q (w 0x16ec32343d3965e 0xede00583b687b7 0xae20c9c5870325 0xc8c2a342b985b2) (w 0xf7e05886008647 0x223a1f4c1db0fad 0x17fc08643fd8642 0xffe32788d6821b)) (q (w 0xc1a201c58310bd 0xc84262430783b2 0x79e0f384be882f 0x3ca20cc01f1665) (w 0x77406a40f38bbe 0x109e2c8867481ab 0x1fc21edc54f07b5 0x3401d442b89da))))) (q (q (q (q (w 0xee27481e6801b 0x2f5a07bc4ef01ed 0x17c407941e78bee 0x12b41f78a9681e7) (w 0x1f221f7c365035e 0x6c20741098212 0xfc26784d30b46 0x17942ed867a881f)) (q (w 0xc0e1818834886b 0x113e41f85b5108d 0xa741fa80b50a15 0xb2421a812b0562) (w 0x11042f285eb01da 0x1bd435a866f0c56 0x16ec34a446b91b6 0x124618889e288ef))) (q (q (w 0x11de0b784771219 0x11dc24cc09704e5 0x2412256c2fd02e6 0x12b412184cb08ee) (w 0xc4438844ad8a9a 0x1f72256c4ad0a9a 0x1f4225bc8370b7a 0x3d225cc7f70b7a)) (q (w 0x59225fc54d0c0a 0x212c09244c58d86 0x12b446881ed0bb6 0x29e2265c43f01f6) (w 0x3d42f2817f02d6 0x10fc07d88d103da 0x1624446416b879a 0x3d426583cd02d6)))) (q (q (q (w 0x1852265c4ad0a9a 0x132e25684cb0306 0x12b4265831908f5 0xb9c33784d2895b) (w 0x288c54086b508d6 0x179c2f585db02d6 0x15342e081ed0bca 0x12b41c580fb11a2)) (q (w 0xb5c30a44cb8b36 0xb0c18c847b0996 0x153458f817f087a 0x132a18cc31908f6) (w 0xc6419644cb8592 0x29e218cc54d091e 0xc4417c899f019e 0x133621e810c819f))) (q (q (w 0x440508b9d10b9 0x9d4296802b076a 0x2dd438882310bf2 0xbe402b84ad067e) (w 0x15342068b190622 0xf9c24685f889bb 0xbe426e85690f32 0x103406785770622)) (q (w 0x3d42c780f50a9a 0xb2c039820a87cf 0x2ec100864b056e 0x7416386150c16) (w 0x4f4207879302d6 0x109451182ab027e 0x236c42786ab1476 0x1b0c36388630cde)))))))) (q (q (q (q (q (q (q (w 0x5fc21e81af0d9e 0x12ec23d831d097e 0x17ac2ed849d0966 0xc642a681ed0bca) (w 0xe2c07c84b910de 0x3ec1f388d1095a 0x23942768494827b 0x17ac35587150276)) (q (w 0xaaa09fc0f910de 0x1b0c2d08a2307de 0x18dc319884f11aa 0x7dc165831d027e) (w 0x12dc2f285db0402 0x5ae21e80f90972 0x10f407d84cb11a1 0x82e1f384bf02fe))) (q (q (w 0x3e42f285db10f9 0x29e42b5816a87df 0x82c30a83ef079a 0xc640f680f5087a) (w 0x12b41c580fb11a2 0xf9c09e84bf02fe 0x4fc2b5822482d7 0x7b407a85db14f2)) (q (w 0x81c16584ad0716 0x11ec10286150592 0x12fc0bf831902d6 0x3ec1f388d1027a) (w 0xb040a0846a827b 0xc7409e83cd0bd2 0x8140ff86150802 0x12fc0bf816b08f6)))) (q (q (q (w 0xf9c468838b01f2 0x7b407d85e50632 0x12b4206854d0b82 0x1e1c2dd8782827b) (w 0xd0422e8444827f 0x2dd416b8af10ae2 0x1da41f185650ad6 0x243445388b3027e)) (q (w 0x3d409e80130b22 0x15c16f80fb0c46 0x21bc58c831105f2 0x2d7407a416b8a9a) (w 0xf542b5899e8417 0x213c57883410332 0x4fc07381130c6e 0x16442f585710416))) (q (q (w 0x5f2105c86f01ea 0x1c1058bbd1692 0x4c2c881ed02d6 0x3ec31180f5027a) (w 0x5ae437854d0622 0x5f62a682e310dd 0x213c1ea8af10681 0x1594089856b0c6e)) (q (w 0x1a5409f83e301ce 0x16440f685eb08ee 0x188c07a813d0026 0xc4417c805701f6) (w 0x15c42a6886f1632 0x15e0b585bb02fa 0xc4402b822d0e21 0x4f4009886f0a9a))))) (q (q (q (q (w 0x127c009405781f6 0x4fe07a80fb027a 0x4c2c8838700ad 0x15e07a80fb027a) (w 0x246c19f844d1265 0x153402b813f044e 0x3d407d813d0026 0x3ee2ac842c80af)) (q (w 0xc44437884d00ad 0x15e09f854d10de 0x4f60bb81f31115 0x26dc1fc854b16f5) (w 0x143c09fc4e31192 0x7fc47a876682d7 0x73c5738b9b09ca 0x17ec415417d9736))) (q (q (w 0x17ec39c41ed9052 0x3a43a7420b8e76 0x8140e7811d02fa 0x17ec3f2417d9736) (w 0x2a843aa42258fc6 0x1f6a116c7890e6e 0x166218cc8350b72 0x1e543a8431d90f2)) (q (w 0x50c0794387835a 0x16445d943e38bce 0xf9e2f885530006 0x46c43d84270691) (w 0x15341ab835f12ce 0xd5e2c8893d0442 0x153c00183e70ff2 0xee21afc5f10aa6)))) (q (q (q (w 0x1fa41ab43e792fe 0x13c45cc800306be 0x290c12a43ef8be2 0x18cc01286c305fe) (w 0x1d2a012c4a30c6a 0x21c41a881cf145e 0x204414387bf004a 0x1ac40488070a96)) (q (w 0xd7c1f787d507ba 0x13cc27285df0ca2 0x297c2c884f109d6 0x10a41f9402587de) (w 0x2dc48343f987de 0xd2440885750946 0xfe42b0856b0a96 0x1d2c0ec85151586))) (q (q (w 0x20241f780250032 0x19441af87e9100e 0x13c42c885df0bce 0x9627284f309d6) (w 0x36440888e10511 0x13ac27888071012 0x9ea06cc4e5071a 0xb7c106864d0cb6)) (q (w 0x1abc005803d15f6 0x9b4135823704a6 0x2041d386a10cb2 0xd2c1e580a901b2) (w 0x51417583f3042a 0x940538ad10006 0x1394223896d068e 0x16441ec85610ad6)))))) (q (q (q (q (q (w 0x13c27884eb0a66 0x266c3c5403d89e6 0x1cfc3c187850f1a 0xb240738430809f) (w 0x2a63c287511066 0xf6223803d0a99 0x164429383391551 0x5543ea403d807a)) (q (w 0xa3a06cc77f100e 0x245c0544145850e 0x22c42f640a98f8a 0xeb40d8420d95c2) (w 0x6fc3c242538bda 0x9b60ed85e0837f 0xad413dc2970175 0x16fc0494289856e))) (q (q (w 0x20a41bc83e48127 0x13fc0c685ff10c2 0xf2a14bc1b10c76 0xd7e19c8b8306d2) (w 0x1ee21d6c2871611 0x13fc049863b052a 0xf6636083a4852b 0x39c09b43ef8a72)) (q (w 0x161433383da87f3 0x138437080a50a82 0x21bc1a880e70c6a 0xa52052c61d0102) (w 0x2943a787570b0a 0x29630e808110de 0x1f0c3dc81c30f91 0x29630e8081014a)))) (q (q (q (w 0x7aa0e1c0e7082d 0x1dfc3c189a711f6 0xa562ad871083d7 0x238405b81d90abd) (w 0x20242b388b90e96 0xc4414a40b78efe 0x84414b4295933e 0x21bc05285dd0bfe)) (q (w 0x6b2052c0030102 0x2dc05281cf1572 0xfba052c287014e 0x204052882f15fa) (w 0xa1c05380b70006 0x8f40f540a590de 0x29449d89a70ef2 0x64001829510de))) (q (q (w 0x13ac278854d06ae 0x1444012819909ca 0xae427980a7050e 0x4ba012c03d067e) (w 0x47400180a580d6 0xf428a8024816f 0x2e3438a8732804b 0x164401285f8807b)) (q (w 0x1b5a0f5c1210333 0x1adc15e42118c8a 0x129c4224295856e 0x12ec0cd80c4852f) (w 0x31630f80f50242 0x19bc30581a3056d 0x544173814d069e 0x59439589e50d9e))))) (q (q (q (q (w 0x3e42f285eb0bb6 0x187a0a6c79b0ff6 0x274c3e74151963e 0x68e2318a488337) (w 0x1d1215ec2870025 0x1f4a1abc7590b72 0x71a1edc8030b72 0xf6c231440183d2)) (q (w 0x105e1ed845e881f 0x103420b8ad508c9 0x103e0a8804d081e 0x105e39385b90e75) (w 0x5440268a9f081d 0x13422682bc809b 0x2be40a88a7f07b6 0x20a2026c2d902a2))) (q (q (w 0x54602687e30b7e 0xe921c5c36b0715 0x153c3b643db86f2 0x50c5a28760881f) (w 0x2da213cae10fb2 0x103c3b240b7843e 0x1ac04086e8881f 0x2e6417d80028853)) (q (w 0x10b6274878885f7 0x176417f8bc310cd 0x111e3c38779075a 0x15dc274877d136d) (w 0x152c3c38379088e 0x1dfc3bc8b45085a 0x138c27384e90f06 0x1424195442d8a0a)))) (q (q (q (w 0x8a222ec5d3088f 0x14241c4832d0696 0x18e444d82298bee 0xc04082530713) (w 0x138c1d685151786 0x10b4143816709d2 0xf2414c425388ba 0x94e12984e90b56)) (q (w 0xc11e86cd0e95 0x152c5e1880b0b56 0x94c3b2832f0faa 0x139c22e85d905fe) (w 0x139415e850509c6 0x94e21684e9075a 0xb2438288b7099d 0x22743e588430882))) (q (q (w 0xa1c0e886bf0c6e 0xaf42fb87550ede 0x138c129842d084e 0x139427482870082) (w 0x94c3f08b1f0b56 0xc442234253900a 0x7cc4f3432f84a6 0x18821d6c287014e)) (q (w 0xd406d82190c8a 0x4ac09683f10536 0x282c31b80bf0c4e 0x4b214dc441023a) (w 0xa6c31b80170c4e 0x161c073868d023a 0x210a00bc2c90882 0x1f3435582bd004a))))))) (q (q (q (q (q (q (w 0x1dc43f18141050e 0x1e626180788537 0x1a32213c43d0abd 0x163c59a442d80d6) (w 0x13ac0128120888f 0x18c4093863e88bb 0x3d4565887a824f 0x117e043812f00ae)) (q (w 0x20c2231c1e30abd 0xb0223bc7890e56 0x8743ed448d8d66 0x1d3c2db8758843b) (w 0x17fc2fe835c893f 0x6ae19781aa894f 0x112a256c34b04ed 0x664009402f805e))) (q (q (w 0x12de150801f0b0e 0xd241b480fb1579 0x113450e8a6f004a 0x295c1fd40fb90f2) (w 0x2c3430e436993ce 0x163c28a839887f7 0x35c1fb856b0f96 0x2acc0a389d907da)) (q (w 0x10fc038834d0d06 0x1e443e386c5081a 0xdc43af84530e86 0x17d41d3848b06f6) (w 0x1b0c34b831f00ee 0x11bc0f4895504aa 0x17c41cb81cf0bc6 0x2d8401981f107a2)))) (q (q (q (w 0x1704053836903e6 0x2d2c00940d7850e 0x35e14380a701ae 0xa1c06b822f0025) (w 0x18c1ca4147814e 0x12f458b81490d06 0x1c413b8125069a 0x1e3c3a0875d028e)) (q (w 0x236c06b879f0f5e 0x95436186c90d2e 0x7c45b0895507a2 0xda40e781f303d2) (w 0x29c2f1846f08a6 0x18e14380330b82 0x18c28a858f15a1 0x10fc076836680e3))) (q (q (w 0x297c20e40d783be 0x2d42031c06300e2 0x51e0f4807189e6 0x18c0a4c5c10a99) (w 0x8be22483e680c7 0xa121b3c21507f9 0xa1605f86610d0a 0x22420e1c2c90385)) (q (w 0xfc4095437188ba 0x1c241f540d581aa 0x2c1cd437b8d1e 0x5bc3474395850e) (w 0x25c048868e8737 0x4bc1e9883c8123 0x4ec0bb81b9104e 0x2c43f083ad1062))))) (q (q (q (q (w 0x7c439b81e90ede 0xc7c3d980a7026a 0x35a1e8c2870f96 0xdfc5a9881b079a) (w 0x18c257882709de 0xf444a88905108a 0x20c43aa876f0d3a 0xeb40f781e90f66)) (q (w 0xa1c3e58135063e 0xcc1cb80b10fc2 0x2d2c49b40d7814e 0x2c43f082450a2e) (w 0xdfe0538033072e 0x2154413836f078d 0x21140358063095e 0x1dbc1bf89c704e6))) (q (q (w 0xeb40f489251062 0x178c1438135039e 0x2c43f080330be2 0x35e1e880d7014e) (w 0xc7c09ac2870f95 0x153206bc0d70f66 0x71c0f880a30706 0xdfe4e384ef078e)) (q (w 0x162c4ba84670505 0x271c3fe85f90b2a 0x7c40e084c90146 0xa0e4e381ef03d2) (w 0x13d43a481911019 0x2bfc0e3881b0032 0x7c1bf88270506 0x2c00387b301ae)))) (q (q (q (w 0x45c41889c7108a 0x1d24231419182de 0x203440d87370aa6 0x13cc0f887550242) (w 0x71400c84ef09ea 0x1ecc06b801f039a 0x71608b88310dbe 0xc3c3aa81df0edd)) (q (w 0x73c011832b0032 0x45c41881c50322 0xa4c0b780c90186 0xdda0c8c287124a) (w 0x1c220e6c4e903e6 0x35c00f843101da 0x3d434d81208507 0x211444c83b886ef))) (q (q (w 0x1a6c2a5866d104e 0x1d24076883d0562 0xddc14187090aa2 0x7140e080a30bf2) (w 0x2494003800b0192 0x35c00f82c316b2 0x9f414387cb0f66 0xbd40e688310dbe)) (q (w 0x1d540f881cf0ffa 0x644178832b03de 0x6460c882f1064e 0xc3c04182b90e01) (w 0xc9c5ba881b04aa 0x18cc16183710d86 0x1ff40ca842109c2 0x1cc14387cb003e)))))) (q (q (q (q (q (w 0x1b7c27c880d0e6e 0x18ec1ba867e838b 0x7dc2f084ff093a 0x39c40d875506e2) (w 0x7c36f81c501f2 0x1e2414387cb01ae 0x7164068553039e 0x1d5434682c90f81)) (q (w 0x7c0e28831040a 0x33413e82870f96 0x1e2439b807301a2 0xbdc10441c5839e) (w 0x7360e781290d1a 0x18cc361817b0e11 0x82636f80d7023a 0x210c10480f90e11))) (q (q (w 0x2dd438085f914a6 0x34414387cb0586 0x1082104c831019a 0x7dc00c82090f52) (w 0x7141de81cd0eaa 0xa1c3e5801f039e 0x1c005809f04fa 0x6443c4873700e6)) (q (w 0x231c3aa40078f66 0x27e0e981d70ede 0x716194831114a5 0x1a3416482c31086) (w 0x12c14387cb003e 0x1cdc0398007013e 0x6443c4827d0f66 0x80416b8036800f)))) (q (q (q (w 0x8c2718830806f 0x2034040819506a2 0x27e073812106ee 0x7c3cb842d00cd) (w 0xb0c11986870eaa 0x19e19682870f96 0x209c2a8869b1079 0x203404f88f7090a)) (q (w 0x19b433780810c76 0x35c00f82b10d1a 0x2dd4529409f81ce 0x27c16182c91086) (w 0x7ec418876f0dbe 0x1d5403381cf040e 0x3440618007006e 0x1ecc00580cd0192))) (q (q (w 0x1e2413e82870f96 0x10f41c240078322 0xde38488430017 0x1e14380070525) (w 0xb24033ca051085 0x111431b889d0562 0x1f2c06b801f01ce 0xb24501409f850e)) (q (w 0x1c420c8c0e7088a 0x1c0e6c3110a96 0x8264898a2e8403 0xa92119c00b1061) (w 0x102441880190016 0xb5c11a873703a6 0x1b0c4218311108a 0x8d6463876f0c66))))) (q (q (q (q (w 0x244c10282330549 0x804422832b039e 0x18cc3618843046a 0xa92100c8c70ede) (w 0x1cc0d082870e1e 0x231410082090e6e 0x14c1ca42018f66 0x7bc28e81c900aa)) (q (w 0x58416b80e080a7 0x1a3c02a81cb0042 0x2464480805302e6 0x86100878903de) (w 0x14e01082db0389 0x2812070c0f91035 0x8601080531226 0x4ec0908115015d))) (q (q (w 0x20c44ea816d065e 0x7c07381d90f2e 0x8c3aa82870f96 0x77c52c876e80a7) (w 0x209c248884482c3 0xa5a0b9c4a5095e 0xc3c38541c5891e 0x840d083248393)) (q (w 0x6e405c81b48397 0x1bdc1a582f90276 0xa94454874901da 0x20c40b982550d86) (w 0x72c3c484f503e6 0x1d5414387cb003e 0x1c01088270242 0x210a05cc76f039e)))) (q (q (q (w 0xc4c41841738832 0x7cc0c4867e836b 0xc444228297036a 0xf0409080b905fe) (w 0x228205cc1cf0f66 0x4ec2a588450946 0x101c2a8883d13aa 0x1e24418807301ce)) (q (w 0x73c05c81e903fe 0xa1c3e580d7003e 0x1cdc41381210eaa 0x1ecc00380210782) (w 0xa920c4c6870173 0x1d240dcc81b09e2 0x1f2c06b80e70766 0x20c44138755050e))) (q (q (w 0x90401a82ce8397 0xb041558217017e 0xad4158856f025a 0x434315866f11b6) (w 0x210c36786c30592 0x1d240768a05035e 0x1f2c06b801f054a 0x20c43aa82df050e)) (q (w 0x2fe5668842806b 0x2112086c0d70832 0x82641e82018a96 0x13d40868551006a) (w 0x6243b781cb0f12 0xf0439b83970242 0xd605c87b30042 0x2e401a86870389))))))))) (q (q (q (q (q (q (q (q (w 0xd40b0815a806b 0x1c1e083bd1062 0x198a01ac0210eaa 0x20402940b982c2) (w 0x2e441884e90f12 0x14e2a987550046 0x154c0738081080d 0x21140e285cc821b)) (q (w 0x48417f8311061e 0x13f447781f30656 0x7c06b880d0aa6 0x128c10441618242) (w 0x154c217825507b6 0xb640b94189901a 0x7240f88adb038a 0x1e240b088310312))) (q (q (w 0x1a7c44c8053021a 0xd4406855309fe 0x35c00f8121104e 0x1c14387cb0f66) (w 0x214201ac0210eaa 0x1d24224884312ba 0x5864188755086e 0x13bc0fa854505f9)) (q (w 0x4943c483cd02ee 0x206c43188db043e 0x3d41b886cf0d86 0x35c00f8423035e) (w 0x5ce2a982870f96 0x5cc25781cd1089 0xd43aa883102c2 0x1ecc003802100a6)))) (q (q (q (w 0x7243b783c902c3 0x12c43fe89b682e7 0x134c2b682848313 0x210c1648537071e) (w 0xa942a58845140a 0x3d4427889d11aa 0x39c38a810d0c6e 0x138c0c4813d0f12)) (q (w 0x1f2c06b801f0ffa 0xd42378755050e 0x1cdc003802100a6 0x14e3d9880d02e6) (w 0x3d209ec16d13a9 0x203427681b50822 0x20c40b080b9095e 0x4f43b780210eaa))) (q (q (w 0xbe417f8905108a 0x14a05cc035000e 0x2e605c8053877a 0x3d441e85510909) (w 0x5920b6c0d7003e 0x203427682a50e92 0x1b0c029883102c2 0x39c0e881130c66)) (q (w 0x2e409d81770f12 0x35c01a813d0ede 0x1d5400382870f96 0x73408a40218042) (w 0x1c01086df1062 0x861de8830800f 0x1b840d440358dbe 0x2632029c1810c6a))))) (q (q (q (q (w 0x1e240f9832b05fe 0x8c3b7814b00a6 0xd4406882706f2 0x20c408a8253100a) (w 0x20f201ac7e10dbe 0x1ecc01a80538a96 0x1c36f8831022a 0x5545d28788806b)) (q (w 0xef440640b98276 0x1d543c4810d027b 0x7c0e7820503e6 0x48414387cb01ae) (w 0x4f62a9813c821b 0x8c07c84e51035 0x4f404980af02c3 0x7c3c4815500e6))) (q (q (w 0x48414387cb01ae 0x1d52049c737104e 0x1f2c3fe80ed0e5e 0xad2057c4e9050e) (w 0xcb417f82c3024e 0x49e242866f0656 0x206c0ae815f06f5 0x38c05781171112)) (q (w 0x1f2c41c87fb024e 0x24c274810d050e 0x1f8400f812101ae 0x55c1628212815f) (w 0x8e417282170862 0x121432c826904d6 0x10343978a1882af 0x92415a41738ffa)))) (q (q (q (w 0x9e419682c30862 0x206c083875502ae 0x9c1de80a302e6 0x2e408b806b01c6) (w 0x19bc057813b02b2 0x20e43fd879b090a 0xa1c3e580d7003e 0x43439b88270242)) (q (w 0x1f8401a809309d2 0x1ecc09e87b3000e 0x4f609e87b2815f 0x38c08b83430c59) (w 0x52c09e83bd024e 0x43404980af0ede 0x35c00f88390ff6 0x4843f082870f96))) (q (q (w 0x1ecc0038035104e 0x1d5407584d48127 0x1f2c41c87fb05ae 0x18c411d8239050e) (w 0xcac19682ff0c7e 0x7c0908553040e 0x209c3f0876f0296 0x7c41c87fb024e)) (q (w 0x48414387cb01ae 0x1dbc0a58553040e 0x602057c8270fc2 0x12444440eb82c2) (w 0x38c0758789022e 0x49a024c2870f96 0xa1c3e588390ff6 0x13fc31d8049040e)))))) (q (q (q (q (q (w 0x12606b801f0aa6 0xec0e380c10155 0x2e43c4808909d2 0x2bc024813b02aa) (w 0x209c09087e10ffa 0xefc406403b840e 0x1c3d980930076 0xf04406403b806a)) (q (w 0x40400b86a28093 0x206c3a486ed01de 0x1f2c00c84f10eaa 0x1cc0aa880d050e) (w 0x12439b81db01ae 0x1f84413803b1062 0x7c01a8789000e 0x224440d40178f66))) (q (q (w 0x3e409b82008113 0x5b400b88911036 0x1cdc0ed84db10c6 0x1f2c3d987890092) (w 0x209c00387e1050e 0x5e01d8831006a 0x1263d9855100a5 0x2c7c421843d0c81)) (q (w 0x35c00f84f50046 0x210c16d831a80a7 0x14a049c43d0ede 0xec41881210092) (w 0x210a029c80d002e 0x1d2421e81ef1452 0x20c406b801f0dd6 0x864108851a8157)))) (q (q (q (w 0xad4117821706ca 0x19bc07682c904ee 0x5ec36188db0d9e 0x60c3aa40af8946) (w 0x21145028843015e 0x1ecc06b801f00a6 0xd441382870f96 0x13d4011803b1062)) (q (w 0x13d4044880d002e 0x211200bc80d002e 0x7a42f084a31572 0x8c06b801f0aa6) (w 0x1aec3b7405389e6 0x154c279802300a6 0x124a029c81b003e 0x1f2c040818106a2))) (q (q (w 0x209c00387e1050e 0x13fc31d803b1062 0xd43d980170aa6 0x2be06b8121003e) (w 0x2e625e85531271 0x1a0c060c4a10515 0xd341a780b900f6 0x1d543a48277024a)) (q (w 0x20e43cd80231232 0x226435982870f96 0x35c00f855309fe 0x5c057878900a6) (w 0x209c01a803b1062 0x1ecc00387e10242 0x2e63a4855e80f7 0x14c2a980d7003e))))) (q (q (q (q (w 0x24c2af40eb9062 0x2ac42280eb0d76 0x2bc3c4805300f6 0xec41880170aa6) (w 0x7c0908827006a 0x1c3f087b301ae 0x1d5422480be802f 0x13bc011855f145e)) (q (w 0x7c3d98553002e 0x10ca01ac0d70dbe 0x125c40d895d036e 0x1d24224849d0696) (w 0x17841d3836f086e 0x10bc3aa83a508c6 0xd40f881ef0e6e 0x35c00f84ff0d3e))) (q (q (w 0x13e43d98553072e 0x5c27780230dbe 0xee2a580f4806b 0xd6003814f0069) (w 0x1b0c421844902c9 0xd442038633009a 0x35c00f80e703b2 0x1b7c2a982870f96)) (q (w 0x115c0b240538102 0x13436f84f906e2 0x1dbc03e86330d86 0x1ee01187e1018a) (w 0x18ec03e8bc10edd 0x64011807b09fe 0x1e2404080530eaa 0x7c27c86df006a)))) (q (q (q (w 0x154c00387e101ae 0x26b438340358f66 0x1ff410284e30786 0x138c259816a80a7) (w 0x1ec25a8bca80f7 0x146c02186dc8127 0x49c1408365069e 0x3b4236808b074a)) (q (w 0x10dc40d842f0576 0x24c287844b0792 0x1fec3cd88430592 0x45427f869f1072) (w 0x138c3f0855300f6 0x20c40a780530eaa 0x1c00b8397006a 0x1ecc14387cb0ffa))) (q (q (w 0x2c1a03dc01f01ae 0x1ff403d84e314f6 0x1ee00b80351062 0x18e432a81390215) (w 0x3541c7408b80fa 0x11c42183730882 0x1c2426a805f140a 0x1e6c10b82590546)) (q (w 0x189c31a80e70282 0xa0403e863711aa 0x8c045827904fe 0x1fec41c80d70aa6) (w 0x11c0e18066808f 0x1f2c00f85f9013e 0x1dbc0118141050e 0x7fc39b842f0f12))))))) (q (q (q (q (q (q (w 0x1d5403d820703e6 0xd441884e300a6 0x1c3f087b3072e 0x1dd40b24035802e) (w 0x8c2c585951086 0x11e41886df09da 0x11a006c00d0495 0x18cc3618531077a)) (q (w 0x35c0738073023a 0x8c14387cb0f66 0x5c01a880d09da 0xeec21540478252) (w 0x11c404c868f02e2 0x342ca851f0c06 0xd440680070a62 0x210a006c129002e))) (q (q (w 0x1c242c587490c82 0x7c06b88310252 0xef441e855101ea 0x3427680230bf2) (w 0xd440680470f12 0x1cda006c0170f66 0xd4406800d0782 0x344628754801b)) (q (w 0x14e006804a808f 0xda02fc2f30e11 0x18cc3618531140a 0x1dbc3c4814111a6) (w 0x8140fb81ef1062 0x1f843d980d700a6 0x20342768023000e 0x343aa8017006a)))) (q (q (q (w 0x210a01bc0470e6e 0x20c42c58709084e 0x211445f80490bf2 0x35c00f87fd006e) (w 0xd440684ed0046 0x53c0068755002e 0x22fc08a4007800e 0x1d5400386df1062)) (q (w 0xd440687fd001a 0xdbc24e8854800f 0x392006c49b092a 0xb4432401780aa) (w 0x5c0af88fc806b 0x5e00381e51636 0x1a3c57a816f12a1 0xd201bc0070ffa))) (q (q (w 0xd60038037012e 0x25c0168275000d 0xafc0034037800e 0x12942c08baa808f) (w 0x108c23188270e6e 0x1d240238267076e 0x1a3c0b781111036 0xd43aa80f5006e)) (q (w 0x1c06b801f00aa 0xd636f84f90046 0xd601a869d000d 0xde00382430729) (w 0x129456b83e31019 0x21943b785030a46 0x1440b48121104e 0x4ec4bc805902f2))))) (q (q (q (q (w 0x1c06b801f006e 0x1e2436f80e30046 0x1a002c005006a 0x1ac1394047929a) (w 0x7c0238267080e 0x1b7c071802301ae 0x1c12180350f12 0x1a002c00501ea)) (q (w 0x8841d8404795ba 0x14e28b82670093 0x1be44134059800e 0x1ee011801f01ae) (w 0x1ec4c3849d0bc1 0x164002868f0196 0x35c01a878901ea 0xd6011801f0dbe))) (q (q (w 0x31c01a89051089 0x143fe868f15ea 0x219201ac00712d6 0x2542016c02d004e) (w 0x1663478af5018e 0x1ff40028035005a 0x1ff402c4005800e 0xdc016c007005a)) (q (w 0x219429085f8806b 0xb401a805112f2 0x2e3c003402d800e 0x203438a8788806b) (w 0x21c04a869d0e6e 0xde003824301ae 0x35c00f84ff0c76 0x254133405181c6)))) (q (q (q (w 0x1660038243005a 0x16402889c70229 0x8c0038243006a 0xb407a80051062) (w 0x1ff457a82fc806b 0x14601a868f018e 0x20f406b801f04c9 0x123c08a4059901a)) (q (w 0x1441881bd00b2 0xb41db8827046e 0x14602880350d1e 0x1e2202cc9050229) (w 0x8c035840700a2 0x1a3c063805901c6 0x20c43fe803515ea 0x3d400f8267000a))) (q (q (w 0x2e92028c0d7005a 0x27543b7407b818e 0x13fc31d81130286 0x1ea043c0d7003e) (w 0x209c043878900a2 0x38c0118267076e 0x31c02c802d01ea 0x1ff401a8af50d1e)) (q (w 0x1c02480051062 0x1a002c02d0a2e 0xad2002c00512d6 0x454418402d8592) (w 0x13ac44840358dbe 0x91402940499036 0x12bc12a4051800e 0x1d439b82031062)))))) (q (q (q (q (q (w 0x172c3d48755101a 0x18ec44c842500fa 0x8ac17687cb0cf2 0x1c1398275046e) (w 0xd40a08309039e 0x1dbc3c488450c3e 0x12bc01040598fc2 0xc2431a88ef0b9a)) (q (w 0x1dbc035803500fa 0x12aa010c1cf108a 0x138c05085f90a42 0xa5c2578831040e) (w 0xa43b78845000e 0x23bc01082670b9a 0x19cc176823704e2 0x211418481410c6a))) (q (q (w 0x1ac03e863b09fe 0xd43b78789039e 0x16400380d7003e 0x2112010c7e10c3e) (w 0x1f840f988310aba 0x86010876f039e 0x6ba02cc44104bd 0x20c41ea84490b8a)) (q (w 0xcac421875503fe 0xc9c3e582d905ae 0xbfc184876f050e 0x19cc42786c305da) (w 0x16e431a86370c66 0x8203dc5c1006a 0x21e2e082df03d2 0xbb45c882ad0cf1)))) (q (q (q (w 0xcb417f82d905ae 0x15743b7807100da 0x170401a85b91062 0x1e2400380870122) (w 0x35c035807b0362 0x112c1b08274810f 0x1274118820f020a 0xd43fe85cd062e)) (q (w 0x7cc196832b0b82 0x1c24578408b800e 0x22c3c486ab1036 0x18ec14387cb05be) (w 0xbb433887030cf2 0x7fc010408b8b72 0x2740d887888127 0x25600380d700d6))) (q (q (w 0x24c12e83bd0115 0x1cda045c5c105be 0x7a40fd878914ce 0x9d2049c0d70042) (w 0xcb40458231010e 0x19e431d8093000e 0x17042dc82df05da 0x1244134087901a)) (q (w 0x1d541fc86d1087e 0xcac03681f70f12 0x20342e0803501ae 0x1c2c39b82870f96) (w 0x21c17f83090ede 0x44a024c08b1062 0x21e04a80d70f52 0xf74024807b0129))))) (q (q (q (q (w 0x41c1ad4049800e 0x10f4224881b0eaa 0x254043878902ca 0x1f2c44c863b04ce) (w 0x210c2a5807b850e 0xef4133408b963e 0x19e404588310a96 0x22e024884505da)) (q (w 0x6e2049c0ed1035 0x59458f8843087a 0x152c13383bd1062 0xad40d380928133) (w 0x9d40f782150eaa 0x7c04380950f12 0xa1c3e5832b01ae 0x19b428b83270586))) (q (q (w 0x99c1de883100f6 0x1c2a58b1f1086 0x18cc361809880f7 0x211404582ff00f6) (w 0xbfc2d7407b8092 0x1c00f807b0c7e 0x21e024884505be 0x1e24073836712cd)) (q (w 0xb0c16b81f30eaa 0x7c193832b0a96 0x1f2c36f8831000e 0x172c371408b850e) (w 0x16ac31d832d0eaa 0xbfc176867917be 0xa1c3e582df0116 0x1b7c41888050ede)))) (q (q (q (w 0x1c0438049108a 0xee02488450076 0x86c22e80e10f95 0x175446c4049800e) (w 0x4d2043c06b000e 0x21c0d9808b81f2 0x13fc31d84e51036 0xcbc01a84e30242)) (q (w 0x8b2043c0d7003e 0x73c0d080d7145e 0x18ec272881b010e 0xd4271812109fe) (w 0x21e06b801f065e 0x5543b786870fc1 0x209c0e780870286 0x99441e408789c6))) (q (q (w 0x20340038237048a 0x7c197803509ce 0x209c0aa87e101ae 0x1dbc3f08a0709c6) (w 0x209c09d814302aa 0x1aac09a409389c6 0x13fc31d80870126 0x139401a81211036)) (q (w 0x35c00f832f09c6 0x21e01d87e0806b 0x13ac4068265104d 0x1b7c06b801f09e2) (w 0x1d5454387ca8127 0x24c40d80e901f2 0x3d441e850301c6 0x7c11b8087048a)))))))) (q (q (q (q (q (w 0x20c436f800701ae 0x212049c047006a 0x8541444085839e 0x1ac01f806f04ea) (w 0x227400387fb080e 0x1be00f80d7098e 0x209c1d2847504d9 0x206c27884eb101a)) (q (w 0x24c03781a501f2 0x1b7c280889b010a 0x7c06b80351062 0x44071803680df) (w 0xb4407f8a870012 0x1ff416f806f0f96 0x37c04285f7000e 0x20c436f84ff0c76))) (q (q (w 0x2606b801f006a 0x1c540b28415074d 0x13ac406881b00ea 0x1f840aa882709da) (w 0x1b0c44d863b0012 0x7c240850109fe 0x21404986df01ae 0x2606f80351062)) (q (w 0xe4c1c084390d25 0xe9412a81650086 0x18e4319889b0d86 0x203421d80750e2a) (w 0x14cc23784ed1036 0x3d4090845d0092 0x20e43fd80df0012 0x24c36f80d7003e)))) (q (q (q (w 0x2601a8831010a 0x7c41886df0bc1 0x2e440d403781ae 0xdc251882709d6) (w 0x21436f80d7003e 0x1f8201bc0351062 0x5343f040439026 0x206c406874915a6)) (q (w 0x86c22e84ed0f96 0x1c12b80f50242 0x20c404280930276 0x1ac13a4049806a) (w 0xc9c3e5823106a2 0x18ec037c007050e 0x35c00f804909fe 0x1d5401a88310dbe))) (q (q (w 0xc5402140498012 0x21404980490622 0xda021c0351062 0x2402188450c3e) (w 0x1b3c43180b6806f 0x1d24211838501ea 0x13b4275880d1036 0x1dbc0a184af104e)) (q (w 0x35c00f8037061e 0x20c404280930dbe 0x39c0218845006a 0x243aa82870f96) (w 0x168c2e181ae806f 0x112442786c309fe 0x210c31b86330c76 0xc9c345806f0586))))) (q (q (q (w 0x1b7c06b801f006e 0x1d5401a8831010a 0x2602188450012 0x24003805115b9) (w 0x24da01ac1550fc2 0x10e02380378a86 0x13b42758267000e 0xd60048035104e)) (q (w 0x11e49b854315b9 0x1c11b8245010d 0x139c4188085006a 0x1dba024c00704c2) (w 0x12943a488450e26 0xb0c24384770946 0x8ac3e580f907fa 0x12428b81e7042a))) (w 0x20c4413881b010a 0x7c27384ed09e2 0x177c0d0800701ae 0x24c0350012)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1094496220117393614),(1,11677450286),(2,133055806660759),(3,1982638),(4,133055873138719),(5,106390084357094681826557981),(6,36890519250715980055680301211941339150),(9,14362787926),(11,1089993166285938841),(12,123160269013145),(15,1982583),(16,1135040159487893660),(17,16242163745),(18,16309280983),(22,767559398716689967781463138326),(23,9335065930524633088160),(25,639039),(26,133055872491547),(27,1058463574002098347),(28,9335065933273479266464),(29,1089903548235513882),(30,5801323787306849228419328702095382),(32,963870386419859479),(33,1090000316802908335),(34,1135026962529476624),(35,129206979248303),(36,133055873933343),(37,16241655832),(38,16711630971),(39,343045836467974844396422439535624788901918),(41,133056611868783),(42,1089958531266961546),(43,15704932475),(44,103367622220589221632466969),(46,1008893188419747873),(47,1117028513515053145),(48,927828394320977935),(49,8389353535),(51,16242163832),(52,1117021364273741935),(54,12617769117),(56,968361891486474387),(60,1139544310683238557),(61,599201669141857207166947295258),(62,10551803340134145040398),(65,871585959133831127644051791904),(66,133047416791071),(68,16242163798),(69,133046745686039),(72,1089967327762595983),(77,136904164704409),(82,129205167054863),(83,1294399),(84,337597330061242716261031175833682178457650),(86,1135035762783256687),(88,516155),(89,5801462419665033234209012604674067),(93,19949416080169151672434694),(94,27203930368164196423786506),(96,12987084341976249335885),(103,9335151513211137122482),(105,510089935987698489744465985670),(107,1982527),(108,8043708259925788049435),(120,1094503916430278856),(121,2474728823654070882577911254343706),(122,16242262139),(123,9335038899579610456211),(125,136905708429527),(128,316941969865886791146456473629),(132,1135035761172635702),(135,3189297876003719341564240121718719029249826830),(137,10551816850933027127318),(139,123705729695894),(140,138553096355963),(141,11745411211),(142,10551816850933027094542),(143,74962034901242087692312619),(144,16242131067),(146,12618009843415447429145),(151,129205167054990),(152,711652309847171095),(153,15237447501882203758617),(159,9335065932174169153742),(162,12483715218),(163,118208171581587),(164,1917053),(167,16241868923),(168,119859250684024),(173,711652313672720417),(177,12322780866295170981919),(178,1585337444088872992),(179,9003105606939492958390),(186,986376289995858059),(190,5801326287067714111431706392387598),(191,1117021362931589240),(193,1302681),(194,123705661710351),(198,123159127793742),(199,122609439457433),(200,2454463734631503042114379602673689),(201,26297162157928485549760526),(202,10551893420373096783894),(204,1990871),(205,1135009372893569078),(206,7600761203479598972961),(207,8117414157133615890576),(209,136905708028057),(213,1139534413803233425),(214,711654513232846881),(215,12987084341976316444704),(221,1117015862554927120),(223,1135030262003933214),(228,12550643857),(245,14631493755),(246,1135043460169998426),(252,16711958703),(254,1121513967980052632),(256,16242270332),(261,1135043455203942416),(262,4421951567762772564336774188621838),(263,1622191),(270,1008926175781675104),(271,86441406191725022686732313),(273,1117005965943611470),(274,1135043458022514746),(275,1117021365079072888),(276,12323438473754987323423),(287,896305464738879200474060775435),(288,1378133375302656018),(295,9335160520410727620786),(298,1585337444088905760),(301,14362001441),(307,133056612122735),(315,12618009843414642122777),(317,19949416102687149809287174),(323,183),(325,1585337444088905816),(330,2393539759583294891717242340556822),(331,1135040161635336285),(332,711654513233231905),(333,708176664100139236426242064415),(335,1253409),(339,138554170359931),(340,93697654509696192677724182),(341,12618104419557713690646),(343,9298212957725321977899),(345,13892968583),(348,16711934146),(350,1753174),(357,1053944577050763280),(358,1053964920834449441),(361,316941969755089202875707080718),(368,9298276025712023183453),(369,16980074649),(372,11585104750433446281258),(373,16309379238),(374,11585104750433446215706),(375,9298167937122211668057),(381,9076852044239473598526),(384,16980074553),(385,1135035763991208032),(386,981886985562972214),(387,2596440616365724281638125322887193),(389,16309248159),(390,702645114417979425),(393,38690238463179048006156320),(396,1135030263882932320),(398,16712122552),(401,272361015070861788942319140878),(402,932333644156207256),(407,16980386015),(411,1630431716156751939),(414,999905782454804637),(416,1053965472737747040),(417,981886983818403975),(424,10551974489564368805902),(425,1094495670428688586),(426,767576928252007049775317983254),(427,1135009370880303128),(428,1135009371282956318),(430,128651182932074),(431,123159531077831),(433,932341340871843994),(436,100067236380735),(437,15771877406),(451,8264852999535111446559),(452,10589444530826289471519),(453,102265185591326),(454,138555109933185),(456,70730351783723065270190218),(460,74357941011906633402073300),(461,8929066392227318677638),(462,10588980587497104424986),(463,846786654278452288556441452559),(464,1504262753983479878),(465,1504245711217672206),(466,1504262753983479822),(467,1504262753983447054),(468,2040042),(469,1135043456143466526),(473,316941969865886777400950497302),(476,12987070831177367224352),(490,13872496542762679066649),(491,1117028509488783414),(492,1634867143177224206),(493,12322920496026970873870),(494,1433742),(495,316948317427429538154762461206),(497,274852008567090856346597449757),(498,139104864895082),(500,316941969902739733151723241489),(503,36876296263881447430504462),(505,16309379270),(509,102266796621887),(511,135255098573006),(512,999886538988011670),(513,36876702105761319039459390),(515,2596450522304369688620871469678606),(516,15101001881),(519,1053955572972249116),(523,1135009370343432208),(525,1053945679448490131),(527,2474746153001084556514479980462106),(528,292170776262191395368325005326),(529,2596450522304369846279847602012192),(530,10551803340134145040406),(531,2596450523211359417445542703644704),(532,765655371523285007),(536,2596450522304369688634067220054038),(538,113643565487816607464349721),(541,316948316947796188837672386582),(545,1825580289944514897476308764278790),(547,133606434980006),(549,1013430876867412128),(551,1135043461243691128),(552,12359755408787904864270),(553,100067236323391),(554,12617719953),(556,2040033),(558,14967038075),(559,7158178969946623688827),(560,123709622337689),(564,9150688561780017922200),(565,6957173540361199186782824117305369),(568,1058466322848465038),(571,599230684689589950431394742294),(572,16711876761),(573,1053965470590263392),(574,136905507037359),(575,2474746153303426691882579531448342),(576,15237587132714522099774),(577,2596450523211359444474287360557112),(578,15938563407515485061182),(580,302207133539606031787214812046776286314518),(582,15827837888383175770134),(583,16980074656),(588,96218677239943),(591,1135026963066347544),(595,128651518361697),(596,123315045737123898500644930),(598,12618469216075332902937),(603,974903),(604,128655343706179),(606,2028466291749516073564784185065478),(610,1855553421731102752),(614,299617157098822182934086615072),(615,11437373169657520111647),(616,134156727967954),(619,8080606260471344087182),(620,26296202859679909463449614),(623,26599578080272879938953242),(638,15348267597156779409470),(639,15790989454925808648254),(641,2596450522304369688620871469711382),(646,136901412487222),(649,10551947470165694996502),(651,16242262243),(652,9335065933273680724170),(654,999886538786676886),(663,133605831000230),(664,16510574799),(666,16309248207),(676,135805391126694),(682,138551015891115),(686,563003283694944285),(687,316949526648482647250689310752),(696,1053962169773678616),(697,9298275991627162722397),(716,136905708028088),(718,6937411064062484277705970576605191),(719,13826089131),(725,1843353),(728,16711876792),(729,16980582616),(739,9298086840441269624910),(740,9150404799260976144438),(762,827014676003959753419098865678),(771,1540295949585768470),(772,981886983952359454),(775,12349317265),(776,101167352111254),(777,291315936910127690783318195367273813950478),(778,1053944577587634200),(779,3547451),(783,138554706968699),(788,3514649),(789,3547417),(790,68009678195595015816872070),(793,3383583),(797,3514655),(798,2596450522304369823761299306692634),(801,3186787),(804,467978209264276959027949387790),(808,1094487969752801310),(809,1004388484850630684),(814,3186995),(818,2892087),(819,9150639005139001606187),(820,122607828672662),(823,3547447),(825,3416379),(830,1008919573678522415),(833,2028466291749516060052333485178886),(835,12550668445),(836,15168430265),(838,292170776262191395368325029902),(839,133050705985670),(842,1053922586415644778),(843,3383631),(846,102816082550923),(847,3514703),(851,788217355763310608),(852,122601586933790),(853,10551929453568162258970),(854,9297870667660967288857),(857,3514711),(862,8376952114625567170508783421218838),(869,113811198918815),(872,316941969755165780562046828561),(874,1004402778501988382),(876,1053959972763656298),(879,16241401953),(880,3416427),(885,309520677191744295699076333600),(887,1058470170803527855),(889,316949526353235657380768178207),(895,1427413770109361527243751217473391537794039839),(899,8302034753245873963161),(900,2023510),(901,12617752721),(902,1135024766056366199),(903,86447125326476844852764686),(904,1053945679448522926),(906,86441110967250403264217105),(920,8265105217604838694970),(932,1089994265327247447),(960,15705284797),(978,8302021228151058964634),(1026,16980385949),(1060,1013431976714764447),(1064,16712122584),(1065,1292603468309823520),(1067,1008893188151312417),(1069,86441775126610894857117713),(1073,3547423),(1076,103366442344601),(1078,123709890773149),(1079,128657491705979),(1082,136351656632407),(1083,136353804632183),(1085,8965991420966902775942),(1088,1053962173397459034),(1089,133605361377481),(1090,1053965471932342368),(1091,1843415),(1096,1818839),(1100,3514721),(1101,3481935),(1102,3449143),(1105,16510140487),(1112,10588980570453130428442),(1114,1053955574717079606),(1115,16509362215),(1120,1139534415615557826),(1122,1253521),(1123,12550643865),(1125,3383607),(1126,1117015867520983130),(1128,1053944579600900150),(1130,3449175),(1132,15101001873),(1133,3383639),(1134,1135043459901522039),(1135,2547999),(1137,963870386419589150),(1144,1117015867252465760),(1145,14315123807345938333762),(1148,129205167055008),(1153,1135035759562022942),(1154,139100771729562),(1162,932341340804694166),(1166,16510623951),(1169,139103322218690),(1170,133055068422323),(1174,139103322218574),(1178,2744607),(1181,1117015863494451230),(1182,16510402735),(1183,1117015865105063990),(1184,2393542236974530736983432948293646),(1186,13289054383),(1192,1058448728716075162),(1194,1135030266030686301),(1203,128655344132262),(1205,11745288327),(1210,14228775106),(1217,8080547705428576125083),(1221,3481963),(1236,123709622509762),(1243,15101231298),(1251,139100771664026),(1252,6715398548333900587023),(1255,86441406115155582617075737),(1261,16510427302),(1266,316948316947800696835144941590),(1267,102816552321087),(1274,10604068894),(1277,316941969755089202875707113494),(1282,2040030),(1284,123615100291544634567647238),(1285,299607786669183913019509448718),(1292,963870386017198219),(1295,100067236364351),(1297,12617969311018801094687),(1300,16711418009),(1303,1310873),(1307,1310777),(1309,10551929453568162258958),(1325,8191160601031942029459),(1327,15772115119),(1328,1089974476467519658),(1329,1990878),(1331,86441110967250403264249873),(1340,134156727763122),(1342,38689980096166526353399833),(1362,9298167905236373741599),(1366,16309076134),(1371,999919527357120666),(1372,16979853469),(1373,1139532215182966941),(1378,86441553801713007995387935),(1379,139098959618201),(1381,11745239175),(1382,2039968),(1384,16510632111),(1385,1058449279075868826),(1389,12349333649),(1390,1433770),(1400,16510623959),(1403,16980582584),(1415,7600896314770914394139),(1420,139100771729578),(1422,981886985562701887),(1423,2072825),(1424,873794546387083410),(1426,963853886832238615),(1427,873801694353678506),(1429,9298276041113441419442),(1436,12416573610),(1445,1761439),(1450,8191142586083341156487),(1453,138551015891110),(1456,1008906383766847551),(1460,8670969634721742692491),(1463,963870386016215063),(1464,128655344214191),(1467,12617834656),(1470,2040052),(1473,14228668561),(1480,1117015867252736089),(1483,12617769105),(1484,128656685785135),(1488,16309297359),(1490,123705729695886),(1495,135256239595559),(1504,1286297),(1505,15704998063),(1509,138550948659356),(1510,16980066479),(1513,117661570228358),(1517,1013430877135978650),(1519,139100704678063),(1525,1630427866859003951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2095307 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99c003840d0085 0x802021c0090092 0x13ac41380f30946 0x179c04280431036) (w 0x1244068267006a 0x139402340358012 0x12413380351062 0x11da004c009000e)) (q (w 0xd60d080d70116 0x1d2421e809b1085 0x20c4279881b086e 0x10e004878909d2) (w 0x10c2af804704cd 0x13cc00380d7003e 0x13d436f84ef0242 0x243c484e91062))) (q (q (w 0x73c0f1804a8087 0x1e2427488310086 0x8c456d40438012 0x1e2404682750093) (w 0x1c02187370012 0x10e2c5805e8013 0x7c2af843d00cd 0x1b7c004802301ae)) (q (w 0x14600485f88097 0x12e004804b0111 0x187c55b82451305 0x243fe854b0776) (w 0x48407a8383000e 0xbf4492800c80bf 0x4bc122898300d6 0x2401187fd029e)))) (q (q (q (w 0x1c07a81210dbe 0x12c02f880d050e 0x12e0f48362801b 0xeec2ca80f70245) (w 0xd8c41380210bf2 0xec09d814b122a 0x2401187fd05be 0x1dbc00386cb046e)) (q (w 0x1a741cd891480bf 0x19e0048007000a 0xec02f813b0095 0xacc11580670fc2) (w 0x1b2c04e823704ea 0x12e0048023000e 0x19bc15a80e30801 0x17e00480d7003e))) (q (q (w 0x1b7c004802304a9 0xf84092881a80cf 0x2da424a868f079a 0x19c24e84a3104e) (w 0x1d5400486b50d9e 0x19e006804b04ce 0x210c037c58b0639 0x19c02f82c30592)) (q (w 0x1d5410a854b108a 0x17e006804b04ce 0x1a3c0f48071006d 0x1c02f82710236) (w 0x17e006804b04ce 0x3b4033c59f0911 0x17e44488b910e12 0xec0a58827140a))))) (q (q (q (q (w 0x1c00f8271046e 0x1b7c27c80090046 0x1f2c02f876f0eaa 0x1c110804b050e) (w 0xec4b58b548077 0x1dba01dc009000e 0x152c0ae88450aba 0x4ec03d82371642)) (q (w 0x8c00387fd0076 0x99c2f386df0012 0x1f8201dc00d0096 0x12c133803b14be) (w 0x147401dc00d000e 0x99a025c009000a 0x91413a80310722 0x5bc59080910d1e))) (q (q (w 0x1ff434e804b02ee 0xc60068009000e 0x99c365823700f5 0x1b7c0048023000e) (w 0xc43f0800d0bce 0xa5c18483128097 0x2c842a58171108a 0x4ec025807b046e)) (q (w 0x1b7c01180070ffa 0x5c3b7800d0bce 0xc43f080090076 0x3f401081c680bf) (w 0x1c13980910a96 0x82038c009002e 0x91c02a81c70a96 0xec00b800700e2)))) (q (q (q (w 0x1c602f80310012 0x154413805b09ad 0x1b2c04e89150296 0x17c03882670096) (w 0x5c3b780310fc2 0x2400387fd0076 0x14c0064017801a 0x18cc262400d800e)) (q (w 0x1b7c00480230063 0x209c23880668077 0x4bc29287e102aa 0x474035827504e6) (w 0x1f2c07c803b0d56 0x7c2cb80430e12 0x24011800701ae 0x3400b87890dbe))) (q (q (w 0x206c0048890801b 0x3600680508077 0x8c02180350e11 0x5c3c484f90012) (w 0x36028800d0276 0xda00bca5f000d 0xcb459c8023877a 0x20c401d840d03fe)) (q (w 0xc5a01ac007001a 0xd601a80170a96 0x5c2a580210655 0xf240cf4017806a) (w 0x21b44db850f080a 0x3441880090ffa 0x5c0ff8017006a 0x71a00bc00d1062)))))) (q (q (q (q (q (w 0x244128800502de 0x2413a82710236 0x3441881f3002e 0x160038221000e) (w 0x83a010c221000d 0x1d5422082ab0696 0x7c0fc85ab1086 0x5c28b800d1062)) (q (w 0x23543e5878901f2 0x9d4035870f0c6e 0xec14380070042 0x2542002c009000a) (w 0x75c38a400784fa 0x362c184268013 0x1200bcba10009 0x111c002401f94c6))) (q (q (w 0x57c0ae80108043 0x17fc58f8756806b 0xee2fe8759006f 0x26dc4ba835f041d) (w 0xbd40cc80cf0aee 0x2ab2021c311164e 0x10c482887b0056 0xc44593824304de)) (q (w 0xc44193823104ea 0x1c9403a87be8057 0x1ce403a880e8087 0xc9c118852e8097) (w 0xac19f83390622 0xcfc19d86ee80a3 0x146028800480a7 0x9da01dc03b0ea1)))) (q (q (q (w 0x108c05440558d66 0x17e27a801e80b7 0x17c3bb89c905a5 0x1724028872503c6) (w 0x1efc01987430026 0x2c7c14387cd0bfe 0x19e14387bf0782 0x1efc03380170f89)) (q (w 0x17c0204017850e 0x5e14387bf002e 0x17d4033c3f30009 0xe9c1a5801f0daa) (w 0x24fc0b286c30d2e 0x17240d081f30f8a 0x154c1cb8b1f0026 0x144143879f00ee))) (q (q (w 0x592038c1cf002e 0xcbc28c407b8bfe 0x12f43e1807b0f8a 0xd343e3879106de) (w 0x7a042c3cd069e 0x2141d24087865e 0x18e4319889b0d86 0x1ddc38a89411416)) (q (w 0x73c0388a1f0082 0x1f3400985c910ee 0x1dc2a98743163e 0x5c02882870f3e) (w 0xc4414387250656 0x1ddc018819480e3 0x7c43e2893f0082 0x1c424781cf040e))))) (q (q (q (q (w 0x4c2e4879f002e 0x5e58f8051050e 0xaac1a585490a59 0x9f4158866d0d66) (w 0x8c4018c54b0e22 0x287c18883270586 0x7c45c88041050e 0x21dc0288013040e)) (q (w 0x1c600b8287163e 0xf2c1a5854913b5 0xcc5b0839713ca 0xb0c11880310bc6) (w 0xc44009854b064e 0x5c143887700a2 0x2c7c5c88071039e 0x3d418585708063))) (q (q (w 0x152c3a985510abe 0x1d443a0831f006e 0x2e44018804101da 0x2c7c43b80510026) (w 0x21c0e78017050e 0xb8c188832b002f 0xde58f811e8063 0x1462538459105d)) (q (w 0xbe197802f0071 0xcbc1de813f0071 0x21c41740718966 0x199c2fd82af094e) (w 0x1e1a028c25700a2 0x8140f987530322 0xbc13e813b0eda 0x2c644e3835d100a)))) (q (q (q (w 0x178c2ee85c10062 0x20bc3fc82870f92 0x116441f4085894e 0x14404288410bf6) (w 0x146253882f046e 0xdc3ed85fd055d 0xde028823d04ae 0x2e9450c80270145)) (q (w 0x48a013c287022e 0x9c1a1862d018e 0x17ec3ff4027850e 0x88c40840859006) (w 0x22e043854c8113 0xdc566848f0719 0x21c112408b8116 0x14411e803708b2))) (q (q (w 0x1d642fd8756810f 0x24e1c682050123 0x18dc44e83010561 0x271c13e813b0226) (w 0x73c2f185dd1632 0x8dc04580870a9a 0x1f3c5788030810f 0x11643e683d70bf6)) (q (w 0x17f42864095850e 0x1ee404a87c5127e 0x6645304095850e 0x3e4009854d0622) (w 0x14411e8095010e 0x1d1204cc287046e 0x39c04c8037040a 0x8f40458095010e))))))) (q (q (q (q (q (q (w 0x221c018408780a2 0x7cc22c87790756 0x21c028823d0116 0x21e0cc800480a3) (w 0xdc1c6808b8062 0x20ba01bc3a900a2 0x17f43e74051894e 0xea04ac2870f8a)) (q (w 0x3e4076893b10d2 0x1f3204cc287127e 0xa4a04fc7cf0bf6 0x28614382910836) (w 0xaac288834b0a55 0x19b44c586b30a76 0x3b411882b10cd6 0x176c0f7803b1722))) (q (q (w 0x24fc2f185df0bba 0x28e14380130586 0xb5c192807912e9 0x24ec26c8081031a) (w 0xc4147800f0146 0x24fc05081990026 0xdc12b8287163e 0xb0c19581cf04fa)) (q (w 0x28203cc051064e 0x95c03c832f14c6 0x1cc346809e80f3 0x17741d5820b0126) (w 0x81c0f981cf050e 0xb641c6409388b2 0xcac19382c30126 0x43a03cc07904fa)))) (q (q (q (w 0xa1c04f40938532 0x2862598bda813f 0x6141de83db0efd 0x1e0c17486771136) (w 0x177c2ed87870ef2 0x32408b82ff04fa 0x33406880a1006e 0xa1c03c8311051e)) (q (w 0x226c1ed40a38a9a 0x18e43ef87d90faa 0x26a414c8093041a 0x23042bb840b08b6) (w 0x178c2ef85db136e 0xf241e183bd006e 0x284061800f05fe 0x33406481170146))) (q (q (w 0xa4414780d1062a 0x1e42a682870622 0x3240668117030a 0xa1c2a68311051e) (w 0x17fc3f1400f80f2 0x17f43f240a18fb6 0x2fac0b340a38fb6 0xc441438a630ba6)) (q (w 0x28417486771316 0x176c1888b1f0522 0x153417f827d050e 0xdc03c800f00a2) (w 0x1dcc2fe876a801f 0x2a61de87e880f3 0x184a055c92d0a99 0xd2c2ca80130882))))) (q (q (q (q (w 0x14ec288852b0a52 0xc8c31a82150dc2 0x8143a580e7023a 0x177c2ee85db039e) (w 0x1dfc14387bf0bc6 0x1f5432485d8815f 0x118423480d90262 0xe403880130062)) (q (w 0x1843bf80af005e 0x2c7c40780a90bb6 0xf241e182870f7e 0x11840134061865e) (w 0xbc01c80710062 0xf2403081f3100a 0xdc12b83bd1016 0x153405580a9065e))) (q (q (w 0xc8c45b8940804f 0x215c00980411722 0x17dc00c84f10076 0x17740dd8073003e) (w 0xdc12b85e30bbe 0x2c7c49d818d050e 0x6341e080270a9a 0x17fc3ff402f804e)) (q (w 0x17c01740398fea 0xc2013c027031a 0x163c002402f8332 0x24ec5cb81ba80c3) (w 0x24a038c08100ee 0x24ec00c84291706 0xc2c1a98497049e 0x178c1b78379119a)))) (q (q (q (w 0x163c58f803904ae 0x1242964073805e 0x1dc1a5893b0376 0x1cc1f783a10102) (w 0x185c34f82ed0276 0x14ec37386e510c6 0xc542e985630a22 0xdc2ef85db0f02)) (q (w 0x163c0288027001e 0x2c7c017824d0142 0x14f2017c2570a9a 0x1262ef85db07b2) (w 0x4c04c81cf0645 0x220c10a823116ee 0x93c49d834913b6 0x1241bc88cd0616))) (q (q (w 0xdc14385df00e2 0xe40288027001e 0x3e2a68b1f0b1e 0x1400782ff005d) (w 0x3c1978a62801f 0x5f2007c0050a9a 0x139400984e30712 0x13a41d58081050e)) (q (w 0x116419784e70112 0xeac3508228804f 0x139c197808909d2 0x177433782a8805f) (w 0xcbc04f802f0bc6 0x139402085f7175e 0x9c00784e9050e 0x9e00f800508b2)))))) (q (q (q (q (q (w 0x12017c3cd0919 0x152c007403781e2 0xe61028706801f 0x200a013c5ab004d) (w 0x6fa024c7f50bfa 0xb642d8405183de 0x16a42d3859880e3 0x9c58f804900e2)) (q (w 0x3c1c6407196fa 0x12007c02700e2 0xc2c002402794f2 0xc9c0458bde80e3) (w 0x1ce2f1800f0006 0xa03bc8871649 0xc442f1800f1786 0x298a039c54b00e6))) (q (q (w 0x1cc1c680050a12 0x5543d281ec8117 0xbfc11b82ed0276 0xcb41958bcb1672) (w 0xc1c680850bb6 0x1cc11285e3001e 0x22e31a86730116 0x2dc459c844b0045)) (q (w 0x7cc1968bcb10da 0xe34042808b0756 0x178c007800300e6 0x22e47c854c8047) (w 0xc039838d03e6 0x22a049c5e3001e 0x178c007800300e6 0x34c00382b68117)))) (q (q (q (w 0x4bc12282150052 0x17742a68b5b077a 0x1dc31b889d010a 0xc2d580930756) (w 0x81c04f85e3001e 0x1cc1c680230116 0x1cc1de838c800f 0xeac03b87148047)) (q (w 0x23640e781f30416 0xe342d5809f065a 0x8c04480070bc6 0x3740cb402980e6) (w 0x2f2c008803510da 0x2144db81f3012e 0x46c032827516b6 0xc01483c90462))) (q (q (w 0x1cc1c685e3001e 0xeac03b80088023 0x2241e4820b0022 0x16ac04880070046) (w 0x178c039809f071a 0x28a42048050800f 0x2600382db00e6 0x1a008cacd000d)) (q (w 0x11640df81c1140a 0x3c00182730022 0x8e00380730bc6 0x227415a82c30639) (w 0xec073811d0c6e 0x17740e7858b0346 0x9c410a8023000e 0x3c001827300d6))))) (q (q (q (q (w 0x1cc02480950bc6 0x1c22c8007159a 0x8c03985548047 0x3e2f1800f0006) (w 0x116402482d903f9 0x24014c00700e6 0x22c421240098342 0xbfc00780a30282)) (q (w 0x7dc07c832700f2 0x73c04a81bf05b2 0x2400884590052 0x8dc00380730bb6) (w 0x3ec14380130046 0x1e00280070b12 0x218c46d839f1475 0x2607c86cf0d86))) (q (q (w 0x3e3a985b50eb1 0x1f92008c18b0179 0x8e0588b1d00c6 0xda014c6510009) (w 0xd627384e50786 0xd601a832f0a99 0xee00388530e29 0x12024c5630009)) (q (w 0x145400240518aca 0x1ce43d800480cb 0x6ba03bc00702c9 0x1c12a4079800e) (w 0x226003828a810b 0x101a045c28d0009 0x1c4f24091800e 0x25600384228127)))) (q (q (q (w 0x10c204cc0070da1 0x1c4fd409f800e 0x28e00386f28143 0x1202054c0070dfd) (w 0x1c24140ab800e 0x2de0038484815f 0x13fa05cc00709f9 0x1c28140bd800e)) (q (w 0x30e0038a7c817f 0x157a062c3990009 0x2cac00240c7800e 0x32e00386bc8193) (w 0x402066c47d0009 0x1c1d940cf800e 0x356003843a81a3 0xc1a041c0070105))) (q (q (w 0x134400240d7800e 0x37600383de81b3 0x1206fc00707d1 0x1c31e40018002) (w 0x396175800481c3 0x12074c5350009 0x1c0064025804a 0x30600380c0801b)) (q (w 0x16a002c02b0009 0xd42874007800e 0x1f0c03187ce8057 0x1f542a787de80b7) (w 0x17c42a8800281d7 0xc03187aa81df 0x6ac39240638f6e 0x3ce01887ce81e3)))))))) (q (q (q (q (q (q (q (w 0x3d631986c300ed 0x1f1207bc21f087e 0x2aec460875f03be 0x2ae43af40fb8f7a) (w 0x1c9207ec1cf03be 0x13043af81dd078a 0x1d0c07d80fd0f8a 0x3f616b8ada81f7)) (q (w 0x1c940f089230f89 0x3fe07d87bd01fa 0x7540e980f10f89 0x3fc3bb40f18f7a) (w 0x1d7a07fc0fb01e2 0x73c07d80ff158e 0x3fe18a845481f7 0x1d7c07880fd0eed))) (q (q (w 0xf243e240f181fe 0x3c43a1875f03be 0x3c40e78ab881e3 0x1f14230802a81e3) (w 0x1ddc0eb81db0e86 0x1c9407d81cf0f7a 0xc54036402b81e2 0xcbc01c402b8056)) (q (w 0x7740f087430f8a 0x3c4392802b0ebe 0x142015c7bd01f6 0x3942a6403984fa) (w 0xcb401580518462 0x1294207402b839e 0x33c3bc406d9102 0x1d843ec87db0e62)))) (q (q (q (w 0xc2067c2a10026 0x6b43c240f19696 0x1db40f0873481f7 0xe62b5803881fb) (w 0x16a033c34b00cd 0x11c442405b863e 0x221421e806881ff 0x41617088328203)) (q (w 0xe72083c0ef13e9 0x211a085c51302aa 0x9f4024410d85de 0x8541a58523052a) (w 0xb6076802c8093 0x43e0f48b710659 0x15343fa80051785 0x3a60748884800b))) (q (q (w 0x446417800501dd 0x153208ac0610a59 0x14cc00f80250062 0x2e43708336822f) (w 0x13ec20f411b8a66 0x3e40aa810b08fe 0x1dec3f987ef0fd6 0x13d448e853109e2)) (q (w 0x17dc08d854f0fce 0x12e419a83330662 0x1f4425b80b10a66 0x1faa058c01f022e) (w 0x2002085c587004a 0x1d1c21f83b90a96 0x1ac3e8812f031e 0xcd41988193158a))))) (q (q (q (q (w 0x13b43f780b10fee 0x236c36186b510c6 0x1fac08580f90c0e 0xf04394411789e2) (w 0xe8a08bc11703b6 0xcc403a885b126a 0x150c344411b8666 0x46c394860f15ba)) (q (w 0x2c43fb8bc10e8e 0x2b4208dc1170fce 0x17dc08fcadd0a86 0x46e08d87f28243) (w 0x218c212812f0fa1 0x64c303806b0d6a 0x48e19a833101f2 0x12940a183e301c1))) (q (q (w 0x1fac275845d0fde 0x46c3b181d50246 0xc8405887f7066a 0x1fcc08b87e70216) (w 0x58c228874681c3 0x3843d180190102 0xcc43f981170fce 0x11c3d140818666)) (q (w 0x1fbc2db80a90aa6 0x138c3f388010fd6 0x204273832f09ca 0xcd419983310216) (w 0x20619080b10fee 0x7a054c2d90639 0x17c3bd40818102 0x19403083ff0102)))) (q (q (q (w 0x1dec5a580b10fee 0xa1c3dd40818102 0xc441a40818102 0x18401a85f88163) (w 0x38601284f680c3 0x9ea085c1d91069 0x28ec15b84cf007e 0x204431866f0d56)) (q (w 0x153416e8af6822f 0x33601a8019019a 0xdb415c834508c9 0x20d208dc5f710a2) (w 0x48e2db849f01ae 0x18406680250235 0x236c45182aa819b 0x3e411085f70d86))) (q (q (w 0x49e03280c88237 0x4c642383550191 0x149c336834b00a9 0xa9c03280cd0262) (w 0x179400f85f701da 0x18441a4055903e 0x212202ac02500aa 0x1ab40ef88351352)) (q (w 0xcf2098c8030ee6 0x11209ac1191006 0x7640eb88350792 0x409881350f1a) (w 0x138c085878c8003 0xf2439d410b89de 0x1e340ec81d7106a 0x42e085801e826f)))))) (q (q (q (q (q (w 0x77426483bf0089 0x4dc09a87730262 0xcf43b940018002 0x200c030883503be) (w 0x17ac08580550232 0x1e340308122808b 0x154000881f008a 0x179c2f5810b1056)) (q (w 0x15a000c1290bca 0xad413e821501ca 0x11644e85850562 0x1264069807305f9) (w 0x1a74029824503e2 0xce019839713ce 0x29c0388bcd0045 0xcc2a64023850e))) (q (q (w 0xa1c053802301e2 0x1c402d80628047 0xce05382870046 0xda42298087002d) (w 0xcc143802307f6 0x13ac0238018802f 0x8e27184ed110a 0x2f418c854b08f5)) (q (w 0x23c40118a670c76 0x1dac39980cd0282 0x13b440487850fb6 0x138c277805d09d6) (w 0x10f403d4023802e 0x1a5c43186c30536 0x104c05e40338d42 0x402029c017074e)))) (q (q (q (w 0x15627184ed0a96 0x154029854b02fd 0x37c04c80330ae6 0xa6c02581410c76) (w 0x1f8c3c587710e72 0x17427582bd09da 0x5c01184e309de 0x19c4a288d08067)) (q (w 0x218c51d83a70696 0x1dc36186970d9e 0xb2a025c5e7087a 0x12c03a84170a96) (w 0x13b4014404b8716 0x19a43af405389de 0x1f402380ea80ab 0x1d438a80e300aa))) (q (q (w 0x138c00c84eb09da 0xa1c3924055802e 0x34029800900aa 0x1dc36788630096) (w 0x138c00c84ef00ba 0xcc2c18023087a 0x3600b84eb057a 0x3e4019c2870f7d)) (q (w 0x2c3c407843d0142 0x13b4237800d0d52 0x13bc02e84eb057a 0x3600b802309c6) (w 0xce43186ab0065 0x1b3c0428b1f0b8d 0x11bc3548b0f0066 0x17427582bd09da))))) (q (q (q (q (w 0x3401184e309de 0x1dc21b809a8067 0x3427184ef00ba 0xa1c02140238046) (w 0x1c7c0a0807d0d56 0x1842021c7270e42 0x38c3dc804b85aa 0x1d438a8a3b00fa)) (q (w 0xa40554053802e 0x13bc276828711c6 0x64029801709d6 0x10c3618033009a) (w 0x3401186cf10c6 0x13ac15e84e300ba 0x1d7a026c4ed09de 0x1c5451d80e30096))) (q (q (w 0x10c026865300ea 0xcc01186cf10c6 0x13b42378019001a 0x13bc02e84eb057a) (w 0x1da006c01709c6 0x29451d4023887e 0xac446f81128067 0x5c0504043802e)) (q (w 0x13600b81128097 0xac2029c0170239 0x5c15a4055802e 0x17600b82b680b7) (w 0x273a031c0170121 0x5c04a4071802e 0x1d600b86ea80e7 0x2aa03ec017013d)))) (q (q (q (w 0x5c0574085802e 0x25600b80b68123 0x2f204cc0170171 0x204479409b802e) (w 0x28600b80be813f 0x2822001c0170005 0x5c06340a58102 0x2ae00b8940814f)) (q (w 0x110a057c0810951 0x5c06840b78102 0x20604080ba8173 0x100a05dc01701ad) (w 0x5c05940bd802e 0x13e00b804e8167 0xbea01ec0170079 0x5c00340bf802e))) (q (q (w 0xee00b803a800f 0xb2024c0170091 0x5c08b402d802e 0x5e00b8044818f) (w 0x1f2022c27d00a9 0xe1a01cc0910072 0xea03ec0fb0342 0x160c02c403b83b6)) (q (w 0xb62c1802c80b3 0x1332048c58b0151 0x76407b40a98b06 0x34e2fb8ad081a3) (w 0x21206bc39701fd 0x207c3e7870d0012 0x3443ac40df8d86 0x34641a80030032))))))) (q (q (q (q (q (q (w 0x1dc363801701bd 0x37e40f87cf01f2 0x2f04552811b00ed 0x38e40f87cf106a) (w 0x1d640ec82c901bd 0x2044277878d01c6 0x2374423883509da 0x138c2758091021a)) (q (w 0x207c06882870f9e 0x13ac27688110f1a 0x8a048c4ef09c6 0x34604286c303b2) (w 0x2da06fc37d047d 0xfc09680b3002a 0x2ce44c8076802b 0x39c0ec80550cda))) (q (q (w 0x2ce0ec80b2816f 0x36c310865d0481 0x76409580b507ea 0x6c04040b5853a) (w 0x18cc026835102a6 0x16c14e80b50c4a 0x2cc37d866d07aa 0x11240ec80e7016e)) (q (w 0xc02387528037 0x128c05e85530a9e 0x1d643a7849f0026 0x165408f404d8eae) (w 0x154c2a780030ea6 0x26c44c80888167 0x1d5c2c2804d0166 0x1d3c251849f0056)))) (q (q (q (w 0x25c0ad404d8eb2 0x27439640899596 0x23413a4097811a 0x78c04b8274811b) (w 0x51c5e940978442 0x9d404486a7041e 0x2341868097072e 0x2260f181290442)) (q (w 0x88413a808f0051 0x4a427c808910ae 0xc54028408983b2 0x672028c70b0c1e) (w 0x154c09480510782 0x1cb2028c0890006 0x154c083805100be 0x78c0ec80890006))) (q (q (w 0xb24073804280a3 0x1d5c0ec878a8087 0x2260e4835880bf 0x19f2046c2630005) (w 0x5d407e408f80a2 0x1d4a04bc1cf0d0e 0x77c34a81c70206 0x1db4277809702ee)) (q (w 0xc40458687054e 0x22e02b8087039e 0xb340a2817114b5 0x15c0e7808b10de) (w 0x1cd446287528117 0x1e1c0ed81d9012f 0x85408a408b8116 0x1f2407682c300b6))))) (q (q (q (q (w 0xa1c36c80950cde 0x1acc13b834b0c1e 0xa7c3a980510136 0x1b643e4808b04b6) (w 0x1d4a02dc087050e 0x1cd40e781e3145e 0x77c04b405b80b6 0x16e02d876d03c2)) (q (w 0x20fa045c031054d 0x1db204ac43d08f2 0x3e441280b9118e 0xa1c3e480871032) (w 0x12a04bc1830f0e 0x25c3ef809d82aa 0x21c40c80f900b6 0x60c3c382870f92))) (q (q (w 0x10dc04a4097904a 0x2560438819012e 0x1db2045c08b10dd 0x12a04bc4af1782) (w 0x21c40c80f900b6 0x60c3c382870f92 0x1f7c5e0876d0282 0x21c04b88410062)) (q (w 0x20fa025c1830f0e 0x12c21b843d0b66 0x21c40c80971082 0xec46287348097) (w 0x206407c84ed1016 0x1e1c14387c9010e 0x7c02580950306 0x12e03f80a48077)))) (q (q (q (w 0x15ac3378045004d 0x9e03c80a90d9e 0xb2022c1eb0115 0x1b410a80790cca) (w 0x1b6018810f12ce 0x15203fc0ed0125 0x226403d40878cde 0x15c13e80550cda)) (q (w 0x2e4203dc4490592 0x22e0308025019a 0xa049c1950005 0x20ca04ac21f14be) (w 0xd1c062409780be 0x942fb8065006e 0x29a01bc4ef09ea 0xa1c00988750116))) (q (q (w 0x21c35a40a5804a 0x1aac13b82e7010f 0x5c29386370696 0xb2407685f700ca) (w 0x19bc06580548153 0x149a059c6fd0dea 0x9dc1a580b580ca 0x1b0c01140b78bee)) (q (w 0x29418280b711b6 0x8e01282870026 0x8e011886f0149 0x861a582150041) (w 0x33c3bc81870035 0xf3409940a58f72 0x9e03c80270d86 0x1b0c03c83e50209)))))) (q (q (q (q (q (w 0x20a429985130c66 0x194069800280f3 0x1e2c27a880f0aa6 0x1f343f180ed00f2) (w 0x1dda03cc0250026 0x3163e187b9013a 0x2741b540cb8592 0x2d2067c0cb014a)) (q (w 0x34e1a580b58bee 0x10406787830186 0x33e01280130116 0x154c023c0470005) (w 0x38e01287bf01b7 0x4c073c0d300fd 0x33c27a80e3004a 0x4c43a808b00f2))) (q (q (w 0x1e60118025050e 0x137c067c34b1279 0x20fc3c580ef02aa 0x17dc41487cd0fc6) (w 0x41a075c0250026 0x1fc04e834b127a 0x32c06285f7014a 0x3ba03fc0250026)) (q (w 0x1e0c41280c3019e 0x17dc02080eb00fe 0xa1c00988750116 0x1fe03c8023004a) (w 0x9c03684a30159 0x22d400180ed0592 0x13d444080691732 0x22c011807900fe)))) (q (q (q (w 0x94143801310ea 0x6e00d878c8047 0x211a034c031009d 0x1b641480750062) (w 0x4c03a80e701e5 0x21c13b4079804a 0x2d4064834b04fa 0xb2407685f700ca)) (q (w 0x1e43e1803100ff 0x4c43a802300da 0x1e6012808b050e 0x21e4aa81e90d0d) (w 0x3b416480270062 0x2ec03a806901e6 0x4c43a802300da 0x1a6012808b050e))) (q (q (w 0xc40688087009d 0x3b41648027008a 0x1b403c80690f86 0xa1c00988750116) (w 0x2722027c023004a 0xc3c0e4813b15a6 0x218c3af807100a6 0x1043bb86cf0172)) (q (w 0x38c07984f50772 0x9414380130116 0x22c073804f0046 0x94143801310ea) (w 0x1b60a480f280d3 0x1c60188149108d 0xc405684f50035 0xb2401384a3094a))))) (q (q (q (q (w 0x1a403680ed00e2 0xa1c00988750116 0x13c01182df004a 0x4c43a807e8037) (w 0xc414387c31052 0x6c018854d004a 0xe200dc0250046 0x8e2fb809b005e)) (q (w 0x16dc23580d300b1 0xbe41083410b7e 0x19bc016821501c9 0x2d41a580590d6a) (w 0x4443e280250026 0xb24076802f0046 0x20cc01280130f8a 0x4c43a808b0036))) (q (q (w 0x2ba00dc025050e 0x1cc03180a10096 0x1f1c3c880910336 0x35423786d50f72) (w 0x9400984ed0f7e 0x6c27780410a96 0xa1c012801310ea 0x2344053402d8116)) (q (w 0x4c43a808b005a 0x242016c287004a 0x1e2c06885b90a96 0x12b2017c7e309de) (w 0x8c05480b508d6 0x13bc1b585c10592 0x1ad431580148073 0x9dc26f80ab0016)))) (q (q (q (w 0x5c1a586370d8e 0x1e4c2dc82c9016a 0xe404883590b72 0x22c01782c90046) (w 0x104237801310ea 0xa1c012801b09de 0x3443c5400b805a 0x1ec011401582fe)) (q (w 0xb400580150592 0x10400988750116 0xa1c012801b09de 0x942fb83fe8017) (w 0x5600d84ed00ca 0x29c00a80310211 0x9400988750116 0xc200ac00b050e))) (q (q (w 0x9da016c00b004a 0x227446a805d0042 0x203c04a827d0c6e 0x17dc016807f024e) (w 0x104276801310ea 0xa1c012801b09de 0x13bc1b580150016 0xc422740218036)) (q (w 0xb6009887501a2 0x49421a83f50021 0x18a435986f50256 0x15401f866d1196) (w 0x15c13e80430842 0xb41648023004e 0x11bc00988750116 0x9400d84ef0082))))))))) (q (q (q (q (q (q (w 0x5400582df050e 0xc448140118042 0x443c582c90046 0x22c00580150042) (w 0x13bc020801310ea 0x2e14380250036 0x30c06985f7017d 0x13bc00584ed0052)) (q (w 0xa1c00988750036 0xf34024400b804a 0x17dc05a80d901ca 0x1f6c05984350ad6) (w 0xb2401184ef0f0a 0xcc04940119066 0x5e1648016802b 0x13b440480150021))) (q (q (w 0x5c31b84ef0f0a 0x4641982c90046 0xc008845f08f5 0xf451d819500d6) (w 0x1fd401180170c6e 0x13bc3c284ed1012 0x3a2008c8330592 0x1f14404801101b6)) (q (w 0x13b427780410016 0x4c43a808b0036 0x9da005c025050e 0x54404d86b300ce) (w 0x73c43a87710d0e 0x9414380130056 0x4600581df00a2 0x1bd421a856b006d)))) (q (q (q (w 0x5e30480b711b6 0x42db86870ca5 0x77c143802b039e 0x5c018800b03b2) (w 0x22c00882c90046 0x4c01580ed10ea 0x7640288025050e 0x2ae404440018016)) (q (w 0x215c04b82c90046 0x22c23784ef0ca6 0xac07681cf10ea 0x14401282870026) (w 0x4600581df03b2 0x1a0c04f864301bd 0x3042ce834d079e 0x1f8c1bc8277024a))) (q (q (w 0x1a7c35988990dc2 0x26c04c8687101e 0x1e74113877109ea 0x22c02f88291076) (w 0x4c01581cf10ea 0x77c0288025050e 0x2c008800100b6 0xb240228022802f)) (q (w 0x1440088001002e 0xac07688750116 0x9414380130016 0x8742db80b08003) (w 0x2d2008c821004a 0xa00bc0e1075e 0x13d4047880901ae 0x22c0088023002e))))) (q (q (q (q (w 0x9400980ed10ea 0xac00088330592 0x11a001c2870016 0x72418c8023011e) (w 0x13bc03e88571572 0x21d4045800309da 0x9400980ed039e 0xac00088330592)) (q (w 0xc0a001c2870016 0x44401182cd0062 0x441982c90006 0x21d4005802b01da) (w 0x22c01282870026 0x2ae439e4001806a 0x18427b4003894a 0x1d2005c397004a))) (q (q (w 0x13a43a8804d01b6 0x160c045874f0016 0xa1c012874d0eae 0xe5c000854b0eb2) (w 0x29c00480768017 0xa1c3a187570b06 0x3d400a40098e7e 0xa1c3a1800906ae)) (q (w 0x1a2430740098e7e 0x24032807d10ae 0x138c27787510082 0x943a6808b0016) (w 0x26000854b050e 0x1d14063812f0119 0x144c155806b003a 0x1b0c43188db00a6)))) (q (q (q (w 0x2e1dc80750d9e 0x2c008c3c110ad 0x1d443a7873f0082 0x1d2c27384ed09ea) (w 0x1d0c2a587590012 0x1d5c2c1808b050e 0x2601280010e9a 0x138c005c0a70ea1)) (q (w 0x7fc00340158e9e 0x1cf404084730d0e 0x54c00e82c71446 0x8c3a286b30286) (w 0x26c05080630146 0x160c04585bb01ba 0x243a9874d0eae 0x2dbc0d080010e86))) (q (q (w 0x1852003c025050e 0x52007c00f0062 0x1d5c2c1808b000e 0x4004800f0e9a) (w 0x13a40054007804a 0x160c04580070e7e 0x24007874d0eae 0x1d12003c0250002)) (q (w 0x1d440208031013a 0x13d439f808b09ce 0x17dc298874f004a 0x1d4c003854f0e96) (w 0x1e00082870012 0x2400381490eb1 0x28dc01140078002 0x1d343ab85830116)))))) (q (q (q (w 0x4004800f0e86 0xa1c5b78007039e 0x139c008400b804a 0x684005854f0e96) (w 0x1c00080090ea6 0x153c00180bc8017 0x1d443a5874f009a 0x1cfc27484f509de)) (q (w 0x3c00381cf0016 0x1d5c0048753050e 0x22c01280010e9a 0xe5e08001819a) (w 0x17dc1ee83b51279 0x1e07080010032 0x1a004c2db00dd 0x62003c0010306))) (q (q (w 0x32005c0010242 0x360038001118a 0x20c36180bf0109 0x2c048803b0b6a) (w 0xc2fb800d0062 0x21d400384ed0002 0xe14380250026 0x64001800b0009)) (w 0xa7c00080090002 0xf80350002 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h84 h86 h90 h95 h96 h115 h120 h125
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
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
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u88 := (R u120 (R u96 (R u84 Z1226 84) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u116 := (R u120 (R u115 (R u84 Z2680 84) 115) 120)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u119 := (R u127 (R u120 (R u115 Z2837 115) 120) 127)
  have u118 := (R (R u120 (R (R (R Z2907 u88 88) u116 116) u119 119) 120) u128 128)
  have u104 := (R (R u120 (R (R (R Z2910 u88 88) u116 116) u119 119) 120) u128 128)
  have u102 := (R u118 (R u104 (R u98 Z1943 98) 104) 118)
  have u40 := (R u104 Z2011 104)
  have u54 := (R u118 Z2753 118)
  have good : Claims4 f s2095307 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4101,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u96 Z820 96),(R u98 Z2154 98),Z3317⟩,⟨Z320,Z1247,Z2299,Z3620⟩,⟨Z542,Z1506,(R Z2459 u40 40),Z3868⟩,⟨Z668,Z1877,Z3018,Z3970⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4124,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u115 (R u84 Z950 84) 115),Z2193,Z3412⟩,⟨Z348,Z1341,Z2331,Z3688⟩,⟨Z561,(R u63 Z1572 63),(R u115 Z2635 115),Z3897⟩,⟨Z724,(R Z1979 u40 40),Z3092,Z4018⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4161,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1048,Z2233,Z3489⟩,⟨(R u65 Z434 65),(R Z1393 u95 95),Z2371,Z3756⟩,⟨Z621,(R u34 Z1720 34),(R u118 Z2732 118),Z3922⟩,⟨Z759,(R u120 (R u104 Z2047 104) 120),Z3177,Z4039⟩⟩,⟨⟨Z261,Z1142,Z2267,Z3560⟩,⟨(R (R Z510 u66 66) u90 90),Z1452,(R u63 Z2402 63),Z3803⟩,⟨Z647,Z1794,(R Z2959 u125 125),Z3945⟩,⟨Z792,Z2103,(R u63 Z3235 63),(R Z4062 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4105,(R u65 Z27 65),(R u65 Z27 65)⟩,Z825,(R u98 Z2163 98),Z3323⟩,⟨Z331,Z1274,Z2306,Z3641⟩,⟨Z546,Z1510,(R u104 Z2470 104),Z3876⟩,⟨Z677,Z1898,(R u127 Z3045 127),(R Z3978 u57 57)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4131,(R u65 Z126 65),(R u65 Z126 65)⟩,Z960,Z2207,Z3437⟩,⟨Z353,Z1356,Z2341,Z3706⟩,⟨Z565,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R (R u115 Z2642 115) u116 116) u119 119),Z3904⟩,⟨Z739,Z1984,Z3113,Z4023⟩⟩,⟨⟨(R u65 Z221 65),Z1069,Z2242,Z3500⟩,⟨(R u65 Z446 65),Z1404,(R Z2379 u102 102),Z3761⟩,⟨Z627,(R (R (R u98 (R Z1745 u66 66) 98) u102 102) u114 114),(R (R Z2752 u119 119) u125 125),Z3927⟩,⟨(R Z774 u95 95),(R u120 (R u104 Z2057 104) 120),(R Z3199 u54 54),Z4045⟩⟩,⟨⟨(R (R (R Z299 u66 66) u86 86) u102 102),Z1153,Z2273,Z3575⟩,⟨Z519,Z1469,(R u127 Z2418 127),Z3821⟩,⟨Z652,(R u104 (R u98 Z1826 98) 104),(R Z2964 u125 125),Z3951⟩,⟨(R u96 Z806 96),Z2114,(R u63 Z3239 63),Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4113,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u18 (R u1 Z840 1) 18),Z2174,Z3333⟩,⟨Z340,(R (R Z1283 u81 81) u90 90),(R Z2323 u125 125),Z3651⟩,⟨Z551,(R u96 Z1530 96),Z2488,Z3881⟩,⟨Z701,(R Z1903 u102 102),(R u127 Z3056 127),Z3983⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4138 u57 57),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u84 (R u82 Z998 82) 84),Z2220,Z3458⟩,⟨Z406,Z1364,Z2356,Z3719⟩,⟨Z598,(R u34 (R u1 Z1663 1) 34),(R (R (R Z2670 u20 20) u51 51) u56 56),Z3908⟩,⟨Z748,(R u104 Z1991 104),(R (R Z3122 u116 116) u128 128),Z4029⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1074 u81 81) u86 86),Z2255,Z3538⟩,⟨(R u65 Z452 65),(R u84 Z1428 84),(R u63 Z2385 63),Z3765⟩,⟨Z632,(R Z1769 u51 51),(R u63 Z2821 63),Z3931⟩,⟨Z778,Z2077,(R u118 Z3220 118),Z4051⟩⟩,⟨⟨Z307,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2282,Z3589⟩,⟨Z525,Z1478,(R u127 Z2425 127),Z3849⟩,⟨Z657,Z1854,(R Z2990 u57 57),Z3959⟩,⟨(R u96 Z811 96),(R u34 Z2126 34),(R u63 Z3245 63),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4119,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z940 u20 20) u51 51),Z2185,Z3341⟩,⟨Z344,(R u18 Z1293 18),(R Z2327 u125 125),Z3682⟩,⟨Z557,(R u63 Z1566 63),(R u34 (R u18 Z2551 18) 34),Z3885⟩,⟨Z720,Z1970,(R u127 Z3063 127),Z3999⟩⟩,⟨⟨⟨Z185,(R Z4147 u57 57),Z185,Z185⟩,Z1025,Z2224,Z3464⟩,⟨(R u1 Z421 1),(R Z1388 u95 95),Z2362,Z3735⟩,⟨Z616,(R u98 (R u65 Z1689 65) 98),(R Z2721 u54 54),Z3916⟩,⟨Z752,(R u104 Z2042 104),(R u63 Z3128 63),Z4034⟩⟩,⟨⟨(R u65 Z238 65),Z1130,Z2261,Z3543⟩,⟨(R Z483 u2 2),(R u96 (R u84 Z1438 84) 96),(R u63 Z2396 63),Z3794⟩,⟨Z638,(R u115 Z1782 115),Z2946,Z3939⟩,⟨Z784,Z2093,(R (R Z3226 u125 125) u128 128),Z4055⟩⟩,⟨⟨Z314,Z1185,Z2294,Z3595⟩,⟨Z531,(R (R Z1496 u95 95) u125 125),Z2435,Z3861⟩,⟨Z663,Z1866,(R (R Z3013 u90 90) u114 114),Z3965⟩,⟨Z816,(R u98 Z2145 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4102,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z821,(R u98 Z2157 98),Z3318⟩,⟨Z323,(R Z1259 u57 57),Z2300,Z3632⟩,⟨Z543,Z1507,(R Z2460 u40 40),Z3873⟩,⟨Z669,Z1892,(R u63 Z3024 63),Z3971⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4125,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u84 Z951 84),Z2195,Z3428⟩,⟨Z349,Z1343,Z2332,Z3697⟩,⟨Z562,(R u63 Z1573 63),(R u115 Z2636 115),Z3900⟩,⟨Z726,(R Z1980 u40 40),Z3094,Z4020⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4165 u57 57),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1063,Z2235,Z3493⟩,⟨(R u65 Z440 65),Z1394,Z2374,Z3758⟩,⟨Z622,(R u34 (R Z1729 u2 2) 34),(R u118 Z2733 118),Z3923⟩,⟨Z768,(R u120 (R u104 Z2054 104) 120),Z3183,Z4040⟩⟩,⟨⟨Z262,Z1148,Z2269,Z3561⟩,⟨Z512,Z1455,(R u127 Z2411 127),Z3806⟩,⟨Z648,Z1799,(R Z2960 u125 125),Z3947⟩,⟨Z795,Z2106,(R u63 Z3236 63),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4109,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 (R u1 Z833 1) 18),Z2166,Z3325⟩,⟨Z332,Z1277,Z2309,Z3642⟩,⟨Z547,Z1520,(R u104 Z2472 104),Z3878⟩,⟨Z678,(R Z1899 u102 102),(R u127 (R u115 Z3049 115) 127),Z3979⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u115 Z961 115),Z2212,Z3439⟩,⟨(R u104 Z383 104),Z1357,Z2343,Z3708⟩,⟨Z588,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R (R u115 Z2643 115) u116 116) u119 119),Z3905⟩,⟨Z742,(R u104 Z1985 104),(R (R Z3118 u116 116) u128 128),Z4024⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1070 u81 81) u86 86),Z2250,Z3505⟩,⟨(R u65 Z447 65),(R u96 (R u84 Z1425 84) 96),(R Z2380 u102 102),Z3762⟩,⟨Z628,Z1746,(R u120 (R u118 Z2781 118) 120),Z3928⟩,⟨(R Z775 u95 95),(R u104 (R Z2059 u102 102) 104),Z3200,(R Z4047 u57 57)⟩⟩,⟨⟨Z300,Z1154,Z2274,Z3577⟩,⟨Z520,Z1470,(R u127 Z2420 127),Z3823⟩,⟨Z653,(R u98 Z1827 98),Z2965,Z3952⟩,⟨Z807,Z2115,(R u63 Z3240 63),Z4081⟩⟩⟩,⟨⟨⟨⟨Z88,Z4114,Z88,Z88⟩,(R (R u18 (R Z900 u2 2) 18) u20 20),Z2178,Z3335⟩,⟨Z341,(R (R Z1285 u81 81) u90 90),Z2324,Z3661⟩,⟨Z554,Z1536,(R (R Z2512 u51 51) u57 57),Z3882⟩,⟨Z705,(R u34 Z1910 34),(R u127 Z3057 127),Z3985⟩⟩,⟨⟨⟨Z146,Z4139,Z146,Z146⟩,(R u84 (R u82 Z1010 82) 84),Z2221,Z3460⟩,⟨(R u1 Z411 1),Z1365,Z2358,Z3722⟩,⟨Z599,(R u34 (R u1 Z1666 1) 34),Z2700,Z3909⟩,⟨Z749,(R u104 Z1993 104),(R (R Z3123 u116 116) u128 128),(R Z4031 u57 57)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1077 18),Z2257,Z3539⟩,⟨Z460,(R u84 Z1429 84),(R u63 Z2388 63),Z3773⟩,⟨Z633,(R Z1770 u51 51),(R u63 Z2826 63),Z3935⟩,⟨Z779,(R Z2088 u57 57),(R u118 Z3221 118),Z4052⟩⟩,⟨⟨Z308,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2283,Z3591⟩,⟨Z528,Z1479,(R u127 Z2427 127),Z3854⟩,⟨Z658,Z1856,Z2992,Z3960⟩,⟨(R u96 Z813 96),(R u34 Z2134 34),(R u63 Z3246 63),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4121 u57 57),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z941 u20 20) u51 51),Z2186,Z3363⟩,⟨Z345,(R u18 Z1296 18),(R Z2328 u125 125),Z3683⟩,⟨Z558,(R u63 Z1568 63),(R u34 (R u18 Z2557 18) 34),Z3886⟩,⟨Z721,Z1971,Z3071,(R Z4011 u57 57)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4149,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1037,Z2228,Z3465⟩,⟨(R u1 Z423 1),(R Z1389 u95 95),Z2365,Z3738⟩,⟨Z618,(R u98 (R u65 Z1692 65) 98),(R Z2722 u54 54),Z3917⟩,⟨Z754,(R u120 (R u104 Z2043 104) 120),(R u63 Z3138 63),Z4036⟩⟩,⟨⟨(R u65 Z239 65),Z1133,Z2262,Z3545⟩,⟨(R Z484 u2 2),(R u96 Z1439 96),(R u63 Z2398 63),Z3799⟩,⟨Z643,(R u115 Z1789 115),Z2947,Z3940⟩,⟨Z786,Z2096,(R u63 Z3232 63),Z4056⟩⟩,⟨⟨Z316,(R (R (R Z1208 u20 20) u32 32) u56 56),Z2295,Z3596⟩,⟨Z534,(R (R Z1497 u95 95) u125 125),Z2448,Z3863⟩,⟨Z664,Z1867,(R (R Z3015 u90 90) u114 114),Z3967⟩,⟨(R u96 Z817 96),(R u98 Z2148 98),(R u63 Z3265 63),(R Z4097 u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4103,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 Z822 96),(R u98 Z2158 98),Z3319⟩,⟨Z328,(R Z1260 u57 57),Z2302,Z3633⟩,⟨Z544,Z1508,(R u104 Z2463 104),Z3874⟩,⟨Z670,Z1893,(R u63 Z3025 63),Z3972⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4128,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u115 (R u84 Z952 84) 115),Z2196,Z3432⟩,⟨Z350,Z1349,Z2333,Z3703⟩,⟨Z563,(R u96 Z1644 96),(R u115 Z2640 115),Z3901⟩,⟨Z735,(R Z1982 u40 40),Z3096,Z4021⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4166 u57 57),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1064,Z2236,Z3495⟩,⟨(R u65 Z441 65),Z1397,(R Z2376 u102 102),Z3759⟩,⟨Z624,(R u98 Z1732 98),(R u118 Z2736 118),Z3924⟩,⟨(R Z771 u95 95),(R u104 Z2055 104),Z3196,Z4041⟩⟩,⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),Z1150,Z2271,Z3572⟩,⟨Z513,Z1464,(R u127 Z2414 127),Z3808⟩,⟨Z650,(R u34 Z1802 34),(R Z2961 u125 125),Z3949⟩,⟨Z804,Z2109,(R u63 Z3237 63),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4111 u57 57),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 (R u1 Z836 1) 18),Z2170,Z3327⟩,⟨Z334,Z1280,Z2315,Z3644⟩,⟨Z548,(R Z1526 u32 32),(R u104 Z2476 104),Z3879⟩,⟨Z697,(R Z1900 u102 102),(R u127 Z3051 127),Z3980⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4133,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u115 Z962 115),Z2217,Z3445⟩,⟨(R u104 Z388 104),Z1361,Z2344,Z3716⟩,⟨Z590,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R (R u115 Z2645 115) u116 116) u119 119),Z3906⟩,⟨Z746,(R u104 Z1988 104),(R (R Z3119 u116 116) u128 128),Z4025⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1071 u81 81) u86 86),Z2252,Z3517⟩,⟨(R u65 Z449 65),(R u96 Z1426 96),(R Z2381 u102 102),Z3763⟩,⟨Z630,Z1751,(R u118 (R (R (R Z2804 u86 86) u102 102) u114 114) 118),Z3929⟩,⟨(R Z776 u95 95),Z2064,(R Z3201 u54 54),Z4048⟩⟩,⟨⟨Z302,Z1155,Z2275,Z3578⟩,⟨Z522,Z1471,(R u127 Z2422 127),Z3830⟩,⟨Z654,(R u104 (R u98 Z1836 98) 104),Z2977,Z3956⟩,⟨Z808,Z2117,(R u63 Z3241 63),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4115,(R u1 Z89 1),(R u1 Z89 1)⟩,Z917,Z2179,Z3337⟩,⟨Z342,(R (R Z1286 u81 81) u90 90),(R Z2325 u125 125),Z3675⟩,⟨Z555,(R u96 Z1542 96),(R u115 Z2525 115),Z3883⟩,⟨Z713,(R (R Z1929 u40 40) u54 54),(R u127 (R u115 Z3061 115) 127),Z3995⟩⟩,⟨⟨⟨Z159,Z4140,Z159,Z159⟩,(R (R (R u84 Z1021 84) u88 88) u116 116),Z2222,Z3462⟩,⟨(R u1 Z414 1),Z1366,Z2359,Z3724⟩,⟨Z612,(R u34 (R u1 Z1668 1) 34),Z2716,Z3913⟩,⟨Z750,Z2002,(R u63 Z3126 63),Z4032⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1087 18),Z2258,Z3540⟩,⟨Z471,Z1430,(R u63 Z2392 63),Z3774⟩,⟨Z634,(R u115 Z1778 115),(R (R Z2829 u51 51) u56 56),(R Z3937 u57 57)⟩,⟨Z781,(R Z2089 u57 57),Z3222,Z4053⟩⟩,⟨⟨Z309,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2285,Z3593⟩,⟨Z529,Z1490,(R u127 Z2428 127),Z3858⟩,⟨Z659,Z1860,Z2994,Z3963⟩,⟨Z814,(R u34 Z2137 34),(R u63 Z3247 63),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4122,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u84 Z948 84),Z2190,Z3366⟩,⟨Z346,(R u18 Z1297 18),Z2329,Z3684⟩,⟨Z559,(R u63 Z1569 63),(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨Z722,Z1974,Z3074,Z4013⟩⟩,⟨⟨⟨Z194,(R Z4159 u57 57),Z194,Z194⟩,Z1038,Z2229,Z3467⟩,⟨(R u1 Z424 1),(R Z1390 u95 95),Z2367,Z3739⟩,⟨Z619,(R u98 (R u65 Z1694 65) 98),(R Z2724 u54 54),Z3918⟩,⟨Z755,(R u120 (R u104 Z2045 104) 120),(R u63 Z3139 63),Z4037⟩⟩,⟨⟨Z244,Z1136,Z2265,Z3553⟩,⟨Z492,(R u84 Z1440 84),(R u63 Z2399 63),Z3800⟩,⟨Z645,(R u115 Z1791 115),Z2948,Z3943⟩,⟨Z788,Z2097,(R u63 Z3233 63),Z4057⟩⟩,⟨⟨Z317,Z1235,Z2296,Z3602⟩,⟨Z539,(R (R Z1499 u95 95) u125 125),(R Z2456 u40 40),Z3864⟩,⟨Z666,Z1868,(R (R Z3016 u90 90) u114 114),Z3968⟩,⟨Z818,(R u98 Z2151 98),(R u63 Z3267 63),(R Z4098 u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z823 96),(R u98 Z2160 98),Z3321⟩,⟨Z329,Z1273,Z2303,Z3639⟩,⟨Z545,Z1509,(R u104 Z2466 104),Z3875⟩,⟨Z671,Z1894,(R u63 Z3037 63),Z3976⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4130 u57 57),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u115 (R u84 Z953 84) 115),Z2203,Z3434⟩,⟨Z351,Z1355,Z2339,Z3704⟩,⟨Z564,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R (R u115 Z2641 115) u116 116) u119 119),Z3902⟩,⟨Z736,(R Z1983 u40 40),Z3100,Z4022⟩⟩,⟨⟨⟨Z218,Z4167,Z218,Z218⟩,Z1065,Z2240,Z3496⟩,⟨(R u65 Z443 65),Z1398,(R Z2377 u102 102),Z3760⟩,⟨Z625,(R u98 Z1736 98),Z2745,Z3926⟩,⟨(R Z773 u95 95),(R u120 (R u104 Z2056 104) 120),(R Z3198 u54 54),Z4042⟩⟩,⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),Z1151,Z2272,Z3574⟩,⟨Z518,Z1466,(R u127 Z2416 127),Z3809⟩,⟨Z651,(R u34 Z1803 34),(R Z2963 u125 125),Z3950⟩,⟨Z805,Z2112,(R u63 Z3238 63),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4112,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 (R u1 Z838 1) 18),Z2173,Z3328⟩,⟨Z336,(R (R Z1282 u81 81) u90 90),Z2317,Z3647⟩,⟨Z550,(R u96 Z1529 96),(R Z2484 u128 128),Z3880⟩,⟨Z700,(R Z1901 u102 102),(R u127 (R u115 Z3055 115) 127),Z3981⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4136,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u115 Z963 115),Z2219,Z3449⟩,⟨(R Z400 u88 88),Z1363,Z2345,Z3718⟩,⟨Z596,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u115 Z2646 115) u119 119),Z3907⟩,⟨Z747,(R u104 Z1989 104),(R Z3120 u128 128),Z4026⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1072 u81 81) u86 86),Z2254,Z3524⟩,⟨(R u65 Z450 65),(R u96 Z1427 96),Z2382,Z3764⟩,⟨Z631,Z1764,(R u63 Z2820 63),Z3930⟩,⟨Z777,Z2065,(R Z3203 u54 54),Z4049⟩⟩,⟨⟨Z305,Z1167,Z2276,Z3579⟩,⟨Z524,Z1473,(R u127 Z2424 127),Z3848⟩,⟨Z656,Z1852,Z2978,(R Z3958 u57 57)⟩,⟨(R u96 Z809 96),(R u34 Z2122 34),(R u63 Z3243 63),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4116,(R u1 Z92 1),(R u1 Z92 1)⟩,Z934,Z2180,Z3339⟩,⟨Z343,(R u18 Z1290 18),(R Z2326 u125 125),Z3680⟩,⟨Z556,(R (R Z1551 u86 86) u90 90),(R (R Z2539 u81 81) u114 114),Z3884⟩,⟨Z719,Z1958,(R u127 (R u115 Z3062 115) 127),Z3997⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4143,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1023,Z2223,Z3463⟩,⟨(R u1 Z417 1),Z1367,Z2361,Z3733⟩,⟨Z613,(R u34 (R u1 Z1669 1) 34),Z2720,(R Z3915 u57 57)⟩,⟨Z751,(R Z2010 u119 119),(R u63 Z3127 63),Z4033⟩⟩,⟨⟨(R u65 Z237 65),Z1129,Z2259,Z3542⟩,⟨Z472,(R u96 (R u84 Z1437 84) 96),(R u63 Z2394 63),Z3793⟩,⟨Z637,(R u115 Z1780 115),Z2941,Z3938⟩,⟨Z782,Z2091,(R u118 Z3223 118),Z4054⟩⟩,⟨⟨Z310,(R (R Z1181 u95 95) u119 119),Z2286,Z3594⟩,⟨Z530,(R (R Z1495 u95 95) u125 125),Z2430,Z3860⟩,⟨Z660,Z1861,Z2997,Z3964⟩,⟨(R u96 Z815 96),Z2140,(R u127 Z3258 127),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4123,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u84 Z949 84),Z2191,Z3385⟩,⟨Z347,(R u18 Z1303 18),Z2330,Z3686⟩,⟨Z560,(R u63 Z1571 63),(R u115 Z2634 115),Z3896⟩,⟨Z723,Z1977,Z3087,Z4017⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4160,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1043,Z2230,Z3488⟩,⟨(R u1 Z426 1),(R Z1392 u95 95),Z2368,Z3741⟩,⟨Z620,(R u98 (R u65 Z1695 65) 98),Z2726,Z3919⟩,⟨Z757,(R u104 Z2046 104),(R u63 Z3140 63),Z4038⟩⟩,⟨⟨Z249,Z1141,Z2266,Z3559⟩,⟨Z498,Z1447,(R u63 Z2401 63),Z3801⟩,⟨Z646,(R u115 Z1792 115),Z2958,Z3944⟩,⟨Z790,Z2102,(R u63 Z3234 63),Z4060⟩⟩,⟨⟨Z318,Z1236,Z2297,Z3613⟩,⟨Z541,Z1500,Z2458,Z3866⟩,⟨Z667,Z1872,(R (R Z3017 u90 90) u114 114),Z3969⟩,⟨(R u96 Z819 96),(R u98 Z2152 98),(R u63 Z3270 63),Z4100⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
