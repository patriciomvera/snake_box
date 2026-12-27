import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 136349643374616) (lf 155659) (lf 155659)) (lf 6509830175) (lf 8634058123378647646346) (lf 1135037413930598604)) (node (node (lf 43432789794823) (lf 13825851470) (lf 43432789794823) (lf 43432789794823)) (lf 129204227498123) (lf 1744981) (lf 136905641238713)) (node (node (lf 1237015) (lf 138552290541646) (lf 1237015) (lf 1237015)) (lf 828762948696850582) (lf 136903761928345) (lf 3309867)) (node (lf 102815008792731) (lf 1630403) (lf 123709823844512) (lf 3457387))) (node (node (node (lf 10134560903) (lf 133051376877596) (lf 10134560903) (lf 10134560903)) (lf 1008894837821505688) (lf 15906480269) (lf 7718330419)) (node (node (lf 6420178585566483398790) (lf 119858981978166) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11745452199) (lf 14564368533) (lf 139104664395965)) (node (node (lf 100615985488019) (lf 136354072559706) (lf 100615985488019) (lf 100615985488019)) (lf 833265998702641304) (lf 120960977617050) (lf 3506497)) (node (lf 8043618172539944263826) (lf 1630279) (lf 1941733) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 128653464518686) (lf 110511187435657) (lf 110511187435657)) (lf 1482921) (lf 6510223439) (lf 139104933028083)) (node (node (lf 5570207763) (lf 128655343566906) (lf 5570207763) (lf 5570207763)) (lf 133603213631667) (lf 972895731106496662) (lf 3514795)) (node (node (lf 84628054252200188107210760) (lf 16912449637) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103366643761306) (lf 123709890977997) (lf 3490127)) (node (lf 103914654638229) (lf 4899528713) (lf 1908841) (lf 1335440))) (node (node (node (lf 11476885643) (lf 15033172003) (lf 11476885643) (lf 11476885643)) (lf 8486322021408760414342) (lf 63228026216531) (lf 942183)) (node (node (lf 7748434236364146507923) (lf 15705071722) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685090997) (lf 103972048106303450790821912) (lf 3522845)) (node (lf 7969822186296669536392) (lf 139100906021037) (lf 8265136760400524181660) (lf 3375457)) (node (lf 1288047087694561294) (lf 50033081294923) (lf 1630362445917274154) (lf 16912613500)))) (node (node (node (node (lf 1335431) (lf 11678220316) (lf 1335431) (lf 1335431)) (lf 6509830169) (lf 7315529805) (lf 1925327)) (node (node (lf 113809185431691) (lf 1425509) (lf 113809185431691) (lf 113809185431691)) (lf 129205167022219) (lf 5704933397) (lf 136905574121656)) (node (node (lf 47830836371475) (lf 15369683030) (lf 47830836371475) (lf 47830836371475)) (lf 3825655833) (lf 9150593986187708924056) (lf 3473717)) (node (lf 102814874558603) (lf 696393) (lf 1859683) (lf 3285391))) (node (node (node (lf 11208351879) (lf 11678236702) (lf 11208351879) (lf 11208351879)) (lf 417827) (lf 43435743043599) (lf 133605898215603)) (node (node (lf 79724190736521) (lf 128655075131446) (lf 79724190736521) (lf 79724190736521)) (lf 1466419) (lf 5973401683) (lf 139104597278908)) (node (node (lf 118208171532423) (lf 126458870415456) (lf 118208171532423) (lf 118208171532423)) (lf 1116994424494424216) (lf 53332555817045) (lf 3195205)) (node (lf 1286173) (lf 56630151012359) (lf 7047274567) (lf 3187075))) (node (node (node (lf 1138699) (lf 1425443) (lf 1138699) (lf 1138699)) (lf 1876149) (lf 123709085573325) (lf 139104664576181)) (node (node (lf 5570256915) (lf 13825065027) (lf 5570256915) (lf 5570256915)) (lf 8929043885775664726162) (lf 118211594469526) (lf 3293453)) (node (node (lf 101715631349911) (lf 136354877866086) (lf 101715631349911) (lf 101715631349911)) (lf 4094124085) (lf 121510733455517) (lf 3293523)) (node (lf 121508719730837) (lf 14027399367) (lf 136904835915977) (lf 1179715))) (node (node (node (lf 147339658502154) (lf 15704342563) (lf 147339658502154) (lf 147339658502154)) (lf 12416524425) (lf 120410953392339) (lf 843831)) (node (node (lf 29139004497941) (lf 16644595832) (lf 29139004497941) (lf 29139004497941)) (lf 16443220149) (lf 123709622509769) (lf 3473695)) (node (lf 32437673631771) (lf 851282596235411612) (lf 9298167940976408625308) (lf 3490145)) (node (lf 720663361889681550) (lf 58829979607051) (lf 15906726059) (lf 11678187544)))) (node (node (node (node (lf 1597579) (lf 13087506460) (lf 1597579) (lf 1597579)) (lf 88521357598865) (lf 14832738507) (lf 1695919)) (node (node (lf 96217938927759) (lf 16241770610) (lf 96217938927759) (lf 96217938927759)) (lf 12684992683) (lf 7852499029) (lf 1121530463204868280)) (node (node (lf 100615582834835) (lf 136353804124246) (lf 100615582834835) (lf 100615582834835)) (lf 11511308765289750364184) (lf 1558296054712582170) (lf 3506491)) (node (lf 120407194820755) (lf 1745091) (lf 8929260084949279064226) (lf 3482023))) (node (node (node (lf 13356032135) (lf 13087522846) (lf 13356032135) (lf 13356032135)) (lf 1466531) (lf 1504245711217672206) (lf 1099011914909499570)) (node (node (lf 720655664502898824) (lf 12482797626) (lf 720655664502898824) (lf 720655664502898824)) (lf 63225878437907) (lf 5839151127) (lf 3187075)) (node (node (lf 7895918115861830975622) (lf 138553498501216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1414163272302936090) (lf 68725718605909) (lf 3162439)) (node (lf 85837127663781805736280076) (lf 118210990497927) (lf 128108608643271) (lf 3416479))) (node (node (node (lf 2885902347) (lf 1335363) (lf 2885902347) (lf 2885902347)) (lf 96218610196615) (lf 123709085573265) (lf 9298276040563618513076)) (node (node (lf 10403094675) (lf 14630469699) (lf 10403094675) (lf 10403094675)) (lf 4094107701) (lf 66526963769431) (lf 3277077)) (node (node (lf 119307817394325) (lf 138554169589866) (lf 119307817394325) (lf 119307817394325)) (lf 68723570860061) (lf 139103322218709) (lf 3211609)) (node (lf 8117414157133615939724) (lf 14564335817) (lf 1049465172316979368) (lf 14630912090))) (node (node (node (lf 95118293049483) (lf 16643981347) (lf 95118293049483) (lf 95118293049483)) (lf 1400875) (lf 133605361377491) (lf 8121131113)) (node (node (lf 99516071190675) (lf 119860592590926) (lf 99516071190675) (lf 99516071190675)) (lf 3825655859) (lf 119311441666201) (lf 3195173)) (node (lf 50029859659795) (lf 1135011022027194524) (lf 1585320401323098192) (lf 3195235)) (node (lf 87971601760398) (lf 129207314784459) (lf 8389501035) (lf 113259898847256)))) (node (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (lf 123705863938201) (lf 15906513101) (lf 1990771)) (node (node (lf 113810124955787) (lf 12214362166) (lf 113810124955787) (lf 113810124955787)) (lf 15906349229) (lf 16443416787) (lf 1711436585662906428)) (node (node (lf 118208171548823) (lf 15369715802) (lf 118208171548823) (lf 118208171548823)) (lf 136901614297257) (lf 121510733373595) (lf 3375425)) (node (lf 120409073868947) (lf 1745101) (lf 893029) (lf 3178869))) (node (node (node (lf 92918464454791) (lf 123155906297886) (lf 92918464454791) (lf 92918464454791)) (lf 1384611) (lf 1712209) (lf 68727597867093)) (node (node (lf 936836693155233928) (lf 119859250413626) (lf 936836693155233928) (lf 936836693155233928)) (lf 133602945179827) (lf 119311441748119) (lf 3293443)) (node (node (lf 48929945346069) (lf 16241279077) (lf 48929945346069) (lf 48929945346069)) (lf 102816351084699) (lf 68725987057741) (lf 3342667)) (node (lf 86322065875085) (lf 8486430125394151096454) (lf 15504007335) (lf 3383707))) (node (node (node (lf 13624254603) (lf 14362001443) (lf 13624254603) (lf 13624254603)) (lf 127005875364007) (lf 941365585509941392) (lf 991347)) (node (node (lf 14161207443) (lf 1876163) (lf 14161207443) (lf 14161207443)) (lf 93091568025198314593337364) (lf 53332287332377) (lf 3522841)) (node (lf 119309428007049) (lf 11658900734477227950108) (lf 139103322218653) (lf 3490139)) (node (lf 18144022454287) (lf 14564270217) (lf 59930564976683) (lf 15436218470))) (node (node (node (lf 112711552966797) (lf 12215238710) (lf 112711552966797) (lf 112711552966797)) (lf 102816082665643) (lf 8929206034056162730178) (lf 8121032761)) (node (node (lf 117108525703317) (lf 126457662455886) (lf 117108525703317) (lf 117108525703317)) (lf 101717107859607) (lf 136903762026649) (lf 3326245)) (node (lf 50031738707987) (lf 581699) (lf 123709890961569) (lf 3211625)) (node (lf 2214846493) (lf 129207314768011) (lf 139104127639757) (lf 15369175064))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138548666662936) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 2214830105) (lf 1679437) (lf 1135037413930598572)) (node (node (lf 1216014781350232070) (lf 14362722390) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 102816082649227) (lf 5973385299) (lf 136905641107641)) (node (node (lf 17044108140563) (lf 119861129461846) (lf 17044108140563) (lf 17044108140563)) (lf 101167352037526) (lf 9150593986187843240136) (lf 3326251)) (node (lf 120407194837147) (lf 1663171) (lf 123709823778976) (lf 3506539))) (node (node (node (lf 11208302727) (lf 136349911810076) (lf 11208302727) (lf 11208302727)) (lf 1008894837687255184) (lf 8707854109071898132620) (lf 13651113095330339110962)) (node (node (lf 7600842271574581174410) (lf 123157516910646) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 11745452175) (lf 16443482325) (lf 139104127525053)) (node (node (lf 118208171532435) (lf 138553095848026) (lf 118208171532435) (lf 118208171532435)) (lf 1116994424628740264) (lf 120960977551514) (lf 3522881)) (node (lf 8043618172539944263818) (lf 47834058006599) (lf 2007269) (lf 3309943))) (node (node (node (lf 110512261243017) (lf 133051511095326) (lf 110512261243017) (lf 110512261243017)) (lf 1876137) (lf 6510223437) (lf 136905641320661)) (node (node (lf 3422740499) (lf 133053390143546) (lf 3422740499) (lf 3422740499)) (lf 133602945163411) (lf 118761685926038) (lf 3547567)) (node (node (lf 88520954929301) (lf 16913309820) (lf 88520954929301) (lf 88520954929301)) (lf 846779546229620890) (lf 139103322218715) (lf 3539279)) (node (lf 103914654638221) (lf 5973352521) (lf 7047274569) (lf 1425552))) (node (node (node (lf 13624369291) (lf 15033720928) (lf 13624369291) (lf 13624369291)) (lf 12416524455) (lf 50033618214931) (lf 942167)) (node (node (lf 1220629) (lf 16241279043) (lf 1220629) (lf 1220629)) (lf 12416622741) (lf 123709622509781) (lf 3359007)) (node (lf 7969822190145161576584) (lf 139100906021021) (lf 9298167940976811344028) (lf 3408225)) (node (lf 1288046537603203086) (lf 58829979639883) (lf 1630361895557480490) (lf 85772107743256)))) (node (node (node (node (lf 1597575) (lf 100066027552796) (lf 1597575) (lf 1597575)) (lf 88521357631641) (lf 5436448781) (lf 1925295)) (node (node (lf 87420906365063) (lf 1876142) (lf 87420906365063) (lf 87420906365063)) (lf 6862972516324592599178) (lf 6241853525) (lf 136905573990584)) (node (node (lf 47830836371463) (lf 126458199326806) (lf 47830836371463) (lf 47830836371463)) (lf 8120639543) (lf 1794139) (lf 3211577)) (node (lf 120407060603019) (lf 11953940565911115726914) (lf 106994141352965631956762658) (lf 3375473))) (node (node (node (lf 13355835527) (lf 100066161770526) (lf 13355835527) (lf 13355835527)) (lf 811043) (lf 1504246261309063238) (lf 134156727894226)) (node (node (lf 114908697059469) (lf 133053121708086) (lf 114908697059469) (lf 114908697059469)) (lf 32439284441139) (lf 5973401671) (lf 139104060407996)) (node (node (lf 118209782210711) (lf 128657893703776) (lf 118209782210711) (lf 118209782210711)) (lf 1531963) (lf 53332555817037) (lf 3227973)) (node (lf 85835946946058649289785356) (lf 98531217821732469624815622) (lf 6913024071) (lf 3219847))) (node (node (node (lf 1006739467) (lf 1425571) (lf 1006739467) (lf 1006739467)) (lf 1026919682631073954) (lf 114912858316945) (lf 134706483601589)) (node (node (lf 5570453523) (lf 13826023502) (lf 5570453523) (lf 5570453523)) (lf 8929061900174174208146) (lf 1777753) (lf 3326221)) (node (node (lf 101715094462601) (lf 138553901154406) (lf 101715094462601) (lf 101715094462601)) (lf 4094124061) (lf 139103053766861) (lf 3342675)) (node (lf 6936696433977169445004) (lf 14564270279) (lf 136904835915945) (lf 1597584))) (node (node (node (lf 86321394720907) (lf 15704809578) (lf 86321394720907) (lf 86321394720907)) (lf 15637881001) (lf 133605092925651) (lf 712759)) (node (node (lf 46731190542357) (lf 16912449603) (lf 46731190542357) (lf 46731190542357)) (lf 16443154581) (lf 136904298930391) (lf 3490079)) (node (lf 50029859676187) (lf 1135011022429913260) (lf 1843297) (lf 3514795)) (node (lf 720663361889681550) (lf 99740291179273090748661770) (lf 15772442795) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 113260167282716) (lf 1335443) (lf 1335443)) (lf 123705863954585) (lf 15906480331) (lf 128658297176238)) (node (node (lf 113810124972175) (lf 16644423800) (lf 113810124972175) (lf 113810124972175)) (lf 11611234445) (lf 7852433429) (lf 2072701)) (node (node (lf 118207768879251) (lf 138552827412566) (lf 118207768879251) (lf 118207768879251)) (lf 101717107974297) (lf 1558295504352788506) (lf 3522875)) (node (lf 102815008776331) (lf 1679561) (lf 8929278099347788546210) (lf 3506545))) (node (node (node (lf 7305658333200028598407) (lf 113260301500446) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1859747) (lf 14027448519) (lf 133605831098546)) (node (node (lf 7674566190327676371080) (lf 13087752250) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 92487031301390908245950482) (lf 5839052823) (lf 3195139)) (node (node (lf 7896026205551422750854) (lf 15435874405) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916399648939) (lf 68725718605901) (lf 3211591)) (node (lf 85837127663781805736230924) (lf 127008023109831) (lf 15638257863) (lf 3473789))) (node (node (node (lf 5033385995) (lf 1597603) (lf 5033385995) (lf 5033385995)) (lf 100616656707719) (lf 123709085556881) (lf 9150688575524852891828)) (node (node (lf 14161191059) (lf 14631329882) (lf 14161191059) (lf 14161191059)) (lf 3825639445) (lf 53332287348761) (lf 3211543)) (node (node (lf 119307280490633) (lf 136355683172466) (lf 119307280490633) (lf 119307280490633)) (lf 4094074909) (lf 123709890928797) (lf 3359067)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 1117020815994978472) (lf 15033565280))) (node (node (node (lf 112710479093899) (lf 16644333688) (lf 112710479093899) (lf 112710479093899)) (lf 58827831861259) (lf 120410953375891) (lf 8121131097)) (node (node (lf 117108257235091) (lf 123159127523406) (lf 117108257235091) (lf 117108257235091)) (lf 3825655831) (lf 136903762043033) (lf 3227941)) (node (lf 32437673615371) (lf 499745) (lf 1585320401323098144) (lf 3309923)) (node (lf 87421510402190) (lf 120410282221707) (lf 7315742797) (lf 117657945423896)))) (node (node (node (node (lf 1543626759) (lf 15369207836) (lf 1543626759) (lf 1543626759)) (lf 123705863938193) (lf 14027432077) (lf 7852679267)) (node (node (lf 96217938911367) (lf 13087719478) (lf 96217938911367) (lf 96217938911367)) (lf 15906218125) (lf 14295916693) (lf 1711436585126035516)) (node (node (lf 100615582834823) (lf 126458467762266) (lf 100615582834823) (lf 100615582834823)) (lf 136901614297241) (lf 120410684874907) (lf 3408193)) (node (lf 120409073868939) (lf 1876173) (lf 958565) (lf 3277173))) (node (node (node (lf 110510650499207) (lf 10604027934) (lf 110510650499207) (lf 110510650499207)) (lf 1417379) (lf 53331750412365) (lf 68727597867061)) (node (node (lf 936836693155217544) (lf 123157785346106) (lf 936836693155217544) (lf 936836693155217544)) (lf 102816485367955) (lf 119311441649815) (lf 3326211)) (node (node (lf 48932092846103) (lf 16242221170) (lf 48932092846103) (lf 48932092846103)) (lf 846779546229620890) (lf 68725987057693) (lf 3359055)) (node (lf 121506572230805) (lf 1646665) (lf 127008828350631) (lf 10201727000))) (node (node (node (lf 10403045515) (lf 14362632278) (lf 10403045515) (lf 10403045515)) (lf 127005875298439) (lf 1728595) (lf 991335)) (node (node (lf 12013756563) (lf 15435874371) (lf 12013756563) (lf 12013756563)) (lf 12416622771) (lf 66526963769417) (lf 3375389)) (node (lf 6789122479188201341064) (lf 103916399665309) (lf 139103053717661) (lf 3539291)) (node (lf 17044242358287) (lf 15638012041) (lf 58830516477995) (lf 15704653930))) (node (node (node (lf 918820095555379338) (lf 12483674170) (lf 918820095555379338) (lf 918820095555379338)) (lf 96218878664843) (lf 8043744303020015894674) (lf 8120901689)) (node (node (lf 954862087250813074) (lf 128656685744206) (lf 954862087250813074) (lf 954862087250813074)) (lf 100617327796375) (lf 136904298930377) (lf 3309863)) (node (lf 50031738707979) (lf 614467) (lf 123709890896033) (lf 3342697)) (node (lf 53328528793629) (lf 8634058124478226456770) (lf 139104127639725) (lf 126454038577176))))) (node (node (node (node (node (lf 1138823) (lf 86871887822876) (lf 1138823) (lf 1138823)) (lf 53328528777241) (lf 5436448843) (lf 1067481769849749676)) (node (node (lf 87420906365067) (lf 14631157850) (lf 87420906365067) (lf 87420906365067)) (lf 129205167055019) (lf 6241820755) (lf 136904835801273)) (node (node (lf 17044108140551) (lf 123159664394326) (lf 17044108140551) (lf 17044108140551)) (lf 100617260679318) (lf 8265118743802991411352) (lf 3162419)) (node (lf 102814874558611) (lf 1728707) (lf 123709555343520) (lf 3539307))) (node (node (node (lf 13355786375) (lf 138548935098396) (lf 13355786375) (lf 13355786375)) (lf 319523) (lf 1695823) (lf 134706483716307)) (node (node (lf 7600842271574581174406) (lf 15369420854) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 11745419407) (lf 14832803989) (lf 139104597410012)) (node (node (lf 118209782145171) (lf 15033213024) (lf 118209782145171) (lf 118209782145171)) (lf 1116994424628740248) (lf 120410617757850) (lf 3547567)) (node (lf 8043618171440365453450) (lf 56630151028807) (lf 1892455) (lf 3424633))) (node (node (node (lf 900812294115631238) (lf 136350046027806) (lf 900812294115631238) (lf 900812294115631238)) (lf 1482925) (lf 6510223433) (lf 136905641320629)) (node (node (lf 5570224147) (lf 136351925076026) (lf 5570224147) (lf 5570224147)) (lf 133603213598867) (lf 972895731106496662) (lf 3383707)) (node (node (lf 84122774184073) (lf 128658296356966) (lf 84122774184073) (lf 84122774184073)) (lf 102816283967642) (lf 123709890977949) (lf 3293521)) (node (lf 121508719763613) (lf 7047159881) (lf 8121032777) (lf 12214992950))) (node (node (node (lf 13624500363) (lf 15435874339) (lf 13624500363) (lf 13624500363)) (lf 11342766217) (lf 63228026183699) (lf 942135)) (node (node (lf 15944596496403) (lf 16241942642) (lf 15944596496403) (lf 15944596496403)) (lf 16443187381) (lf 136903762043093) (lf 3408159)) (node (lf 7969822190145161560200) (lf 139100905971869) (lf 9298167940976811278492) (lf 3440993)) (node (lf 88521357615255) (lf 50033081278475) (lf 15906726115) (lf 86871619387416)))) (node (node (node (node (lf 1204363) (lf 102265050841116) (lf 1204363) (lf 1204363)) (lf 88521357631633) (lf 7315628109) (lf 1892559)) (node (node (lf 96216999387271) (lf 15436464230) (lf 96216999387271) (lf 96216999387271)) (lf 8633859947400709554314) (lf 7852466261) (lf 1121530463204868280)) (node (node (lf 84023517546404981246148614) (lf 128657222615126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 3825639449) (lf 1558296054712647754) (lf 3359035)) (node (lf 120409073885339) (lf 1646787) (lf 133606435250403) (lf 3408241))) (node (node (node (lf 11208417415) (lf 102265185058846) (lf 11208417415) (lf 11208417415)) (lf 1368227) (lf 1504246261309063182) (lf 134156727894194)) (node (node (lf 114908697059465) (lf 136351656640566) (lf 114908697059465) (lf 114908697059465)) (lf 63225878454323) (lf 5973401623) (lf 1139544861982818492)) (node (node (lf 118209782145159) (lf 133055940280416) (lf 118209782145159) (lf 118209782145159)) (lf 1414163272303001642) (lf 68725987057755) (lf 3293509)) (node (lf 85837127537679366701088780) (lf 118211393167559) (lf 13208337187768711561254) (lf 3375485))) (node (node (node (lf 1812062219) (lf 12215148598) (lf 1812062219) (lf 1812062219)) (lf 1324087979878400006) (lf 123709085573321) (lf 139104933028053)) (node (node (lf 82814444134824463330082835) (lf 14362001475) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3825639475) (lf 53332287348821) (lf 3162383)) (node (node (lf 119307280507017) (lf 133056611369066) (lf 119307280507017) (lf 119307280507017)) (lf 8389107771) (lf 121510733389981) (lf 3359063)) (node (lf 8117288054694580748428) (lf 15638012103) (lf 136904835670185) (lf 13825605710))) (node (node (node (lf 95117487743115) (lf 16241279011) (lf 95117487743115) (lf 95117487743115)) (lf 15637749897) (lf 118211795902611) (lf 13798705061769037660214)) (node (node (lf 10182981059645553156114) (lf 16913031292) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 9002857885867424759956) (lf 123709622509721) (lf 3522847)) (node (lf 50031738724379) (lf 1135011022429913244) (lf 53332555800657) (lf 3539297)) (node (lf 87971601793174) (lf 120410416455883) (lf 1062978719843958954) (lf 10201096216)))) (node (node (node (node (lf 1597587) (lf 117658213859356) (lf 1597587) (lf 1597587)) (lf 123705863954577) (lf 13758980237) (lf 7315726417)) (node (node (lf 113811198713999) (lf 16912859260) (lf 113811198713999) (lf 113811198713999)) (lf 15906218155) (lf 14564368595) (lf 1711436585663037532)) (node (node (lf 87421443301511) (lf 123159932829786) (lf 87421443301511) (lf 87421443301511)) (lf 136901614297269) (lf 121510733439179) (lf 3326269)) (node (lf 120407194820747) (lf 1745097) (lf 827491) (lf 3539313))) (node (node (node (lf 1122313) (lf 117658348077086) (lf 1122313) (lf 1122313)) (lf 434211) (lf 13893198023) (lf 2007157)) (node (node (lf 936828446616682632) (lf 113262180548666) (lf 936828446616682632) (lf 936828446616682632)) (lf 102816619602099) (lf 12617969311018801217558) (lf 3227907)) (node (node (lf 1253401) (lf 15436914790) (lf 1253401) (lf 1253401)) (lf 103916399648923) (lf 68725718605853) (lf 3342663)) (node (lf 103914654638235) (lf 118211393151111) (lf 128108608413863) (lf 3506557))) (node (node (node (lf 10403029131) (lf 13825064995) (lf 10403029131) (lf 10403029131)) (lf 127005875314855) (lf 123709085524113) (lf 9298262528114529304756)) (node (node (lf 10403111059) (lf 15033172035) (lf 10403111059) (lf 10403111059)) (lf 7852204085) (lf 48934106505241) (lf 3277079)) (node (node (lf 119309428007061) (lf 138554706460786) (lf 119309428007061) (lf 119309428007061)) (lf 8389107765) (lf 139103322218701) (lf 3391835)) (node (lf 8117414157133615890572) (lf 14027399305) (lf 1925227) (lf 1179749))) (node (node (node (lf 95118293082253) (lf 16912449571) (lf 95118293082253) (lf 95118293082253)) (lf 1342104577679573002) (lf 133605092909203) (lf 8121131065)) (node (node (lf 117108525670547) (lf 13825253454) (lf 117108525670547) (lf 117108525670547)) (lf 101717107957927) (lf 136904298930389) (lf 3260709)) (node (lf 50029859659787) (lf 175925887434784) (lf 1585320401323032608) (lf 3342691)) (node (lf 1318945) (lf 129207314800843) (lf 8389501005) (lf 119856968712216)))) (node (node (node (node (lf 4764852231) (lf 126454307012636) (lf 4764852231) (lf 4764852231)) (lf 123705863905425) (lf 15906611405) (lf 7852679251)) (node (node (lf 113810124955783) (lf 113261912113206) (lf 113810124955783) (lf 113810124955783)) (lf 1062952877763674252) (lf 14832836821) (lf 139104664527069)) (node (node (lf 118207768879239) (lf 128657491050586) (lf 118207768879239) (lf 118207768879239)) (lf 136901614280857) (lf 120960977617098) (lf 3440961)) (node (lf 6862900449933387776138) (lf 1876181) (lf 1876195) (lf 3309941))) (node (node (node (lf 110511187370119) (lf 15369224222) (lf 110511187370119) (lf 110511187370119)) (lf 1482915) (lf 5436465229) (lf 112434528969722038816768052)) (node (node (lf 1204243) (lf 15369453626) (lf 1204243) (lf 1204243)) (lf 133603213615283) (lf 118211661586583) (lf 3350935)) (node (node (lf 84628054144109948558278664) (lf 16643981413) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 103366643826858) (lf 105181121517887267174711324) (lf 3408207)) (node (lf 121506572230797) (lf 5436416071) (lf 15503777959) (lf 10470162460))) (node (node (node (lf 11476787339) (lf 14630469667) (lf 11476787339) (lf 11476787339)) (lf 6715398561535624495238) (lf 50033618231379) (lf 991319)) (node (node (lf 14161240211) (lf 15436636262) (lf 14161240211) (lf 14161240211)) (lf 12685058227) (lf 53332287234073) (lf 3391773)) (node (lf 7969714099905612644488) (lf 139100906021045) (lf 139103053652125) (lf 3244381)) (node (lf 1288047087694594070) (lf 8560262142083443769480) (lf 1630362445917470794) (lf 16241524850))) (node (node (node (lf 1171471) (lf 1425475) (lf 1171471) (lf 1171471)) (lf 102815948431499) (lf 8929188018558074372242) (lf 13872496542763149099064)) (node (node (lf 954862087519248530) (lf 133054732320846) (lf 954862087519248530) (lf 954862087519248530)) (lf 101167352135846) (lf 123709622395033) (lf 3162411)) (node (lf 87421711769747) (lf 680003) (lf 123709823844560) (lf 3359083)) (node (lf 2214846489) (lf 8043708269824413548682) (lf 130307900154029) (lf 128653061865496))))) (node (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (lf 6509830173) (lf 6241755211) (lf 1925351)) (node (node (lf 96216999387275) (lf 15033811040) (lf 96216999387275) (lf 96216999387275)) (lf 129204361715851) (lf 7852433491) (lf 136905574121688)) (node (node (lf 47830836387863) (lf 14362124374) (lf 47830836387863) (lf 47830836387863)) (lf 1515577) (lf 9150562459341049888920) (lf 3195187)) (node (lf 120407060603027) (lf 1859779) (lf 1013430876934635680) (lf 3244397))) (node (node (node (lf 10134610055) (lf 10940039198) (lf 10134610055) (lf 10134610055)) (lf 352291) (lf 44535523139655) (lf 134706483585203)) (node (node (lf 7600842271574514024582) (lf 126456051843126) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 96218677297294) (lf 1761367) (lf 139104597409980)) (node (node (lf 100615985488007) (lf 15369764960) (lf 100615985488007) (lf 100615985488007)) (lf 1116994424628641944) (lf 1810525) (lf 3178821)) (node (lf 8043618172539877081226) (lf 47834057990151) (lf 7047274595) (lf 3449251))) (node (node (node (lf 900812294652502150) (lf 138549069316126) (lf 900812294652502150) (lf 900812294652502150)) (lf 1876141) (lf 12396644407632502292552) (lf 139104664576213)) (node (node (lf 3422773267) (lf 138550948364346) (lf 3422773267) (lf 3422773267)) (lf 6863008549520194945170) (lf 118761685827734) (lf 3244301)) (node (node (lf 101715094462613) (lf 133056342933606) (lf 101715094462613) (lf 101715094462613)) (lf 1548349) (lf 139103053766869) (lf 3162451)) (node (lf 121506572181645) (lf 99135754527527676485877768) (lf 13282196222757368004680) (lf 12483428410))) (node (node (node (lf 7453250302387237781643) (lf 15436374118) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15637749927) (lf 102158438002440724053245970) (lf 843863)) (node (node (lf 29138736029715) (lf 16643981379) (lf 29138736029715) (lf 29138736029715)) (lf 12685058197) (lf 119311441764505) (lf 3440927)) (node (lf 1269787) (lf 139100905906333) (lf 9298154428528259072156) (lf 3473761)) (node (lf 88521357615247) (lf 58829174300683) (lf 15906726091) (lf 10939990040)))) (node (node (node (node (lf 1335435) (lf 10469531676) (lf 1335435) (lf 1335435)) (lf 123705863954589) (lf 14027432139) (lf 1892527)) (node (node (lf 113809185431687) (lf 15704899690) (lf 113809185431687) (lf 113809185431687)) (lf 8633913990596238000266) (lf 5973385237) (lf 136904768684216)) (node (node (lf 87421443301523) (lf 133055269191766) (lf 87421443301523) (lf 87421443301523)) (lf 8120639513) (lf 1558296054712647706) (lf 3391803)) (node (lf 102815008776339) (lf 1679555) (lf 8634112179769926238370) (lf 3457393))) (node (node (node (lf 13355901063) (lf 10603749406) (lf 13355901063) (lf 13355901063)) (lf 1400995) (lf 1504246261309030414) (lf 134156727763122)) (node (node (lf 114908697043081) (lf 138550679928886) (lf 114908697043081) (lf 114908697043081)) (lf 32439284424723) (lf 5839151175) (lf 3162371)) (node (node (lf 6715326495144419672198) (lf 136354475212896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1414163272303001626) (lf 53332555816989) (lf 3342661)) (node (lf 85837127663781805736280084) (lf 127008023060679) (lf 15638257891) (lf 3391869))) (node (node (node (lf 5033287691) (lf 12483584058) (lf 5033287691) (lf 5033287691)) (lf 100617059377319) (lf 114912858284177) (lf 139104933028021)) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (lf 7852171315) (lf 53332287348809) (lf 3424531)) (node (node (lf 119309428007063) (lf 136355146301546) (lf 119309428007063) (lf 119309428007063)) (lf 33539064504349) (lf 139103053766813) (lf 3424599)) (node (lf 8117414157133615939732) (lf 13490512009) (lf 1117020816129425608) (lf 14362476630))) (node (node (node (lf 112709673787531) (lf 16241680498) (lf 112709673787531) (lf 112709673787531)) (lf 1044936279962468488) (lf 133605361361107) (lf 2039929)) (node (node (lf 86321931657363) (lf 117661569302606) (lf 86321931657363) (lf 86321931657363)) (lf 1499191) (lf 136903762043081) (lf 3178789)) (node (lf 32437673615379) (lf 1135011022429847708) (lf 53332555800609) (lf 3162467)) (node (lf 87971601793166) (lf 113813212455051) (lf 1941613) (lf 13087473688)))) (node (node (node (node (lf 873787397950750854) (lf 119857237147676) (lf 873787397950750854) (lf 873787397950750854)) (lf 88521223381137) (lf 14832771277) (lf 202317388120144)) (node (node (lf 96217938911371) (lf 102266795671606) (lf 96217938911371) (lf 96217938911371)) (lf 12684992653) (lf 14832804051) (lf 1711436585663037500)) (node (node (lf 100615985504407) (lf 14630559834) (lf 100615985504407) (lf 100615985504407)) (lf 101717107875993) (lf 121510733439131) (lf 3350935)) (node (lf 120409073901723) (lf 1876169) (lf 860261) (lf 3539315))) (node (node (node (lf 84122371432583) (lf 119857371365406) (lf 84122371432583) (lf 84122371432583)) (lf 160535408967714) (lf 936862535504150670) (lf 68727329415221)) (node (node (lf 936836693155233932) (lf 117660227125306) (lf 936836693155233932) (lf 936836693155233932)) (lf 100617462112403) (lf 119311441748167) (lf 3260675)) (node (node (lf 31337759301653) (lf 15705350250) (lf 31337759301653) (lf 31337759301653)) (lf 103916399583387) (lf 68725987057749) (lf 3408201)) (node (lf 121506840682651) (lf 127008023044231) (lf 15504007367) (lf 3539325))) (node (node (node (lf 11476770955) (lf 13825761358) (lf 11476770955) (lf 11476770955)) (lf 100617059360903) (lf 1008921229322191048) (lf 9298276040562678857908)) (node (node (lf 12013723795) (lf 15033983072) (lf 12013723795) (lf 12013723795)) (lf 7852236853) (lf 66526963769429) (lf 3424537)) (node (node (lf 119309428072601) (lf 138555109113976) (lf 119309428072601) (lf 119309428072601)) (lf 8389107741) (lf 123709890863261) (lf 3473755)) (node (lf 1302559) (lf 15638143177) (lf 59930565173323) (lf 1876112))) (node (node (node (lf 112710479126669) (lf 16912769148) (lf 112710479126669) (lf 112710479126669)) (lf 1342130965958639626) (lf 133605361344659) (lf 8121032793)) (node (node (lf 99516339658901) (lf 15369617486) (lf 99516339658901) (lf 99516339658901)) (lf 101717107957911) (lf 123709622493337) (lf 3309861)) (node (lf 50031738740763) (lf 1597507) (lf 1585320401054597152) (lf 3359079)) (node (lf 18144022470681) (lf 120410416439435) (lf 13429788191944845590604) (lf 123155503644696)))) (node (node (node (node (lf 9597689991) (lf 128653330300956) (lf 9597689991) (lf 9597689991)) (lf 725166411895472272) (lf 14832738445) (lf 7718330451)) (node (node (lf 113811198828687) (lf 117659958689846) (lf 113811198828687) (lf 113811198828687)) (lf 96218744414351) (lf 16443449557) (lf 139104664527037)) (node (node (lf 118209782161559) (lf 133055537627226) (lf 118209782161559) (lf 118209782161559)) (lf 136901614182553) (lf 990912328639266970) (lf 3473729)) (node (lf 8043492070650799079562) (lf 1026937276964864194) (lf 1908965) (lf 3342709))) (node (node (node (lf 92919001391241) (lf 126454441230366) (lf 92919001391241) (lf 92919001391241)) (lf 1417385) (lf 53331750412361) (lf 112434676543674628493180980)) (node (node (lf 1543675923) (lf 126456320278586) (lf 1543675923) (lf 1543675923)) (lf 102816619585683) (lf 118761685926086) (lf 3482023)) (node (node (lf 84628054252200188107210772) (lf 16644874360) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103366643826842) (lf 123709890978005) (lf 3457359)) (node (lf 121508719730843) (lf 5973286983) (lf 1044962122311188646) (lf 10604380190))) (node (node (node (lf 13624270987) (lf 14631067738) (lf 13624270987) (lf 13624270987)) (lf 8486285992611741450374) (lf 63228026200147) (lf 991287)) (node (node (lf 14161436819) (lf 15704342595) (lf 14161436819) (lf 14161436819)) (lf 16443154611) (lf 66526963769369) (lf 3490077)) (node (lf 7969822190145161576596) (lf 103916399599773) (lf 9298167940976811344076) (lf 3318163)) (node (lf 1288047087694594062) (lf 1663051) (lf 1630362445917470762) (lf 16644178040))) (node (node (node (lf 43432789794827) (lf 1597614) (lf 43432789794827) (lf 43432789794827)) (lf 129205167038635) (lf 8929206032956583854226) (lf 136905641238745)) (node (node (lf 954862087519273109) (lf 136353267253326) (lf 954862087519273109) (lf 954862087519273109)) (lf 101167352135830) (lf 136904298930329) (lf 3244331)) (node (lf 87421711769739) (lf 811075) (lf 1013430876934635680) (lf 3391851)) (node (lf 53328528793625) (lf 8634004080183119200394) (lf 139104127393965) (lf 133051108442136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10aa4acc471097d 0x24bc47f895b8882 0x257e1e8839e92bb 0x1dda4b0c6691159) (w 0x1ee437147778f72 0x7744b1c7190dc7 0x259e26f87fa92cb 0x8044b4c17703b9)) (q (w 0x25ae4908845118a 0x25b6494865b125d 0x24a2391c6c30e45 0x1e924b3c94912ce) (w 0x5dc45d47a58f4e 0x25c6278839e92df 0x22fa4b9c2010aed 0x1d824bac91b02ee))) (q (q (w 0x196c4b049778dc6 0x252432f88a692c3 0x1ee4386496192c2 0x25e632d88928e1b) (w 0x98c17f497b911a 0x25fe32d888c92fb 0x14724c0c65b1251 0xc1c17f43f587ea)) (q (w 0x261632f88a89307 0x257a4c3c4710a39 0x196c4a24989881e 0x26363dc878a9317) (w 0x112e225844f073d 0x113e3ef865b0fb1 0x1e1a376c6c30dd9 0xe2c2fb872b0f42)))) (q (q (q (w 0x1e1e160833c8bef 0x23124c7c65d1125 0x131a4c8c8bf0cb6 0x19744854993823a) (w 0x199c48849958cb6 0x77a4cbc9951292 0x266e100899982ee 0x2676449865d1105)) (q (w 0x267e32e866b1159 0x267c488865f113d 0x268610087d2933f 0x268e11882c5002d) (w 0x1c124d2c21503e1 0xacc37787058f52 0x4ac0f949a7846e 0x26ae17286569353))) (q (q (w 0x131a011c023008d 0x131a4d6c3c907a2 0xb6c16349af8b7a 0xa4414a86a69363) (w 0x26d638687189367 0x16042c184951311 0x1a3a4dbc5230a42 0x13f42c249b989e6)) (q (w 0x1ebc3d887629377 0x26fe08c81f0937b 0x220c4e0c11903d9 0x46444f49c39052) (w 0x5a4e2c1ed022e 0x25c4e3c8cf10b6 0x272e36287ac9393 0x1c844e6c76b0ed1))))) (q (q (q (q (w 0x1cfe3c8873e939f 0x15d23a0c76b0e81 0x1ec438d49d192ee 0x62c00b49d38f5e) (w 0x1ee43a949d5830e 0x1c424ecc76113af 0x1ec438749db8d82 0x276e4ed87588e1f)) (q (w 0x217e469885f002d 0x5a4eec9d70f59 0x5a4efc87711da 0x5a431c86311ae) (w 0x1cba427c8b3109e 0x278637c838b0d7a 0x15542a8844d073d 0xe7a4f1c5810b0a))) (q (q (w 0x25c24f2c5550aa2 0xda4353497189ce 0x91c12485a10b46 0x68c00681a093cf) (w 0x68e224839e8343 0x27a600880150339 0x27ae0c88195002d 0x27b61c183850a39)) (q (w 0x1d3a4f7c2a9065d 0x1ee43a6474f8f4e 0x23fc32f889c8e9b 0x20ac335883493e3) (w 0x226c426801693e7 0x27d612c8304909b 0x1d824fbc54b073d 0x1ec43d7474d8e9a)))) (q (q (q (w 0x1b0636086ea93f3 0x1bc2375c2670495 0x27ee11b870b0f56 0x216e484885b0495) (w 0x1a9a4fec7270715 0x92a4ffc5a10b46 0x211243bc94310ee 0x2112500c8350cba)) (q (w 0x1be2501c82b0cbe 0x1cbc35ec2370d7a 0x7ba169c38b05a6 0x43c0f646f9812e) (w 0x19043454a05831e 0x168c32286ea940f 0x1bae116868b0d1e 0xcf2504c5a30c59))) (q (q (w 0xd12505c33f00c2 0x28360c981ef00ba 0x130a507c19703e5 0x8c41824a1188e6) (w 0x63c42f4a13845a 0x7ca42fc1970326 0x285e0c98a15812e 0x28661c083850991)) (q (w 0x286e451865f125d 0x1cea50ec6410c59 0x6440f649cb9396 0x28863dc873a943f) (w 0x28962178a238ec2 0x1a1a513c7b10ea9 0x1cfc3744a298c82 0x12940e480fc9457)))))) (q (q (q (q (q (w 0xfdc28e41c985ce 0xd341a58824945b 0x22fc1a5881c945f 0x20841a588c29463) (w 0x20241ab88949467 0x27ee4fd8310946b 0x21fc00b4a37927a 0x284c00b4a399096)) (q (w 0x6ec07e4a139432 0x5a51dc0d1094a 0x18aa42bc8cb10ae 0x130a51ec59d0b46) (w 0x29062738a3f88da 0x243a521c22d04bd 0x2072522c6670cc2 0x291e45f883f02d2))) (q (q (w 0x29262cf85a30d11 0x224a35fc6bf0f1d 0x24523c7c88309a2 0x292e40c89310a6a) (w 0xc92526c7b90ef9 0x2c2192c3270482 0x7b202bc05700ba 0xc8a193c1190416)) (q (w 0x1a6a527c23f048a 0xe142604a518be2 0x274c1ba4a538702 0xf7613583dc93a7) (w 0x29560948123002d 0x295e16d82e1067d 0x29661ba89b5065d 0x1bbc52dc7a90d5d)))) (q (q (q (w 0x1f4252ec2370006 0x217e0cb885f0116 0x1abe35886af0005 0x1e32358c77d0bc1) (w 0x1b14358477d93f2 0x297e31a86968d63 0x1a5a530c19110c5 0xc2c4004a638be2)) (q (w 0x26d41984a658612 0x65c29049b586ea 0x29a62f8869494cf 0x1c4a535c5f10bb9) (w 0x16742c846c38d86 0x1c343d645918466 0x29b61ab86988e27 0x1cea537c0910fa5))) (q (q (w 0x1740f7473b931a 0x151c4fb498d80c2 0x27de24f86528a8f 0x8dc3a387a90ddd) (w 0x29ce28b834094e3 0x1dfa3c0c7910f01 0x128c355477f8f62 0xe0c1c285248f23)) (q (w 0x1c9c3d4874694eb 0x27404f8a388e8f 0xeb4271839e813b 0x131a04fc4c90986) (w 0x149253bc4e9075a 0x25f45214a7988e2 0x29ee2a0839e92fb 0x29f601680310991))))) (q (q (q (q (w 0xe7a53fc49d073d 0x13a41cf4a81893e 0xed42644a8389c6 0x2a1e06e81a4950b) (w 0xca2544c4fb073d 0xb9432a4a8b847e 0xda2546c6870d1e 0x14fc53d4a8f85ba)) (q (w 0x170431a86869523 0x2a5616d83209527 0x1a1c345826b0ba1 0x68e22681a2952f) (w 0x1f9e3f787e7002d 0x1b1636287ad0d35 0xe2c0018a5b0e4d 0x183c305858e94b7))) (q (q (w 0x1a8417486569533 0x130c24b85809537 0x8e611c8016953b 0x2a7e34385a31519) (w 0x7ba550c3d3073d 0xb041824aa3810a 0x161420b8580954b 0x2aa61608344954f)) (q (w 0x16024f0c9e1046d 0x1fa2555c58307a2 0x7ba556c8790612 0x163a557c085042a) (w 0xe642b2458f8b3a 0x1dac3c945638ac6 0x2ac623884c28acb 0x264a559c2150f85)))) (q (q (q (w 0x128c315499392e2 0x2ade2378521156b 0x281255ccaaf0f85 0x150c3544a058426) (w 0x1a1c135868a9577 0x13241e584c2957b 0x2b063548894957f 0x2b0e20b841f0169)) (q (w 0x2b16092812d002d 0x2b1e0ee89770ae5 0x29e428e81670a4e 0x10442904ac988e2) (w 0xcd40ce4acb8a4a 0x41c0ee4acd81b6 0x2b461608632959f 0x296a569c7b10dc9))) (q (q (w 0x18aa1f2c3e107ca 0x13ac2614ad58b1a 0x147403183fe95af 0xd5c1ba4ad98a42) (w 0xb7c313865295b7 0x160410d845895bb 0x2b7e1cc83950afa 0x1434362c6c50ea5)) (q (w 0x10b4511857095c3 0xf3c0234ae38882 0x1d52572c269004a 0x14444b4875595a6) (w 0x13dc1cf4ad382ee 0x13d45444ae789fa 0xf8c0b585109513 0xb7c174833c95d3))))))) (q (q (q (q (q (q (w 0x2bb64bb857695d7 0x11a577c16903b9 0x2bc605d80b7003e 0x15ca579c52d0a21) (w 0x2bde2878af593b2 0x1da257cc21103e1 0x1bdc11b45658aca 0x2bee160862c8def)) (q (w 0x2bf62e184450c2d 0x7a257fc4711109 0x10aa580c0850422 0x2c162bb8b039446) (w 0x21e2583c21d0f85 0x2c2e4468b098cd2 0x185a586caed03b9 0x81c4044b0f8882))) (q (q (w 0x20a40bf88089623 0x19a589c1ff040a 0xa245544b1580d6 0x2c662208576962f) (w 0x220a58dc0850f85 0x7fc3f44b1d8cce 0x2c863218978963f 0x21e2591c7630ae5)) (q (w 0xd8c4044b258cbe 0x14b42978895164f 0x2232560c52d1582 0xc5c1814b298cce) (w 0x2b02596c2531657 0x11042ba4ac18a4e 0x1cbe397838a965f 0x21ea598cb291105)))) (q (q (q (w 0x11443e14b33869a 0x12fc2728978966b 0x18241dc8b1d111a 0x1a6a59bc88d10fe) (w 0x21ec1a8832f0e26 0xaa406d80170336 0x21fc4ea880902ce 0x25dc0ee49d59096)) (q (w 0x2ce63918ada92ef 0xd444044b3b8eda 0x139409684c2967b 0x196c334889310f2) (w 0x12fc01784c2967f 0x2c7459f888c9683 0x15ca59bc88d166e 0xd441974b3b9676))) (q (q (w 0x185c2b28570967f 0xd4419e887a9687 0x1cec30b4b45868e 0x2d26220895b168f) (w 0x12fa59bc607166d 0x132c5a5cb410772 0x182444084410ae2 0x1ec43b18b1d10fe)) (q (w 0x18ac31a86950f5e 0x2c325a6c88d112a 0x1fa441481ff02ee 0x132c27981010256) (w 0x2d3e43d84bf0992 0x2d46018802f0605 0x14b42f785e51699 0x2cdc1cf85f9112a))))) (q (q (q (q (w 0x2d0a5a6c88b10fe 0xc6434484cb0b82 0x13ac54b4b53952e 0x15f25abc97916ab) (w 0x2d6e58e8b5989d6 0x290a5aecb551639 0x2d6c4bc4b5f805a 0x223420c841d16b7)) (q (w 0x222c43f8b37073e 0x2d7a5a6cb4d110e 0x2d7e17e82ff0482 0x104c5a6851d1109) (w 0x21fc59b839f083a 0x92a59bc6071116 0x2d3631382b916a6 0x1bac3b184cb0ae1))) (q (q (w 0x1ebc18c87b105fa 0x18d432286950496 0x22042208b4d0c5a 0x222c42585e50c12) (w 0x15d22f2cb370bde 0x80428787af93b2 0xc6c3f44b4d82ee 0x14b42f28b0a96a7)) (q (w 0x17962fc85fd112a 0xe7c2fec46b1639 0x2cdc43f888b0bca 0xd0443d45e5911a) (w 0x22342f289789617 0x11c458e45e5910e 0x2cdc2f2888516c3 0x10642be45e5911a)))) (q (q (q (w 0x13ac1cf8b63883a 0x2cdc2f28b1d08d6 0x1796446888b10fe 0x1fa259bcb070a0d) (w 0x1ea43934b65843a 0x25e2393c38b0ede 0xbfa2f2c88d0bca 0xae43164b6781b2)) (q (w 0x2d4c43c4b698c8a 0x2dae3358b5389a6 0x1a52395c72b0715 0x1df434a4b6d8ce2) (w 0x19dc339877d8c2e 0x179630385e496df 0x2c24599c2c11665 0x1da43b587b50d32))) (q (q (w 0x14b431a8633111a 0x15c43158641112a 0x22042208b4b0996 0x2254296887f0c12) (w 0x20a25b8c62b0c82 0x4ac0b38b13161a 0x2d3c2648b170202 0x132c42583b9002e)) (q (w 0x21fc5a584f30fd2 0x2c4e446866910f2 0x1dac3908b3306e9 0x132c29685710ed2) (w 0x2d2c27987e90412 0x1c841ba4b3390fe 0x1da4353876b068e 0x8245998577112a)))))) (q (q (q (q (q (w 0xc0c18283070d06 0x21e45898a7d025a 0x132c44685e50cd2 0x21fc5a584f30fd2) (w 0x2c4e30488810882 0x7fc586817710f5 0x48c06a8829068a 0xee4264810101ae)) (q (w 0x13cc3f48b13000e 0x22045a584410996 0x21fc5b886090bd6 0x2cce1a6832c9627) (w 0x15d25a7c6410d49 0x2c7c4144b718ec2 0x5c52a8113163f 0x2b225b9c87f1096))) (q (q (w 0x27ac26488290202 0x2d2c265884b0772 0xc1c56d49eb90fe 0x27ac53e812d0606) (w 0x814446866910f2 0x21fc5a584f30fd2 0x15c43b4876b0e42 0x22045a584410996)) (q (w 0x151c40488950c12 0xfc428e85270a9a 0xe7c58988851596 0x2d2a3b4c88b10fe) (w 0x221c27589eb8c12 0xbfa3b4c87f0ed2 0xc6c1814b138d06 0xc6437582fc96eb)))) (q (q (q (w 0xdc05946eb8496 0x2de651a869896ef 0x2dee2be85571469 0x105c2c0820f1469) (w 0x150428e4b7b96f6 0x1da458e4b7d87e2 0x99c2e84769911a 0x2e0631a869896ff)) (q (w 0x1f0a5c1c21b0f85 0x2e1e2be8b8588a6 0x14425c4cb7f0605 0x47c2844b8b82ee) (w 0xe2a5c6c4bf0992 0x1624315472d8e5a 0x18cc16f8656971f 0x80c1ba4b918c56))) (q (q (w 0x1da44bc4b93861e 0x13ac5a54769911a 0x5f40458016972b 0x1f0c0bf8a5503e2) (w 0x81c4e188291012 0x21fc42581f50402 0x2c9c43d4a55894e 0xe2a593c17702d6)) (q (w 0x28942bb47478e8e 0x21fc27289ea944b 0x1d663b5875893d7 0x1da63b489eb1661) (w 0x2a5a4f5c19b0a49 0x1da44bc4b979116 0x15443524769911a 0x14b435288949733))))) (q (q (q (q (w 0x12742c24b9b8a4e 0x27943524b9d8b06 0x2e861d984be973f 0x7c23b4c6070ed1) (w 0x224a5d1c1ed00b6 0x222c312897f16ba 0x97a5aec88d0ed2 0x97e17f830504c6)) (q (w 0x2d5a5d2c1f31051 0x2d5e445888d0c4e 0x1d4c3dc87ad16f1 0x2254404816b0a1e) (w 0xc14018825e8ea7 0x20a4095825f898e 0x212c33488790ea6 0x155c293888d08b6))) (q (q (w 0x21fc235839f0aaa 0x2d5c31686351116 0x2d743b488851662 0x1d4c275897a8ea7) (w 0xe8421747539662 0x2b1414086ea8f73 0x224c43c864504be 0x222c425865b0cd2)) (q (w 0x160a12fc88d10fe 0x13ac4bc4281970a 0x11ac1cf8753170e 0x1da443f888b1662) (w 0xb417e46eb911a 0x2d84375475385fe 0x15f2375c88d0ed2 0xe1c2c8484b966a)))) (q (q (q (w 0x8e13280228b23 0xb2a132c2330b1d 0x8b412e42cb8462 0x11ee1c2847a84bb) (w 0x19522c7c5a30ca5 0x8cc2c946538b46 0xb2611882c88b27 0xa2a23fc38508fd)) (q (w 0x8bc147428b845e 0xa36117828c851f 0x11e21fec38307f9 0xe1423e4479870a) (w 0x986116826088fb 0x19421dcc3810771 0x8c416346518b46 0x19562d189aa858f))) (q (q (w 0x100232bc5a30cad 0x168430244018706 0xffe1c183fe8c0b 0x26221fdc38307f5) (w 0x167c2e749898706 0x17462cf85d08b9f 0x18022e9c59f0ba5 0x168430146018b42)) (q (w 0x26ae11889b08c07 0x27da04cc0990139 0x8cc54c409d8b46 0x27de2d18adc9363) (w 0x9da54cc4a31535 0x166c31f4277844e 0xeae1bc83aa8c7f 0x171a1f5c37b07d5)))))))) (q (q (q (q (q (q (q (w 0x166c31e45978b2e 0xace11482b28b8f 0x119a112c2250499 0x89c13a424d86fa) (w 0x119e115858a84eb 0x2cb22c5c1131481 0x8a44d3463d8236 0x269e4388a368453)) (q (w 0x27a51bc55315bd 0xdec1f2409f9432 0x1ae635c800287cb 0xa35dc6bb0005) (w 0x1ad400146b38d66 0xe35b80028d6b 0x8da066c6cf0199 0x1bc411b46b78dde))) (q (q (w 0x1bbe37982368d9f 0xb6211bc6f5046d 0x1ca41c542d98e12 0xf1e39b83c68717) (w 0x1b72336c7a30cd9 0x1e9c36b46dd8f62 0x3363d380cc8daf 0x1b6236fc76b0dbd)) (q (w 0x1c9437046d98e4a 0x1bc63d4876e8dc3 0x1b32379c7a90e61 0x1ea437e46cd8f52) (w 0x1bf63d587708deb 0x1aca383c7ab0e0d 0x1eac36746b38f56 0xe2e3d5838a8d9f)))) (q (q (q (w 0x1bba35ac7a10d69 0x1e8439546ef8f42 0xe3c480028e13 0x1b2211bc789046d) (w 0x1d7c3a246c98ebe 0x1ca63af87488e4b 0x1cb235cc75f0d71 0x1c5c365472b8ebe)) (q (w 0x1c0e38b87028d97 0x1aea38ac7170e29 0x8b400b46bb8e2e 0x8f611e8016845b) (w 0x5a119c233002d 0x8c400b422f845e 0x8ee11d80168463 0x5a38bc851002d))) (q (q (w 0x219c00b472d904e 0x1cde43780168e63 0x5a3a2c807002d 0x21ac00b474990e6) (w 0x5e3e080168ebf 0x92a004c0090495 0x4c125400f801e 0x92e429824a8027)) (q (w 0x119e2ca837f08cd 0x164a3b5c38704c9 0x16744d845938b3a 0x1dc624c89f68edf) (w 0x8ca3c4c5a31531 0xddc38b4233870e 0x92e46c824a8e2f 0x1cc2396c8310e59))))) (q (q (q (q (w 0x239439b473191ba 0x1d1640887448e6f 0x1d7a3a4c8e90e91 0x1f2c00b475f91c2) (w 0x8c41db847a802f 0x181c37547a181be 0x1e8e513873c8dd7 0x26aa3d3c16d167d)) (q (w 0x99431547a985ee 0x2c843d5c6eb10fe 0x21fc445839f111a 0x222c1cf888d0bfa) (w 0x1c4c34b45fd90fe 0x2411847b1865e 0x2e0c40447c1801e 0x201e55988288f97))) (q (q (w 0x2022413c34b06e9 0x155c287885182da 0x37c31648538a4e 0x2e5c275886788f6) (w 0x21fc132897b0f56 0x1eae37585fd0732 0x1e9c43d82c11611 0x221444687b70d86)) (q (w 0x18cc1548641112a 0x1eac4bd887f04ca 0x155c4048a690dd6 0x225431a888f0a4e) (w 0x1bac3d5897b0c82 0x2d2c58e47a78bfa 0x22343d3857d0892 0x2c72224c5fd10fe)))) (q (q (q (w 0x223422487a789d6 0x2cf434c444992f6 0xa32435c5270aae 0xa441b8486f80c2) (w 0x59c554833f10e7 0xcfc030819e91b3 0x1a641a38b7b168a 0x236428789d70f5a)) (q (w 0xcfc148828c91b3 0x3406e83451363 0x19a446c887893ef 0x225422d888513ee) (w 0x23662ab88090a4e 0x21ac3d689d710a5 0x116c44288d910f6 0x19143208b87112a))) (q (q (w 0x1bac2fe888d12f6 0x1eac22486270c6a 0x11243d3897a8893 0x103c5ad4449911a) (w 0x2d842a0888d0a3a 0x112644684490bfa 0x7d40838aef0f95 0x1e9e24b8ab48bfb)) (q (w 0x1eae31684990c65 0x10c4429ca2b03bd 0x23660b381ee90d7 0x16be4ce85af0d0d) (w 0x16dc25f49f7894e 0x1e9c4fbc9f71106 0x290624e84970946 0x2a662718a891339)))))) (q (q (q (q (q (w 0x27de445887f13ee 0x10ac39e877f14d5 0x220c25f83a11537 0x225444984390cba) (w 0x127c32386430afa 0x2b6444283e313ee 0xe7c520888f084a 0x1bac224887f1116)) (q (w 0xa6430249f78b12 0x2e64562c6a9156b 0x290454c884a95bb 0x220443f888b073e) (w 0x20a24fbc44913ee 0xb04095887b12d2 0x1d0c376865f10f2 0x130c1d081010856))) (q (q (w 0xf8c32e8883097e 0x224c4408ad9110a 0x7d42be84390c86 0x1eac520849f0b02) (w 0xe7c22489f70c56 0x1bac447887f1116 0x18ac24f857d166a 0x222c1cf8a4113ee)) (q (w 0x144a4fbc44910fe 0x12642d74a998eaa 0xe7c4fb849508d6 0x16be224887f1116) (w 0x28bc2f8853515c1 0x2b7443d8809112a 0x19ac43c82c1146e 0x220c447888107c6)))) (q (q (q (w 0x16bc3d58b351482 0x125424c88850afa 0x27dc22d846f08d6 0x21fc445839f1482) (w 0x14422d7c6eb0892 0x14d40b6869b13ba 0xe8c52d49f786a2 0x96c11643a7874e)) (q (w 0x2b7e29a8ae89483 0x144c2ee845b171d 0x2cb65598aa69643 0x275c3d683570d35) (w 0x17c4596882915d2 0x2cb62ab88090a4e 0x16242ee4b35970e 0x1eb45c88b3d949a))) (q (q (w 0x28d4570869b08b6 0xe6444585270aae 0x1b145744b3f8d26 0x1a4c4048a350a6a) (w 0x223c59a85ae8d8b 0x18344404b358dd6 0x2cd62248b35168b 0x2cfa5abc0d908f5)) (q (w 0x16243194b3f8be2 0x119c35d877496b7 0x20403f81030eeb 0x1e040ef81dd14d6) (w 0x7dc3ad87570dda 0xf8c29a816b15d2 0x114c10d858296bb 0x20243e18b618aae))))) (q (q (q (q (w 0x2d763f48b5d16f3 0x212443e899d09da 0x2d725bdc88f0c32 0x212443e8b7b09fe) (w 0xa325aec88f0c32 0x9c45544b7b80ba 0x14442f08aad02ce 0x1c8c4eb8a4d15b6)) (q (w 0x80c34d87b70f5a 0x2cfc27f87e906ae 0x17c44fb887b0a6a 0x2cd42d78281111e) (w 0x223c1f18ab30dd6 0x16bc59a8b5d1052 0x2de437584490b4a 0x1b1441442818b5e))) (q (q (w 0x11241408b448d8b 0x2ab61f18b448503 0x28e259ac6bb0e95 0x2cfe00780130012) (w 0x2e1a5aec45b0c5d 0x2c1c2c14b798aaa 0xe645bc8507170a 0xa0444a85af0aaa)) (q (w 0x6ac0728228960f 0xfa413a8069065e 0x202423385dd0bbe 0x86c37886f50d92) (w 0x1f0c18686b70dee 0x1dfc38c83750cd6 0x1b9437186dd0e1e 0x22240838b2703ba)))) (q (q (q (w 0x201c0fa83471092 0x15f42c184ff0fd2 0x2d3c35485ef0832 0x18644418b070c82) (w 0x223c20184490b4a 0xa0444a85550dd6 0x17fc43740e58b5e 0x1554355833f067a)) (q (w 0x1bd600381a487d3 0x296a437cb850b5d 0x6c08184850b8a 0x1444289867d00fe) (w 0x275c3d281df03ba 0xdd438c871d0dc6 0x1aac31a8347164e 0x2224445887f173e))) (q (q (w 0x1554201884910fa 0xc3c2d78281112a 0x275c5268b20960f 0xd1c34f83750e32) (w 0xb041f4469f8bde 0xaa422d8b5a87d3 0x293419785130bba 0xdd438c870d13ae)) (q (w 0x21e41f4887b0696 0x20240b5869f0cbe 0x220458385ef1706 0x7d42658aad0c1a) (w 0x223c224830f0b06 0x15f427687e91126 0x22542d7855510de 0x201c37580e50502))))))) (q (q (q (q (q (q (w 0x16bc2aa886f0b06 0x2d621f4c281112a 0x3941f48b4f0832 0x16bc14088950aaa) (w 0xb0c09082fe81cb 0xfa615489828503 0x66c17e825b1471 0x1dfc2ee469f8582)) (q (w 0x160c1cc8b36900f 0x221443785410afa 0x20224c1c5af01ca 0x29ac5c187851672) (w 0x4b451c478583ea 0x16243c24aad824a 0x223c44588951722 0xe8430a842a8f0b))) (q (q (w 0x4042c484c90bba 0x20a456681dd0c66 0xedc51c461582ce 0x18540f281910992) (w 0x288452687a50cfa 0xdd438c871d0dc6 0x1aac31a8347036a 0x104c4408785173e)) (q (w 0xc3c1ef83f307da 0x11c43f48acb0a3a 0x7d4265898309da 0x222c43f85830afa) (w 0xe6422486eb111e 0x16bc07288850a82 0x21ea30ac86f1126 0x202438ec34d031a)))) (q (q (q (w 0x27823c2cadb06ea 0xd3434d86970922 0x1a7c440887b0746 0x212443e88890c1a) (w 0x12d43c28307061a 0x1b8c4fc874f0e32 0x41c56786e50dce 0x148c22d847702ce)) (q (w 0x18d4315469f8a3a 0x29ac51a85890d2e 0x1f0c3bf89f90436 0x2b2c0b38acf0dca) (w 0x21be44a85f103ea 0x260e16089b11551 0x1a5c378849113f9 0x119c1d1834d0d36))) (q (q (w 0x27e43a78a6b096a 0x17f437286e70efe 0x17c4201887d1112 0x260c43d45fd820e) (w 0x21bc22d851b0bfa 0xf7c1f983ed1102 0x21e455988290d3e 0x223c30c85f10cd6)) (q (w 0x7d444a84030b4a 0x15042be84cb0b06 0x2e142be84ff0fd2 0x103c28e451b8a82) (w 0x17f62a08b5908e2 0xef42ee8427088d 0x1c94378861708ce 0x1a2437b86b70b82))))) (q (q (q (q (w 0x12d41ba8307061a 0x1dfc3a786bf0e32 0x1b9437386e90dc6 0x109e0fa8107159e) (w 0xda412d83150605 0x6540cb81e51472 0x19ac43c84271052 0x59c26584ff0fd2)) (q (w 0xd1c0da845b08ee 0x147429185830afa 0x104c20c85ff0d52 0x146c5a786410bde) (w 0x150430a85fd1106 0x212444480e5110a 0x1bac44786190ad6 0x16bc20184490b4a))) (q (q (w 0x6d623a84c881cb 0x2242213c3b70991 0xf92223c0e50cb2 0x1e8c28643e588ca) (w 0x146e1d0842a8893 0x10aa223c4471125 0x17c41f186951396 0x185632c88928b5f)) (q (w 0x201c39e469f9122 0x128c24e8a968dd7 0x111c43f888b073e 0x17c41f18ae08de3) (w 0x183444788810e4b 0x16cc25f47a38c0e 0x28d43d148079106 0x1186403889508c2)))) (q (q (q (w 0x1a1a3d1c6631105 0x127429386f108c2 0x154c25184970aa2 0x222c1cf853f110a) (w 0x111c072889110fe 0x1bc63aa850e88c3 0x10c2403c12b1051 0x1cec215486f8e7e)) (q (w 0x854362473b8c2e 0x260e28d84be8d8b 0x185a4d8c101098d 0x7c24e5c6a50bde) (w 0x35451c4ab38116 0x28e2570c4c31682 0x147429080d500c6 0x11a4583c4c31682))) (q (q (w 0x26fe10989be9643 0x28e22fac5f513c1 0x1a5a4f0c1950322 0x17c430b4b3793f2) (w 0x13d423085809673 0x21fc445839f088e 0x2de622c857c96b7 0x1934562cac50d49)) (q (w 0x22325cbc895171f 0x22443038b998cc2 0x1b125d3c0e5173f 0x220422c8a370be2) (w 0xe7c27a84610afa 0x2d6c223887f1116 0xe7c2238461172e 0x2e9c447887f1116)))))) (q (q (q (q (q (w 0x13d4230884b110a 0x21fc445839f088e 0x13d459087a28d8b 0xe7c23086c5088e) (w 0x394448887f1116 0x11861ef851c888f 0x1b160b585350a1d 0x1322425cb85088d)) (q (w 0x179455a4b5b8056 0x191c2938b9b0d52 0x2ad643f888b073e 0x324126801d1669) (w 0x1434288842d04e6 0xf8c2f1842b10f6 0x18bc44785890582 0x21e423587690c56))) (q (q (w 0x293432f899d0cba 0x15c43b08a2113ae 0xe7c2408647156a 0x212443e888b10fe) (w 0x2cd622088911126 0x47c0958b1f1609 0x110425f84c30742 0x131c3d08304972f)) (q (w 0x1e860958ba3135e 0x59c593807303a1 0x275c09685131472 0x15dc1d08761098e) (w 0x1e844148201160a 0x21e45cb845b08ea 0x149c29788090cbe 0x25fc1cc844110fe)))) (q (q (q (w 0x26be44283e31126 0x1d2c1d583890499 0x13406486bb0e6a 0x256c2868511003a) (w 0x1d8451089d7172f 0x26bc5d3c57115c6 0x2244424887d07c6 0x16944428b350882)) (q (w 0x26be253889312fe 0x26bc5d4c607111d 0x2204449897f133a 0x2cfe4458b3e935f) (w 0x14323a3c7470499 0x2eb622d8bab87c6 0xeaa4d7c9af1129 0x10b44ad8baf803a))) (q (q (w 0x27342b84bb18882 0x221c30a89ae9767 0x7435d8734935f 0x10b45d88465009a) (w 0x1104286851112b6 0x2ed608c84c28e6b 0x2ede2ad855d073d 0x5ac59388090d56)) (q (w 0x20a2593c88b10fe 0x144422d8b27176a 0x116c2864b278a1a 0x1e2c1d089d7098a) (w 0x21e430b873b023e 0x223c1f1865f0cee 0x137c3f485ef0bca 0xf8c59344c58882))))) (q (q (q (q (w 0x1e82593c607111e 0x8044148bb508d6 0x2c9c51387630aea 0x196c32f888d10f2) (w 0x221443f8441098a 0x1e3c44084df0fd2 0x225430a88911126 0x19dc5a38bb08f43)) (q (w 0x179444783e30cb6 0x2d1e26884db0bde 0x1d0a5dcc60712fd 0x19ec5d883750e46) (w 0x2ee444783e30cb6 0x13445a386ab068e 0x15b42b785271122 0x2224295838b0e66))) (q (q (w 0x135e26d84d710fa 0x221c4d786150f42 0x225444288811126 0xe8422d84c88adb) (w 0x223c1f1895b0a1a 0xe64284811f0c0e 0x267459a888d10f2 0x275c510865b0cbe)) (q (w 0x11042b886590ec2 0x225444988870996 0x2ec423386ea8adf 0xe2c39587330ee6) (w 0x8040f888288dd7 0x2734216857700fa 0x185c3c587931442 0x21e408f86eb0b8a)))) (q (q (q (w 0x223c1f1865b0cbe 0x21f444485ef0bca 0x224425384411126 0x47c12a8b2a8f43) (w 0x25fc59f865f10f2 0x2e6c355864906ce 0xe6428485030f42 0x202430a8891156a)) (q (w 0x149c29585290a5e 0x220444988870ade 0x22142b684cb112a 0x15b610487e88a07) (w 0x1fa22b7c20906e9 0x116c25f47a194aa 0x26be4ad850d0742 0x131c25f80d908fd))) (q (q (w 0x2ad622d850e94ab 0x270c5da8b2b82ce 0x8243d049c39052 0x2cd608f84c68f43) (w 0x197c4468879075e 0x1fa426584c50cb6 0x7d43d744c589be 0x15ac2128503164e)) (q (w 0x1fa43c784cb0a16 0x2c9e44a889309be 0x2c9c5a3c3af098d 0x197c4468879023e) (w 0x1e3c26584c50cb6 0x137c3f486151122 0x2ea2262c4411126 0x196c5b7888d0be2))))))))) (q (q (q (q (q (q (q (q (w 0x13162208893098a 0x119c12687290ee5 0x2bcc28685dd0192 0x1a543d689d7149a) (w 0x10b45d7842a8e53 0xf8c5cb8ae2964f 0x28844eb8607111e 0x196c32e8761111a)) (q (w 0x212443e84410ae2 0x131626286151126 0x1dd25cbc58d1721 0x1774026801d0192) (w 0x1dd621685110a1a 0x28844eb8a4d0856 0x2ebe1f185710ec2 0x22525d8c3e31751))) (q (q (w 0x132c5a3852d09ae 0x197c43c811f111a 0x1e3c26f87e90cb6 0x135e26286151126) (w 0x2d1e323846b0c55 0x222444686eb1751 0x19243164ba990fa 0x2ea25ddc2b91773)) (q (w 0x17bc44683bb1762 0x15dc0fa85029753 0x171430b8793139a 0x179444783e30dd6) (w 0x21f444485ef1752 0x2244285856b084a 0x14b4294852b0c2a 0x197432d84d7098a)))) (q (q (q (w 0x2c9a375c4411126 0x1e841f185771446 0x22341dd8607111e 0x22241dd838b0e66) (w 0x1fa25d4c44110fa 0xdd43e1830f042e 0xd1c2bb876d0e46 0x224c28186ab03ea)) (q (w 0x2254293850b0ad6 0x2ea429788090a5a 0x267432e84410dd6 0x14ac29484d70cb6) (w 0x13164498425098a 0x135e384875d0a79 0x148c239818b1471 0x47458f45038a3a))) (q (q (w 0x109a29ecb730252 0x5640594427825a 0x1424180841502ae 0x16ec3e1898915b2) (w 0x132424f858d0796 0x494053862f0c66 0x109c51c89e101b6 0x1474290806315c2)) (q (w 0x223443c889108e2 0x21fc32d865f0cb2 0x15ac44984251116 0x1314442899d0a4e) (w 0x1bae2398a38882b 0x2c1a2fbc40d0bed 0x62c2b4470988e2 0xebc25f475d94f2))))) (q (q (q (q (w 0x2c7e4de8572960f 0x273c2b94b738d32 0xe543b44ba986ea 0x185a5cbc88b172e) (w 0x2e5c44785f116da 0x1d9c3b186bf13f2 0x105434984410ae2 0x2244238865b111a)) (q (w 0x22144ce88930cb2 0x146c5c64b6d898a 0x14741c9839907be 0x2aa228dc42515b2) (w 0x2b240b3887b00ca 0x28e40ff81dd15de 0x4ac09287e91052 0x12fc26489710202))) (q (q (w 0x152c2a783af1012 0x2884303851b0a8e 0x15c43b687610dda 0x109c5b688950882) (w 0x223443c889108e2 0x267432d865f0cb2 0x15ac449888b10fe 0x105620a84c5110a)) (q (w 0xfe41c983950eb9 0x29e228dc4710ed2 0x47c558475d8316 0x197c32c88791122) (w 0x132c3c784df0fd2 0x224c2628885082a 0x13164b98828882b 0x2db631786a1067d)))) (q (q (q (w 0x2d7a5cbc4411609 0x195a5afc6570caa 0xedc2634bbd85d2 0xd0416e82c8977f) (w 0x27440ee4bc1868a 0x192415e862c9787 0x2f160c483408c93 0x11543e14bc78512)) (q (w 0xbfa5e5c57d1793 0x59c4f74bcd81b6 0x17d25e7c5210c5e 0x1a6c34c863b0c72) (w 0x202451a8b928beb 0x39231cc7c316ca 0x2e0c31c463b9792 0xe541e48a548c73))) (q (q (w 0xe541d78a5496cb 0x20a436287ca9727 0x12fc263845b0256 0x197c4468879075e) (w 0x18e438c89d70cb6 0x1c24442863b0afe 0x39427488951126 0x1054443899d0d3e)) (q (w 0x1f2e1d7897e8c73 0x1612505c2c11415 0x1a7c07284e90c76 0x18ee20a8887133a) (w 0x224c23887cb097d 0x2e0e5c185668f97 0x13a431c863b0f96 0x1a7c0728393072a)))))) (q (q (q (q (q (w 0x18e620a8887133a 0x3743e5c3ff0a45 0x2f4656c847d001a 0x3f25e9c2c105f9) (w 0x33e0b18165019e 0x221c34f8bcb01c9 0x13a44ce4bd5882a 0x221c0728bd5133b)) (q (w 0x7725eac69f082a 0x20a40b586f18de2 0x131c22d81010256 0x223443c83af097e) (w 0x263c441865b0cbe 0x7d434f80e51126 0x202431d85790a4e 0x2f542a188850ab2))) (q (q (w 0x105631c8415110e 0x297231cc6bd0f3d 0xd4c081810500fe 0x1bb41ba81dd03be) (w 0xc1c1ba43538e46 0x15342a4839e8c77 0x1bbc37f82768d3f 0x263e1e68a8c84ef)) (q (w 0x2f5628b842713c1 0x14f25ebc6071119 0x20a40f681ef1636 0x131a29ec1f51106) (w 0x8343e14b1b8762 0x2f6e51a869a97b3 0xd442ba89bd0d35 0xb6c1654bdd8a76)))) (q (q (q (w 0x96c5efc3050606 0x132c2bb4be1824e 0x28e439f8bbf0ece 0xf7c03e805f085a) (w 0x148429181f308e6 0x27840c88be097c7 0x4ac5f189e1832e 0x198c332888310f2)) (q (w 0x11045cc88851122 0x27840f64be19122 0x199444188790256 0x7d441488910cc6) (w 0x221c4488be11732 0x20224f0c8851052 0x9d41dd8bdd0d3e 0x1dec37f83e70b2e))) (q (q (w 0x1af43778a6b0bbe 0x185c34a86370c36 0x2224445887f0be2 0x1afc3b08a4d1092) (w 0x15d43b189f90ece 0x2f5429e46ef8a4e 0x199444188790dde 0x19bc2d284410cc6)) (q (w 0x22544478829082a 0x13bc26346ff9732 0x220c43c812b075e 0x2e6420a86630cca) (w 0x2e7c4f086ff0a8e 0x221c448888b10fe 0x1ee237fc8851052 0x1dee0f984c700fa))))) (q (q (q (q (w 0xe7a3dcc4cb12e5 0x2efa4f0c4ef09ca 0x13342b84bd5825a 0x13e41cf4be18a6e) (w 0x128c54644f98a02 0x127420b895e97c7 0x2f962e48a8c92bf 0x260e1ef85151305)) (q (w 0xe841f986eb097d 0x17042e48b49073e 0x2c842818a8d07be 0xdd2375c88b10fe) (w 0x1bac4044be7869a 0x21e45ea85750a76 0x110433188830cca 0x1bae4488415112a))) (q (q (w 0x185c2e08b211519 0x80437587670d7e 0x222c22086631106 0x1482375c891082a) (w 0x28e42398be9830e 0x1baa281c50307e6 0x2c12375c8950be2 0x132c1d084b708c2)) (q (w 0x202429d8bda88c3 0x11842df825b0a06 0x21e430b89e10b82 0x199435f89f91106) (w 0x15dc3b387630cc6 0x105444a888b10fe 0x17c410084410996 0x21fc2c988910dd6)))) (q (q (q (w 0x22445cc8895111e 0x2e7c37f8887110a 0x98c17c825c8dd7 0x97626385bf005a) (w 0x147429083f315c1 0x2fae1588a5c97b7 0x77c19782cd0102 0x1c8c37686c306ea)) (q (w 0x188c1568bea97db 0x256c21785d70102 0x11c05845d78882 0xe84263811f0442) (w 0x2fb43a187970bae 0xd843e1887b02d2 0x193c1a38b3f052e 0x17bc35286ab0c6a))) (q (q (w 0x212443e88890c2e 0x221c220841503ae 0xaa418045d79012 0xd2c1ba832f060e) (w 0x2bbc08084c70b6a 0x21ec39186ed0d86 0x175c0b3819b0f2a 0x1241f9852300b6)) (q (w 0x2f6c22d84731472 0x172c1cf85031012 0x222c43f85c10b92 0x221c1008bd51642) (w 0xd841654301882a 0x11cc25e86ab060a 0x16f41cf8bdb0bfe 0x97418c8b3f075e))))))) (q (q (q (q (q (q (w 0xc04347868705ca 0x220c44688791642 0x222c33186610cca 0x164c44786ff1122) (w 0x1bac20a887f173e 0x11043dc4301910a 0x170433f89ca8b7b 0x193c18a86888baf)) (q (w 0xcc41398bec8c47 0xd1c1b0887b02d2 0x188c59f85ff0d56 0x96c12a85031012) (w 0x7fc23085d70b7e 0x21e44f084f30fd2 0x1afc33186651106 0x16f43b687670d86))) (q (q (w 0x2224445887f0882 0x2e6420a884910fa 0x221444886eb0602 0x21fc2c986ff110e) (w 0x1bba139cb9f111e 0x19bc2d284410402 0x22544478891082a 0x1a3a180c8911732)) (q (w 0x27842e483af04ba 0x198c3308883111a 0x9cc18085470a96 0x222c43f8b9f0b26) (w 0x221c4428891082a 0xd84355425d8dfe 0x181c2c842738bf6 0xe541e98a8c8603)))) (q (q (q (w 0x15f4445884b0a07 0x22422dec41504ba 0x111c5f2888d0cc2 0x22142de853f0a82) (w 0x16f6445841504ba 0x22142de8543170d 0x2f2422346eb84ba 0x16f42a1857d0dd6)) (q (w 0x1e8a2dec25d110a 0x10542de86eb89d6 0x1dea12ec89104ba 0x16f609584c31656) (w 0x1bbe25f83a112b5 0x1afc34a8a930c2d 0x1bfe3b189f90ece 0x194a3bdc3150d15))) (q (q (w 0x275c2de479785d2 0xc6459f45bd9442 0x172c18c868e9097 0x2a4e01f81629397) (w 0x2c861ca8399088d 0x2cae207841116b1 0x2e1e2e882410ca5 0x111c4f28b8516b1)) (q (w 0x2f6e5268a6a970b 0x185c3be878b0c36 0x22442e084410be2 0x974296888f07c6) (w 0x17c437f85748c37 0xc6c3f482090882 0x1054332868f10f2 0x974296888f1122))))) (q (q (q (q (w 0x2e7c44388950c36 0xd941b38b3e8c37 0x20a40bb827497d7 0x74c038860497db) (w 0x126c23683991472 0x59c25f8a5517aa 0x29342ee861f0a26 0x185c1d0878b13ae)) (q (w 0xf8c28585ef1692 0x22343318883111e 0x224433288790cc2 0x20245f586ab0882) (w 0x172c2e085270a5e 0x2fbe4488661111a 0xefc51089d70e69 0x2d2430b8b430f16))) (q (q (w 0x130a39ac44107c6 0x15d422d8201100e 0x1cfc51387670a1a 0x120452a48078e7a) (w 0xefc59387330716 0x26bc51387630ae2 0x17cc403895b0742 0x21e42208bef0e6a)) (q (w 0x198c33086651106 0x212443e88890b82 0x223c1f188910a16 0x186c443825d173e) (w 0x17fc35543bf882a 0x2cfc5c9839f0e6b 0x193432789cb17d6 0x1a1c441888d10f2)))) (q (q (q (w 0x202433186610cca 0x224444585270a5e 0x221c43f825d0a16 0x186e1df84150c36) (w 0x1d844d7c9d7135d 0x8242208575100e 0x220c43c831b0fd2 0x224434786630cca)) (q (w 0x9745cf888f07c6 0x186c1df8415110e 0xe8421c873a877f 0x220c5968a5516b2) (w 0x111c2e085f10cc6 0x22444458be5151a 0x2e7c44783e30a16 0xefc590841504ba))) (q (q (w 0x186e4488b99112a 0x198c4418b931709 0x21fc28588911116 0x186c20a83bf04ba) (w 0xf921dfc8911732 0xb4407643e588be 0x5ac0ec8141027a 0xf04080812b1052)) (q (w 0x132434c86d113fa 0x117c23280030d5e 0x74026845b0c3a 0x10b4579850d0742) (w 0x28844eb89f90856 0x1db43b087630db2 0x212443e88890ae2 0x21e433188830a5a)))))) (q (q (q (q (q (w 0x2ec426588910cca 0x13cc20187e90882 0x21fc331888313c2 0xefc448825d1116) (w 0x4ac5f640ed882a 0x1ae426485e30e02 0x13422d84650c3e 0x144428683a1003a)) (q (w 0x28844eb8a4d0856 0x21f457185710ec2 0x21e433188831092 0x1aa2026c4410cca) (w 0x149c297880917d6 0x181c447804d027b 0x132c12e867f0b96 0x224444380ed112a))) (q (q (w 0x144a0a0c3bf082a 0xe8458241d988b6 0x2fac12a82090b7e 0x16fc25d830285a3) (w 0x17fc3418b3f04aa 0x202416886ab0d52 0x278426585270a5e 0x13cc3f4887f1116)) (q (w 0x21e4265804d0c46 0x110433188830cca 0x504303888f0b26 0x221c076889504ba) (w 0x21fc20a83bf1122 0x15da026c25d1762 0x1345cc40ed8412 0x22441df86eb1122)))) (q (q (q (w 0x12e45c4404d882a 0x199c334888310f2 0x1a144458607111a 0x2f5a0a0c3d70ed2) (w 0x18b212ec8830cce 0x2ccc43d42d19626 0x9c416882a90582 0x1da425c85e50bda)) (q (w 0xa45d242d189de 0x21ec18c8a4302ee 0x18a455482ff060a 0xf7c0b382d10bd6) (w 0x1b0c4eb850d0a1e 0x11042b8876d0ec2 0x116c33488790996 0x220c27787690972))) (q (q (w 0x1054303888d0cce 0x1da457f852d009a 0x2234333888309de 0xb4620a804d0c0e) (w 0x1da41dfc3cd097d 0x117e322877a8783 0x289c3b187a10ae9 0x97c55e8b3e8977)) (q (w 0x117c1608aa904fe 0x97e446866910f2 0x20a429e85bd16e1 0x59c12f887b02ee) (w 0xf0422d84bb0a1e 0x14b416884a70882 0x22343348879112a 0x2c7420a804d0c0e))))) (q (q (q (q (w 0x1a6212fc607111a 0x9fc19e44bb93a6 0xd3443d853d8582 0x1fa410484bb068e) (w 0xc1c18c831b167e 0x21e43348bd68b7b 0x1a3c31a86450b7a 0x1054296825f0d0e)) (q (w 0x97e44a82d1009a 0x2c222dec4710781 0x181c261888d155a 0x146e38484710a36) (w 0x97230dc4770c65 0xb4412f88850a36 0x97e0268887112a 0x157443d885115ed))) (q (q (w 0x2e6c22d83610412 0x1fa459f8b4f0d4e 0x188c18c85f90ed2 0x21e44f084ef09e6) (w 0x223433386691106 0x132c0a086070d12 0x506320888b10fe 0x2a5c23583930ac1)) (q (w 0x1a9c30383670782 0x117c59f85fb169e 0x2af4343850b1116 0x21e432088870282) (w 0x223433386691106 0x151c5a741418c0e 0x222c43f85e505a3 0x1796277825c8a37)))) (q (q (q (w 0x1a1c2de85c91661 0x504442851b0bca 0x1054026825f0c82 0x21f42208ba68283) (w 0x17c45a1425f9092 0x16f62e0851b8882 0x1796026861904bd 0x15c42d38bdb0ec1)) (q (w 0x129c2f284410a36 0x14b4265888f07c6 0x11042f88bae8c3b 0x187444186670a5a) (w 0x1864424887d112a 0x5044478887009a 0x172c09e461d8996 0x184a12fc88d04be))) (q (q (w 0x15da368c4250b4a 0x8243b4c375139e 0x149c35483470882 0x97c34485e5060e) (w 0x129c27987e90da2 0x132c44783e30c32 0x97e02684150c82 0x275c4ad84af0a19)) (q (w 0x11042b887611442 0x22342e5813d0bcb 0x132c2f246d18cce 0x97c441888f07c6) (w 0x1dee44381410c3a 0x2e6c403c2990d51 0xc6459f877b0a4e 0x21e436886890c46)))))))) (q (q (q (q (q (q (q (w 0x190412f88830cd6 0x105402684cb0c3a 0x50444783e3110e 0x187651089ae84bf) (w 0x11042f886170f16 0x223c3bdc52d07c6 0x120c28648518b82 0x15c43d6872913ae)) (q (w 0x16bc37f86950b52 0xf8c22085f10ef6 0x1a1c31a84a70a5a 0x223c20a804d0c32) (w 0x1d82241c89510a2 0x11244ad461d8c3a 0x220c2f284ab0952 0xf8c44a852d0906))) (q (q (w 0x17bc3534449911e 0x1afc1ba8617068e 0x15d43b687670e46 0xc1c18d87e90412) (w 0x17965f58b108907 0xe7c3c58b3d0f4d 0x1a9c2f7841d0c2e 0x18742ba85e50d52)) (q (w 0x21e4334888d0b92 0x222c43f84410906 0x170455e868b07c6 0x105402686410d0e) (w 0x1b42241c449111e 0x120c441866b16a6 0x1a1c3458abd027a 0xf8c12f84490c82)))) (q (q (q (w 0x223c4438415009a 0xe242cb425f8282 0x1e6c3bc85a50b8e 0x18ac11b86cf04ca) (w 0x1a5434d863505ae 0x146c2b8876313f2 0x8de30c84410be2 0xe2620e84130a39)) (q (w 0x19bc4248889046d 0x21fc20a84cb111e 0x2d3a209c04d08e2 0x104c44a84498a96) (w 0x21fc23889e10712 0x104e02684151116 0x1de428283bb0b2d 0xb5c34486cf0636))) (q (q (w 0x27e434a869b0c6a 0x8dc2b884950ec6 0x19bc22085f10a36 0x2124444887f0996) (w 0x16f43358879009a 0x104c4418667112a 0x223c265825f110a 0x8de20a88870282)) (q (w 0x2d3c22085ef1685 0x21fc2e083d70a8e 0x2c2a241c4cb1116 0x2ec1a5822103ce) (w 0xf6440487c3016a 0x151c2a7895f0536 0xdd41a386a90d4e 0x26cc2b9876d0e46))))) (q (q (q (q (w 0xc643f48b3f0412 0x188c34483070636 0x21e411b86410906 0x21fc20988830cd6) (w 0x50444384151116 0x132c026825f110a 0x2c3408084c883cf 0x14840b384cb08c2)) (q (w 0x60c41481ff0882 0x11c427985210fd2 0xe8c3938466846f 0x104e2f8873b14d6) (w 0xf7c29181830989 0x1e4c52689cd0826 0x22242e086170f16 0x14dc265861910fa))) (q (q (w 0x8dc44186670a72 0x79c293853b1012 0x1054026825f110a 0x223c2f888870882) (w 0xd343b444618282 0xb043f4887b0412 0x1a2431783070636 0xc0a241c415009a)) (q (w 0x141451c811b04b6 0x14841c9818b030e 0x1a0c321887f15b2 0x21e426584250906) (w 0x220c333888d0cd6 0x149c29d8809046e 0x50412f888503ce 0x221c2208415009a)))) (q (q (q (w 0xf9c13a448388c2 0xdd453585df069a 0x1d842338723149a 0x15dc38187730eda) (w 0xeec104872f0e56 0xc1c18d87e90a0a 0x132c30c887d1112 0x21e433385390a6e)) (q (w 0x202411b88830cd6 0x22140f385270a76 0x110420a804d04be 0x50444785f1110e) (w 0x4c45ec81cc87cf 0xfcc1cf850101f6 0x28e40c580710a46 0xbf412a825b167e))) (q (q (w 0x1a24322862705fe 0x120c24a847707ce 0x19ac43c888b10fe 0x8dc4418667111a) (w 0x79c293853b1012 0x1054026825f110a 0x1e0a11bc461110e 0x8dc44a43e7939a)) (q (w 0x11c41c489e0846f 0x120e4e6857688c3 0x175c4048793040e 0x132c2e58beb0882) (w 0x188c4258688898b 0x199c43c888d098a 0xa6423088830cd6 0x8dc3208b4f0d52)))))) (q (q (q (q (q (w 0x222c43f81e70a4e 0x97c4428887082a 0x62c57041e7809a 0x260c34d8a79146a) (w 0x1d843b18a2113f2 0x11042f887a10aea 0x1c242938471112a 0x131620b839e846f)) (q (w 0x1a2a11bc237111d 0x134c31a87e90636 0x11042e085bd0efa 0x149c28e451b8be2) (w 0x146c29c841307be 0x13430c887d1112 0x27345f0878b149a 0x17042f886170f26))) (q (q (w 0x3b2209c4150882 0x3b618d87e909a6 0x74407d814305fd 0x1a5c1a3871d03a6) (w 0x1e434586350c4e 0x2cfc293853b1012 0x27e42e5845f0a36 0x11bc1cf84770f1a)) (q (w 0x3b443f888b0b92 0x17c430b8793139a 0x105420984410b82 0xcfa03cc88d009a) (w 0xd3443d81438582 0x1c8c1ba8785068e 0x3b43f4876d0412 0x13420a83070636)))) (q (q (q (w 0x21e403c84410d1e 0x8dc44186670cd6 0x223c44a8415009a 0x11c41df854680f3) (w 0x3b6445887f0e12 0x2cfc2a38807169d 0x21e4446845f0b92 0x3b4441866b0cce)) (q (w 0x1e43208687157a 0x50412f888503ce 0x1054026888b10fe 0x110459c4079910e) (w 0x191415e862e81db 0x278423084488283 0x2cfc18e856c83cf 0x97e03a80b0846f))) (q (q (w 0x2d3c35383630ac1 0x2e0c2be43bf8c82 0x2e0c2c244138b0a 0x2c84333888316b2) (w 0x1186433862a8893 0xf4c1c9850b0891 0x39427d85c9111a 0x146e20a804d00f2)) (q (w 0x146c44289591639 0x13ec2e4888d079a 0x1054026807901ca 0xe4c5e484488a37) (w 0x394303888d09f6 0x112620a8079009a 0x28844eb8a4d0ee9 0x1df434a85a90f5a))))) (q (q (q (q (w 0x223c2f883e30b5e 0x1864424887d0892 0x146c3438635112a 0x1e402680e509f6) (w 0x12ea224c885082a 0x16140fa856d946a 0x1c244ac85450792 0xc1c3438635112a)) (q (w 0x97407284fb0d1e 0x9944ea863284bb 0x260c5a083af0a4a 0x21fc238870912b2) (w 0xd540fa84ba8b5f 0x1f0c22a86cf0b0a 0x220c33385970ef2 0x1a543d68a210b5e))) (q (q (w 0x97444785f10efa 0xeec33788491112 0xc1c3438635112a 0x39427d851b0d1e) (w 0x1e42248415009a 0x7d410d856c84bb 0x97421c87c30b0a 0xc1c3438635112a)) (q (w 0x39427d851b0d1e 0x97620a804d00f2 0x2f2a224c2f71611 0x39427d825d0a4e) (w 0x97620a8079009a 0x5ac28783530eb5 0x21f4444812b1052 0x20240fa83071092)))) (q (q (q (w 0x15f42a188850ab2 0xf3426381490fd2 0x1a2c34383d30b0a 0x39427d825d0c82) (w 0x2c2420a804d00f2 0x172444683c108b6 0x39427d86410d0e 0x97403c8415009a)) (q (w 0x1a1c2e4888d163a 0x13407284fb0c82 0x184c12e8079082a 0x190434385c9084a) (w 0x1e407284fb04ba 0x15f42938415009a 0x974320868707a6 0x13403c80e509f6))) (q (q (w 0x1824440404d882a 0x8340f74079809a 0x5b441488090126 0x2232049c16702ee) (w 0x2204330825d8c1a 0x2a5a1a9c891009a 0x28e21e0c3950c9a 0xe7a20ac08f0112)) (q (w 0xf4c343451b971e 0x16be06b833e8adb 0x29522dec69f0a45 0x3822ebc395075a) (w 0xe542b040f381e6 0x187616682288bbf 0x20a4095809903e5 0x2bdc0b3809982ee))))))) (q (w 0x11d4160888510f6 0x18b443c845b08e2 0x223413286690c56 0x1a5431a887f0c1a) (w 0x223c2f8876313f2 0x220c333825c8d9f 0x13444086cf04bb 0x6cf912a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80274013634694),(17,109962371203209),(38,1425487),(43,770203506942501000),(60,1925294),(73,7637735752571617239067),(76,4361230627276149696524016001966107),(78,1117027414004408500),(79,68917073721256414755258518),(102,127242468005662085500534803),(103,534854176828936409132123234440),(114,133605763907758),(118,13577366647034503503951),(121,64383048328715367900954771),(158,76473560885451966210875483),(160,1121529911972421813),(161,1094478076094898330),(208,981886983952629915),(209,8412728724089973891266),(218,1094492920239800467),(228,121508719665298),(236,1558361475654434842),(243,626472924476817990714052501698),(274,161631833481222),(276,4206308038458818846738),(278,873790146729820294),(279,873792345753075846),(280,873796743799586950),(281,124804368777350),(283,75262458350038843097096225),(284,873791246241448070),(285,873793445264703622),(286,873797843311214726),(293,107214464712872),(294,12470512451469814947858),(302,14362992814),(303,6383294111765278867592),(304,1035927981128999046),(306,128658297348290),(313,1139539913106481325),(314,163831125205002),(315,3911160132179350274058),(320,1094475876803010707),(325,837765199746654346),(326,1053937981860438154),(327,1053944578930204810),(345,11289920813158069854226),(355,837769598330101906),(356,1089971177462849682),(357,1089973376486105234),(360,626472924476854024459007885506),(361,247613398103517356857225396245),(364,128150416794022560659816468),(384,16242270435),(402,136351858475160),(403,968361341596418201),(425,1982638),(452,130306826453197),(453,14499591248083033849922),(467,16617114724944771795730637837180223498),(469,12027736550504451858438),(476,1035941177416278150),(479,5132066197314388150353245138157755),(480,9335174024063388156117),(483,125732122559049518329413640),(494,65289669010057027776749704),(498,2332724719933924086383570313297926),(499,2974049),(500,100615380738099),(501,12175328513094859710474),(506,1058466873409683663),(509,1053962173398221003),(510,981897982156300426),(511,1053955576194228362),(512,1053962173263995018),(521,623989789920938291659305222318),(522,932340790176391311),(531,1040449725516931207),(547,123708749971630),(548,833264349032407143),(549,8412670175645416308881),(551,16644882576),(559,1121529912375042229),(560,9003105606939157643476),(563,194621209362531),(572,1089990970954121427),(573,981902380739747986),(574,1089988771796639890),(575,1089990970819895442),(577,1932097572362125344),(605,4612208486565724749856),(610,8412710709691464351938),(619,2515266406971510306941989988876316),(636,9187505488733100589209),(641,76171514204266814009647305),(653,626472924144776597936163848386),(670,8966176069101918019757),(675,9335079443522806939842),(689,1135030266232520860),(690,3023201),(694,1121530462131069129),(695,1441205211099496473),(709,118211795427475),(711,1117027414004367540),(712,16242229475),(713,133056612294850),(715,1621361843598311496),(727,846779544618852499),(734,68916852301775236653883546),(739,13724918087124272185396),(743,136355080093896),(744,128108541313192),(745,136355079848104),(747,8929206035155875651785),(751,8265136760399987286172),(754,9334903777295392841761),(762,7707625170971151912696707281289250),(763,307042076882518961542083969090),(766,9187573047126564462797),(768,138554371817676),(769,138554371817644),(770,130307833036972),(778,16644423795),(781,1094498968963268755),(782,4206308040108220506130),(785,1139547610493149365),(796,205065629892642),(797,175934276075552),(798,100616656593031),(799,13724936101522781667380),(804,1139544311555645621),(808,1135043461982863540),(809,1135041812513849524),(810,1135043461982617785),(811,1135043461982617780),(822,14905509706191610757174),(847,8412710713539151020189),(855,14351864145614343323654),(856,1860046026913169450),(857,14499438098204019736582),(858,14647012050793696149510),(859,213311967100962),(860,14942159955973048975366),(861,15089733908562725388294),(862,224856839192610),(863,3481969),(864,3514655),(865,3547451),(866,12765709898993713274909),(868,3318029),(869,3350797),(870,3186959),(871,7160314585319716892806814947278880),(875,3449113),(876,3547417),(878,3416349),(879,3514653),(880,3547421),(881,3383583),(885,1121520016837427315),(886,3547423),(887,100953275899650753730043978),(888,27808651527870649867649046),(889,3187015),(890,8043618171440365387911),(891,222108060123170),(892,788217906391629963),(894,3219811),(895,106696891032385978261798992),(898,3186995),(899,3219763),(900,8966108532151884112046),(902,3383611),(903,3416379),(905,3121467),(906,3350845),(907,80273610948675),(913,3547457),(914,37782879880570134554337340),(917,14942313105852063088706),(918,711649014735487006),(919,15052993570294320398402),(920,1035908187906162790),(922,1139531665762648237),(923,1089951383434608754),(925,3984965138268276998214),(927,3481935),(928,3514703),(930,702641815480746012),(931,2312442308819152052944432278290450),(932,1116972981198831736),(934,2892119),(935,3449175),(937,101167352135815),(938,2842911),(940,3514715),(942,8966104026352293486731),(943,1053922586415644778),(949,15705358563),(951,15235301551),(952,136355885244595),(955,3383655),(958,4612208495364770857040),(959,3416427),(960,3481963),(963,1094478076094898346),(964,136355885326525),(967,1117010367009792089),(968,1139545411738575036),(971,1135041812513849533),(976,118209177722913),(977,14362722419),(978,3449209),(979,133605831188693),(980,837771247530205330),(981,133605831123122),(983,1562802403186180128),(984,37783211994004011390222362),(988,1585386372356243487),(992,68915929865480813025755282),(997,70730278001249820706291850),(1011,684627416971264024),(1027,1139544862049927341),(1043,1441184320109936669),(1062,819735405792378934),(1063,837749804301860922),(1065,1508723469435748366),(1067,927821796849270862),(1069,963869287847886934),(1071,842260551895736410),(1073,1008886590141939808),(1077,23879015370781403396653070),(1079,1914073277308387342),(1081,1135011022027186332),(1083,1135006073687965820),(1132,87971601694747),(1196,1094495120471548102),(1197,1504255607157899334),(1198,100954456531801670307889222),(1199,1026942225639678146),(1200,16644882614),(1201,2629919),(1202,1445673074652561430),(1203,9150621011629736509529),(1204,10551947470165694996502),(1205,708176663915671796788658708502),(1206,136354878718048),(1207,8264979067335235330075),(1208,8412692696941886718105),(1209,1585320401054597151),(1210,8486484160886587252763),(1211,1589788262728417302),(1212,16644423783),(1213,16644882606),(1214,69519986937908557633470598),(1215,15436464249),(1216,126458870571104),(1218,128655075254378),(1219,1094495670428688586),(1220,1026940026280878283),(1221,128658296479850),(1222,94018982895755),(1223,623997044361353740367232049351),(1224,136354878406714),(1225,68916704736828746720551047),(1226,15436791929),(1227,16644882646),(1228,10551947470165694996494),(1229,10551974509357457203214),(1230,1117016417210278062),(1231,16644751542),(1232,123154966257695),(1233,8965991420966902775942),(1234,1013397337400287374),(1235,9150125523854927757336),(1236,968374535870169230),(1237,837771247731761298),(1238,118211527385238),(1240,118761685827607),(1241,139104596893867),(1242,2213875032012305465370),(1243,68917073743779359821660314),(1244,1121523864993988761),(1245,1013424278857842841),(1246,3121505),(1247,1013428124329910414),(1248,968361891486449817),(1249,57493492350538811333415187452812509214),(1250,5903674260600472125494),(1251,963850593868234838),(1252,64683988425961073888247894),(1254,3514721),(1256,1292586425543950368),(1258,542271843057589384330219454556),(1259,3383643),(1260,2892123),(1261,2842939),(1262,3121499),(1263,1134987379708313724),(1264,9187505488733838868674),(1265,76472970819351584162988192),(1266,9335079445721964413122),(1267,139103590367388),(1268,878304192523108507),(1269,986403780672577675),(1270,14765744323),(1271,1414228693312036890),(1272,136353267761230),(1273,117659959279646),(1274,1040432131183337622),(1275,4612172457219889520669),(1276,3416445),(1277,36271464193988486215516184),(1278,14315123807345938333762),(1279,16980418748),(1280,136353804435486),(1281,136351656951838),(1282,1013412731167121555),(1283,1139547611231617208),(1284,133606032556210),(1285,1094478076094898315),(1286,842270997591875723),(1287,986391133402873998),(1288,986407080079573139),(1289,7932924192900087103622),(1290,788217356300238987),(1291,842269348257251467),(1292,14430003350),(1293,136354475720800),(1294,1139547611231699122),(1295,986376289995899027),(1296,3383631),(1297,2892111),(1298,29319698112943135964528654),(1299,3416411),(1300,1139547611231748312),(1301,2744607),(1302,990912328639307915),(1303,138548934582331),(1304,1035930179346415677),(1305,1089973374874959933),(1307,1013428677710037149),(1308,95667310641286),(1309,121508115734677),(1310,16309330130),(1311,972895731307430035),(1312,8523269560998045040778),(1313,1035923583082487942),(1314,16242098279),(1315,8486340030308973068315),(1316,16711983288),(1317,9298167939323382202461),(1318,3383659),(1319,136351858475181),(1320,1711436585058926652),(1321,118761685803158),(1322,8929206035155875692742),(1323,102816753819802),(1324,2213875032012842336282),(1325,2028448957264014187361744988487686),(1326,30225580694789332557447174),(1327,1711502556964683836),(1328,67707926288481080732336224),(1329,1711436585663029308),(1330,136349642858551),(1331,990912328639144095),(1332,1711436585663029340),(1333,1630371791766306890),(1334,1711436585662906397),(1335,1008902534469902432),(1336,186373932220450),(1337,8154447284909110681770),(1338,14698438810),(1339,1013428127551529110),(1340,1094495120404332698),(1341,68917073748282960657318082),(1342,118211594215559),(1343,8412710712439907877058),(1344,9039931536143424225474),(1345,8412728726839155589314),(1346,968389382498336903),(1347,8043730777923791315082),(1348,9187505493132019597506),(1349,1116994424494465176),(1350,76171514204269013838266580),(1351,851282596168302748),(1352,8412728729038447247554),(1353,65288783422205408773849233),(1354,833265998635532440),(1355,9187577553475574890696),(1356,1292583126337929242),(1357,37782879907585684803240006),(1358,8302007728900605739158),(1359,9298280542513307254996),(1360,8597209675625951494338),(1361,720663361889640587),(1362,1094477526070509718),(1363,123709555318944),(1364,1094477526070542490),(1365,123709823721632),(1366,968374536876777610),(1367,1013397337668722827),(1368,1094495120471548054),(1369,720663361621205127),(1370,1558361475721682970),(1371,1094498968963555482),(1372,1013405584341549195),(1373,1139544861244612796),(1374,136905573990569),(1375,118211594494102),(1376,9002853376764601409627),(1377,995408227322675336),(1378,1139544861848600780),(1379,29319845722898681519357974),(1380,4929167816411778635369229192519702),(1381,120410617782426),(1382,6973675491067398676618),(1383,10551929440923711389721),(1384,1094498968359362743),(1385,27808651491856696322809878),(1386,1099011915513651410),(1387,1121520016703504534),(1388,70730278001252019864174786),(1389,1441220603993653277),(1390,76473561155699288189870284),(1391,104576695564619044209549341),(1393,3579082729849184927758),(1394,109413823348873),(1395,8412728726838417309849),(1396,104576031414278396255133725),(1397,134702725243050),(1398,1292586425275514912),(1399,10551803340134145040406),(1400,62871522074282909435568268),(1401,12765709902292852490266),(1402,1562802403186245664),(1403,29319845736440270149648410),(1404,716156463458951310),(1405,1099011914909311159),(1406,1657384043413250121),(1408,5866758253904959512715),(1409,1589814654229102662),(1410,29319698112943136233275424),(1411,1040450275608510665),(1412,12215238759),(1414,29319698112917294823981078),(1415,1657384043480358991),(1418,61057026490673648194666635),(1419,8966176068551893532811),(1420,1585320401054588960),(1421,972895730502123655),(1422,14362722407),(1423,1715924790516842528),(1424,15101239470),(1425,1873550777474809888),(1426,12215238777),(1427,827042477460455760500823244872),(1428,15436464215),(1429,1121520016703463627),(1431,1585320401323024416),(1434,972895730301067417),(1435,1878069771875745852),(1436,1657393389530579024),(1437,37782510945687009350647837),(1440,118761685926023),(1442,15503573070),(1443,1139544311555875029),(1445,69521204589670402503540930),(1446,29319845736436971480768543),(1447,1139547611231781084),(1448,109413756493959),(1450,75264635318071910108684488),(1451,981902380739747991),(1452,1121520017039089872),(1453,968389378673074311),(1454,134156727500883),(1455,623996742240588306150480822446),(1456,123708816728209),(1457,130307229155533),(1458,8929206035155875668169),(1459,950360688727310483),(1460,1121529913046130869),(1461,9187311810302442152023),(1462,76473524203656097062863002),(1463,4612231013362102378576),(1465,37783211944482009621430304),(1466,1121496923670519958),(1467,62870046267194771252543623),(1468,68010194893606106181468304),(1469,1053937981860438159),(1470,1058469622188753101),(1471,1049465172316979367),(1472,1711502556964552764),(1475,76171366630316974051852488),(1476,70428415521756734373159062),(1477,12765561280205473407007),(1478,614085967264501865862003212471),(1480,76171477315282266889027794),(1481,8929264583050610270409),(1482,616563661100750440629039333570),(1483,3579064710502537543712),(1486,123709354016928),(1488,1040450275608510671),(1489,87971601760395),(1492,3579082729847909711904),(1493,12765628834750780817487),(1494,12766097217358431739983),(1497,1932097572630626384),(1498,972895731106177177),(1499,9335079443521531822237),(1500,1139544311555596466),(1501,1139544311555612853),(1502,1135043461982617789),(1503,1040450275608019079),(1504,8929066404872709161106),(1505,29319845686869884500394006),(1506,846779545692643467),(1507,1058449279075721355),(1510,828762947153215635),(1511,777500098112323837167787278395),(1512,4908922546521090517159659309727938),(1513,1094477526137757862),(1514,1040450275608289415),(1516,95668317446301),(1518,37782916796570231252451357),(1519,8929061901822569136274),(1521,623997044472097264001439473880),(1523,1441220604195176480),(1524,990912328638898323)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143c27981771385 0x824442887b0fd2 0x21e422d84710582 0x19a4315862d1106) (w 0x183444682650cce 0x1a5431a86cf03ea 0x1d843b189d713f2 0x224c026888110fe)) (q (w 0x1b3e44a888f0be2 0x1b46395879d0b8d 0x58c1da803f1485 0xc6c08f84c70606) (w 0x8243f484f303ea 0x2204306888d1612 0x15cc3e1825d009a 0x13444080790d9e))) (q (q (w 0x9764498353110e 0x21e4160809910f5 0x2214287866902ce 0x18b422d847108ea) (w 0x183444682650c56 0x220443f876113ae 0x97403c8641009a 0x2ca04cc3531126)) (q (w 0x11d435384150536 0x18ac11b85e507b6 0x1a2c3438abd152e 0x18343e184f304ca) (w 0x7d410484390fd2 0x21fc04c85730ae2 0x190402688811116 0xd4c449825d00f2)))) (q (q (q (w 0x1345a24099910e 0x29fa12ecb29046f 0x97444145e58822 0x2b2204cc09904bb) (w 0x1fa41fb88290412 0x220408f8aad0256 0x1b3e5928101009a 0x26611b897f0131)) (q (w 0x1c0e3db86ed12d1 0x1b4231cc6390b8d 0x110c16bc2d7091a 0x1bfc57e869b0d2a) (w 0x2224304888f0be2 0x1afc44984cb10fa 0x22043b189f90ece 0x223444a8619009a))) (q (q (w 0x221c1a98099046e 0x1bfe0cd8b16891b 0x1c7623a81250985 0x11ac393c6430c55) (w 0x20a438186948e53 0x404095863510f6 0x1c0e261862b15a2 0xb5e34d82d70d29)) (q (w 0x1da6160897d1549 0x10dc43d83b5097a 0x143428783df0126 0x1c7420a870308b6) (w 0x18cc4ea8a788127 0x256423883b5086a 0x1eb44eb8093110a 0xf0c22187c305ae))))) (q (q (q (q (w 0x17c43d085750872 0x220c304888f04ca 0x21fc334866710f2 0x132c30c887d1112) (w 0x225411b848d111a 0xd4c443804d1102 0xbdc26340938132 0x19a41e6862d10f2)) (q (w 0x8dc4468a9704ca 0x222c43f8b6b1106 0x1904343868b110e 0x26426583530126) (w 0x2cd203cc0791126 0x197c44688790766 0x1e3c26f87e90cb6 0x13444084cb0cde))) (q (q (w 0x1e603c88870132 0xb1a049c4750985 0xb141a2409985ba 0xb5e3d18890846f) (w 0x15da20ac2a90c59 0x2c9221ac6170aca 0x28e44498a85025a 0x14841f6818713c2)) (q (w 0x1c24238851d145a 0x2024293888b10fe 0xd4c02688810a76 0x1e444a852d110a) (w 0x2fa2221c25d110e 0x125423f447788ee 0x1c0e320897a891b 0xc6425c8b890d11)))) (q (q (q (w 0x18141c98979157a 0xd941b38475058e 0x4f4560862b0c5a 0x149c44586a50d52) (w 0x14bc404844306a6 0x21fc132888700f2 0x1c0c221413d911a 0xe64302470386a6)) (q (w 0x4f41b384610eeb 0x99438186a50d52 0x220443f86090c1a 0x110c1a98527009a) (w 0x1e4442852f1012 0x1b3c264413d910e 0x9945a38509075a 0x224c1f689710c1a))) (q (q (w 0x132c0f3851d07ea 0x222c43f870908e2 0xd4c03c8527110e 0x134440813d0886) (w 0x1ac05b407984ba 0xeb423a84be827b 0xfd64d1833e84bb 0x220a221c12103d9)) (q (w 0x1b3e30c86630bae 0x2672381c9db0661 0x104a384c0e509f6 0xd4c072839309f6) (w 0x222c03c8b210346 0x25e4026888110fe 0x134440860d111a 0x1dee38483528827)))))) (q (q (q (q (q (w 0xeb425f478580f2 0x1e1458e878f88e2 0x2234209835301ca 0x13444080790c1a) (w 0x1854375807886a7 0x1b3c4f244139122 0x68c209857d1122 0x220443f888b1642)) (q (w 0x104e1a98079009a 0x29da30ac0790e12 0x1a2c230862d0892 0x3941a98b210c82) (w 0x223430a80790826 0x182443f860d04ca 0x22344bc804d1102 0x99602688810c1a))) (q (q (w 0x9942a1877b0af9 0x1e459081a306a6 0x222c43f804d1102 0x1e6251839e809b) (w 0x16142c184fb13c9 0xd4e3a0878284cb 0x7c2209c49f0ca5 0x5b42874449822e)) (q (w 0xb406c822c8c2b 0x7e40f7882a8d9f 0x24443c46eb83ea 0x22bc1b1880a8e13) (w 0x1a623bdc52d0a5e 0x110444e47858a4e 0x102c24782d28f37 0x2132169c1b1035e)))) (q (q (q (w 0x13b4263448f82fa 0x1e8629d8b3a8f3b 0x22b23d1c0910f89 0xa141a24829861e) (w 0x212e030822e9093 0xd12247c17f091d 0xc3c5d448518512 0x5cc35d486789be)) (q (w 0xb5434c487b82de 0xe7a1aac35506ea 0xdd2440c5570aa6 0xd12443c349061a) (w 0x2132444c34105ba 0x244528013001e 0x127c24a862a9117 0x225624a847a911f))) (q (q (w 0x29ea4bcc0cb0451 0x83c0f7497b893a 0x7ca4bfc18112fb 0x12545ab47a38f46) (w 0x26764ec850c9307 0x63c42649af8ae6 0x288c21649c38326 0x222e452888a9397)) (q (w 0x2bc24e7c2c5067d 0x274e05d826d07b6 0x186a133c26704c1 0x275644d884d1346) (w 0x276e15e86450c59 0x28d61a080db0679 0x10da53dc16b03bd 0x1a1a047c3b5011e))))) (q (q (q (q (w 0x2e1c54b4a8597c6 0x1b3c2634a8d951a 0xb741b84aad897e 0x2b2606b82309583) (w 0x149429184970989 0x18ac16f82c6898b 0x48c50f4ae18c66 0x2bfe1e583b8943f)) (q (w 0x11cc584c4c90986 0x2c4623886329617 0x11c431582df0c65 0x2c4c16386329627) (w 0xa0c5e04b1d88e2 0x2c9614182a69643 0x1fd2594c2590605 0x6545304b2d8412))) (q (q (w 0x2cc609181ec94c3 0x2cce3f981230fcd 0x158259dc3af073d 0x2cf635486a7083a) (w 0x24fa59fc62d066a 0x132c3434b439492 0xdfc2ca8a5c968b 0xf5c1e684c68b2b)) (q (w 0x2af4170832094bb 0x1a843cb4b498d16 0x130c0158afe8f2f 0x29742e74aff8992) (w 0x11b424e84c28b9f 0x49c09089c696a7 0xbf40938ac896af 0x125c23e4b6b8606)))) (q (q (q (w 0x34606881ec96e3 0xb1a5c1c64115f5 0x104416e85ed0666 0x2e162fc86a50d4e) (w 0x1a9c28a83330bd9 0x1a8c5394b878d4a 0x1aa419a85228d47 0x2e1c2f385e90d46)) (q (w 0xf5c23086891356 0x2e141c2839f13c2 0x1904316862b01be 0x13b419045e7911e) (w 0xb1c5c38461077e 0x92412185a11686 0x2e14337888f0bce 0x1904316862b01be))) (q (q (w 0x17ec1b086a68bcf 0x26ac16d859f0f82 0x179c3458abd0d0e 0x18b4315838501be) (w 0x11043e645e78c82 0x10d622084348bd3 0x1a8e22089cb0aed 0x20624e5c60b0099)) (q (w 0x217c0f84a7386ae 0x1fd40ff883703da 0x6040f6485f83ea 0x200c41281ff108e) (w 0x7d442f852d0a5e 0x217e22085710aee 0x10b25a1c53b0ae5 0x1ae43804b858882))))))) (q (q (q (q (q (q (w 0x2439b427584ea 0xd12380c93b001e 0x26c0f84b87832e 0x9825c7c1151713) (w 0xd025ccc2a70c1e 0x125c23f4b9b8326 0x3c3964b9f8a2e 0x20f4009883d0012)) (q (w 0x95c08d8304974b 0x18b43d58654974f 0x2ed40ab81f0975f 0x2f261088ab29763) (w 0x163a5e5c49708f5 0xf40ae47918f22 0x1a9c20e8604807b 0x201c3524bd78d52))) (q (q (w 0x2f6e06d8304900f 0x26c04b8091002d 0x2f8e13182a697c3 0x2092328c7910ca1) (w 0x7c23c8c52d0a5e 0x45c5d84be58426 0x2fae23881a49763 0x26c165820b1762)) (q (w 0xc4c0038ba7171e 0x88c27583289763 0x2fbe3b7862c97db 0x18aa5f8ca5d0d0d) (w 0x2c225f9c4c30d06 0xf8c2154bf58c1e 0x2fe61f1842c97ef 0x2c225fdc17d1661)))) (q (q (q (w 0x2f8c5cc4bfd88ea 0x2cc60c78b3097ff 0xd12600c339054d 0x300e15f8305053e) (w 0xffe2928acb07fd 0x3016094809b03e5 0x14341d0886f0ead 0x301e0958a1290df)) (q (w 0xe7a604c2570609 0x22c5094c0b88da 0x2de2606c12b010a 0xe541cc8495092e) (w 0x275c3b08b2e96f3 0x248a608c50f181f 0x1e463c888170a76 0x304e2c08aa70acd))) (q (q (w 0x2d7260ac6410d4d 0xe542b34b5d8c6a 0x1e4452545678726 0x292e2b38aaa8f23) (w 0x4ba60bc5f11081 0xa9a60cc4c31682 0x11541cf4c1b811a 0x151c2b04c1d88a6)) (q (w 0x128c5db841713ca 0x1a2c1eb8b7e983f 0x2dfc3474c218d12 0x3084329849f072a) (w 0x30960c585229847 0xc6c4154c2787f2 0x30a641a8a010cd6 0x1aaa615c04102b9))))) (q (q (q (q (w 0x67260fc6a7183e 0xf8c2884c2d80c6 0x30c60c68520985f 0x11fc52a80070771) (w 0x9ac1eb85d29867 0x14b441b426b8d0a 0xdb4122836e8ba7 0x49c12b803286db)) (q (w 0x2f6c22140338136 0xf4c03c436f8242 0x1e62c28aa70b02 0xb7c31380df0595) (w 0xe541cc84588d0b 0x30d61f1895097b7 0x2d2a61bca13138d 0x18ca61cc4bf079a))) (q (q (w 0x35c1654c3b8ed6 0x1ab261ec30305fa 0x1ab61cc85510c0a 0x20fa61fc3d50089) (w 0x1a3a620c65b0c0e 0x2b22621c4bf079a 0x311619f83410506 0x1efa623c3cf0089)) (q (w 0x15144db49a19342 0x312e54185849893 0x25ea626c0f702c9 0x454426497b89d2) (w 0xe642824c4f821e 0xe1c2c94c518726 0x1dbe1c3876e8b27 0x260a367c3850d9d)))) (q (q (q (w 0x128c3cb49838972 0x2e7e06e8b9e8f2f 0x2d5a5bfc59f16fd 0xe0c2f24b578256) (w 0x313e08b8c4e8bcb 0x2f223e0c0130f81 0x4b46044bc9822a 0x2d961e88b649813)) (q (w 0x310a115c22b0b29 0x2c4c9459589de 0x2b664f68ad89327 0x1d1a5c8ca3d1721) (w 0xe741e0474786fa 0x1b462cd86d08783 0x9d2262ca750989 0x167c03c4275844e))) (q (q (w 0x30865248c2080f3 0x2f420abc15717d9 0x140524bd193da 0x92c3e040a38146) (w 0x175e27785d6814b 0x2c823e0c61117e9 0x8244334b21801a 0x2ec60028bb090cf)) (q (w 0x2fb63d586570c59 0x2f7a5adc02716b5 0x1c0ce4bf584ae 0xd5c25d419d800a) (w 0x7cc00286f49887 0x314e4e685728deb 0x244a62ac3e313ed 0x315e40a890517ba)))))) (q (q (q (q (q (w 0x131a62cc45b1611 0x27e45284c5b8772 0x5f42214c5d8ec6 0x318612c8c2098bf) (w 0x4ac61e888f0a09 0x31842e883030482 0x1a241eb860f0ede 0x3186630830298c7)) (q (w 0x110a632c45b0c65 0x7b25e6c121179a 0x16e43164c67822e 0x2dac12b822c98d3) (w 0x31ae174868896d7 0x1d224d2c0911349 0x24fc004800f0026 0x271c5ab8a1898db))) (q (q (w 0x198c4824c6f8016 0x31ce4ee869898e3 0xf6c0234c758d8a 0x31e604a80b498ef) (w 0x2eba63dc11f05fd 0x150c3554baf8582 0x31fe2ab8a8298fb 0x320615382f50679)) (q (w 0x2400780130465 0xad40524c838b3a 0x321e009822c990b 0x194a644c24b001e) (w 0x14d44904c8b8932 0x18c0cf4c8d9046 0x2a32647ca350682 0x11c43154c918946)))) (q (q (q (w 0x32562388b409927 0x14ec62ecc5d165d 0x326608286ba992f 0x27aa64dc35714a1) (w 0xd7c64249eb87f2 0x17b264ec3450682 0x1a40d943018602 0xcee0c2833a8367)) (q (w 0xb045e9802d05fd 0x94c64282fe993f 0x4d41944ca1805a 0x3296046872c9947) (w 0x29fa328c6510d4d 0x130c2648a190796 0x19443ba858e8d4f 0x1464647465197ae))) (q (q (w 0xa401383028a33 0xf4c1e8868e8eeb 0x329e06a8344991f 0xbf2654c12505fd) (w 0x2d7434c4cab84b2 0x181c4204b5d8a1e 0xc5418c8c82995b 0x194c24c8b40995f)) (q (w 0xd7419f44138826 0x1840328a788ca7 0x32ce60e87ba9963 0x18d418381f51885) (w 0x129c0948b32996b 0xc5c12783029667 0x32e613c8a34996f 0x32ee0098009045d))))) (q (q (q (q (w 0x266465ec169102d 0x19043444cbf83be 0x23cc1f189149983 0x32f60bb8cbc9987) (w 0x251a569c3e315a5 0x244314cc58cd2 0x5a663c00f0026 0x332600780130012)) (q (w 0x332e0b681771009 0x1cc2663c927198d 0x24d400780130012 0x1c060098700999b) (w 0x11c456586a70a41 0xf341eb8958999f 0xf241e8895899a3 0x8c41fb8c3899a7))) (q (q (w 0x256431785b101ae 0x179425187a7192a 0x333c53c8cd1073e 0x11c42908acb14ea) (w 0x33561a486bc8bcb 0x195266bcac90985 0x7f41ba4cd9893e 0x1e43474cdb8612)) (q (w 0x11203cc4ff0d16 0x1a1a022c3d5015a 0x20fa66ec5a30b3e 0x2e4266fc7fb03fa) (w 0x33861c383850722 0x31d61ab853518e9 0x130a671c2c10c5d 0x17ac1464ce581ae)))) (q (q (q (w 0x84c4dd428d8ede 0x26ee1228a8a8bd7 0x15ba545c29b016d 0x14dc3954ce78e46) (w 0x33ae187856e99d3 0x33b60f7817f138d 0x14e429b82d50da1 0x17c4528869706ea)) (q (w 0x14e429b872e99df 0x14dc16a863899e3 0x27344fc85750d2e 0x1e3630b87930f1a) (w 0x33a220ac6350829 0x2444bf47938a72 0x185c1e2857699d3 0x1ac0e543c5888a))) (q (q (w 0x33d604881ee99e7 0x314a67bc17f1545 0x1a6425d87b50cf6 0x19d43398ba898a7) (w 0x5cc3574ba998a6 0x1a2c1eb85d098a7 0x33ee27f868a99f3 0x161267ec6691215)) (q (w 0x154c60e4cff88a2 0x2b9c680c5850b02 0x33f444f4d0396c2 0x1f3c6818814913f) (w 0x34163cf85c699fb 0x227a683c21d0b09 0x33f44824d098c1e 0x24240fa820103f2)))))))) (q (q (q (q (q (q (q (w 0x33f60fe87f3119e 0x298a685c0910f9d 0x5f40f44a638c6a 0x1eac23d4d0d821e) (w 0x17642884d0f8c66 0x289c5ae4d118d36 0x298c4864b5d93f2 0x344e467860b17de)) (q (w 0x296a68acc1d0b09 0x124c05f801b0786 0x15d434c840b0096 0x6bc0ef81dd0ae6) (w 0x1b044e687ad0362 0xcbc388870d0dbe 0x12e1a881690a76 0x6c60bb852d1785))) (q (q (w 0x102e1b2836710b5 0x2a3a42dc52f0c29 0x19045f74a5b8532 0x7bc08789c8951f) (w 0x2e3c67649c983da 0x5f44e34ced9a1a 0x2e3c67689c9012e 0x12840ea49c98416)) (q (w 0x160c27b8c1c971f 0x296c5a74ced8b02 0x19043544a5b951e 0x314e0b78c529a1b) (w 0x161268bc5411511 0x155c5444d199512 0x220a68dc5830b0a 0xc1c6604d099a12)))) (q (q (q (w 0x1e9c28d4d1d8b82 0x160268fc3950732 0x5dc5ae4d2193ca 0x183c4cb4d238a5a) (w 0x2c0404589c69a4b 0x34944414b0183d2 0x243c32c89109a4f 0x60c10589c49a53)) (q (w 0x14b429d8903102a 0x5dc4f78d229a57 0x18d42e08b449a47 0x273434b8b0f0aee) (w 0x1c7c39089f90d7e 0x1ed238fc4410e36 0x1a3c67784cb0906 0xc1c3c685c10b86))) (q (q (w 0x11042f8871f06ea 0x183c305890b121a 0xd3442c8907119a 0x349c33788b71226) (w 0x23bc48282010c32 0x1d4427044838c22 0x120c41a478d8716 0x31c30e44839106)) (q (w 0x2daa063c331065a 0x317c18381ef02fe 0x1c7c62b8375041a 0x1f3c22085f10122) (w 0x184430588ef121a 0x244c1a68905119e 0x34242418d27116e 0x2e04610471f9106))))) (q (q (q (q (w 0x271c386825b0f5a 0xaa40b3817f065e 0xa0417f83031602 0x1f3c18d81171a56) (w 0x81c10488150fe6 0xbbc241871f03ea 0x22dc489834d120a 0x25a2241cd091a4e)) (q (w 0x2914485471f8202 0x120c441860f1603 0x308416f8c228907 0x34341eb8bb6968b) (w 0x33e25c0ca071982 0x2712311c6230c9e 0x20540b488350422 0x59c68482ef116e))) (q (q (w 0x34342a784608423 0x271a611c6411a3e 0x27140f88bc900b6 0x271608b82ef18be) (w 0xc6c2e485010d1d 0x315e30588828a03 0xf5c21a85ef05a1 0x330423084cb0b82)) (q (w 0x30f43208d1f140e 0x102c1b28319049e 0xb4668488cf1212 0x5a43458c631069) (w 0xdd419783070422 0x2cbc3b687230d86 0x2a3c52d82a90a4e 0xb4440a8a450c82)))) (q (q (q (w 0x22dc68488cf068e 0x23bc3e7890b0ede 0x315c693860f0c22 0x308a108c9050906) (w 0x2c3a168c8cf1212 0x1c8c35f83751a3a 0x2cbc1a5876d0ece 0xb442f78527102a)) (q (w 0x8445808c151a1a 0x1dbc307861111de 0x349c4828c57116e 0x1f3a108c8830906) (w 0x20d440a87f3138a 0x7d410082070412 0x84668489050422 0xb4616e82e105f9))) (q (q (w 0x1a22205c2cd12f1 0x186a241c5c114c6 0x347c230461b8586 0x25e632088cf1212) (w 0x30724e2c24f1879 0x346c5448a63946e 0x20543e7821b16c2 0x24341f185f113ee)) (q (w 0x2424308860b11de 0x2a242c04a8f919e 0x240c54788829847 0x349c45b89130422) (w 0x160c68b8584951f 0x2a2429f8580987b 0x30f661e8453183a 0x5a44db821b1029)))))) (q (q (q (q (q (w 0xaa4293832f02ce 0x29144fc8d1314a2 0x242438c871b0e1a 0x26de307890b119e) (w 0xcbc06187050565 0x221c0b48aef0d6e 0x87410d87f3102a 0x34241778859120e)) (q (w 0x1b8c45b834d0422 0x124468247058e1a 0x221c52886970d7a 0x26dc33087050f5a) (w 0x19bc1a68859120e 0x22dc62b890d0be2 0x220c307890b1226 0x2a3c61e821d0fe6))) (q (q (w 0x1f3c48488cf1a4e 0x85441a44918422 0x2a3c3e78c3d0922 0x349c10888cf1212) (w 0x182c4bc8b008923 0x349c441876f0c1e 0x87467647058922 0x291452d8d0c90b3)) (q (w 0x30f4307821b1216 0x150c69387cf1106 0x84446789090e0a 0xc4c62644918922) (w 0x5fc10188148e0b 0x7bc42c8b570fe6 0x242468587cf03e2 0x33f441a81f5119e)))) (q (q (q (w 0x30742f548b79106 0xe7c10187f30f9e 0x151429f8541102a 0x33f441a88cf1212) (w 0x84445b8490920f 0x342c44148b79a12 0x20d4684811717ca 0x25e6108849119fa)) (q (w 0x243c5c8876f1105 0x307468d89110cb2 0x156462f855308f6 0x1fcc10187cf102a) (w 0x242445b890712f2 0x7d41088d09119e 0x8462488cfd106a 0x124632e866312a5))) (q (q (w 0x22de1ad835f1115 0x2f12483c2791909 0x21cc1a2490f8506 0x9e40264873867e) (w 0x15cc25889769223 0x12b4378497995ee 0x1a62254c9790952 0x184402646f18a5a)) (q (w 0x26de307804c92f3 0x210a52dc16b158d 0x1e5c3454a8f8cc6 0x19ac33388a6958f) (w 0x12741eb85049603 0x1faa1ebc68b0d12 0x32ea414ca651052 0x1182532c24b001e))))) (q (q (q (q (w 0x3c0cf4bc58c82 0x3f40b04c3d8026 0x296e2978a5a82c3 0xbf2380c93b0e01) (w 0x15945874c4d845a 0xf8c5794565965e 0x174e2e9884698af 0x12a2631c52703a5)) (q (w 0x5b440944a982ee 0xb344fd4cbb91e2 0x202c32f882293f7 0x33be1198d0e99db) (w 0x67a67cc07503a1 0x194a682c005000e 0x215a685c00f190a 0x732689c19b0332))) (q (q (w 0xd9c67c4d1780ee 0x152407c81cc99f3 0x3dc1b281ce9a3b 0x31361188c4c9a3f) (w 0x2a4a693c0050771 0x1b4c0864a93862e 0xc4c15c8c7a8da7 0x34b603580b29a57)) (q (w 0x1ef2697c3e3103d 0x12446944d31840e 0x34a6088872c8923 0x34ce3b5825b0465) (w 0xf9628883e50a1d 0x572288c52d1295 0x1cc269ac49d094a 0x2e9269bc011002a)))) (q (q (q (w 0x23ea69cc35f06b6 0x257c0e64d3b8be2 0x34fe07c81649a7b 0x1d1244fcb01113d) (w 0x2c0600780090026 0x29144858663128d 0x211432d883e9a83 0x351610388129a87)) (q (w 0x7326a3c5290e5d 0x2ba26a4c36b052e 0x277434a4d4b8a5e 0x210c332882a9a9b) (w 0x199433088a69a9f 0x354466288aa9aa3 0x14bc4e88a7a998b 0x248432f88a093a3))) (q (q (w 0x354e0528d0e94f7 0x3556457865f12ad 0x2bba6abc6611289 0x27443e84d5983f6) (w 0x8243f24d5b8f7a 0x19a43fd4d5d8402 0x320c6a94d5f8fd6 0x137c47f4d538026)) (q (w 0x1f5c6644d618fe2 0x15d42208d609993 0x199c48d4d618ae6 0x199c4a549039206) (w 0x197440a4d639226 0x34ec34d4d659046 0x129407d4d679202 0x28726b4c1cb03a2))))))) (q (q (q (q (q (q (w 0x17342824d6b814a 0x14166608a07111e 0x2c222e6c0271549 0x35b618184c90062) (w 0x19a6b7c88f1721 0x16ec2644d718822 0x2b941ec84c69ae7 0x4b41194ae5808e)) (q (w 0x196c4a34d75824a 0x19844a94d778cb2 0x255c02588229af3 0x23144738871127a) (w 0x35dc6bc89488097 0x23e433088fc9af3 0x92c0048c869af7 0x260c315424b801e))) (q (q (w 0x246a643c641140e 0x142252dc81d14b6 0x35f626184c90796 0x26c26bfc6411841) (w 0x11c448d4d81875e 0x2bbc4b488169b07 0x2c0640d8b009b0b 0x24326c3c65b1269)) (q (w 0x692486c9450cce 0x199c40a4d89800a 0x26341454d8b903a 0x2140ca81ee8517) (w 0x180420c8a8a931b 0x49c55946018c06 0x303409581f08c07 0x246c32d89209517)))) (q (q (q (w 0x363e32d88be9b1b 0x11c40ca8a3d199d 0x364e32d894e9b23 0x11a6cac6290b7d) (w 0x365e05880b707aa 0x11263bc26d18ed 0x464599401f803e 0x17962cf85e4808b)) (q (w 0x33da599c01118dd 0x154456e4c6f841a 0x140e1cb850295bb 0x340a2ccc5990bed) (w 0x29d42de45f7842e 0x146628c83408b7b 0x2cca5a2ca491689 0x191c56e4b33802a))) (q (q (w 0x140e1e8850295bb 0x27423d0c2070f41 0x48411749d183f6 0xe643e54cf7824e) (w 0x11f61ff847d092e 0x1bd657f86f51611 0x16c5e687751425 0x1dd609581ed03e2)) (q (w 0x30b23e5c5f11255 0x18cc290851d0586 0x340e0838aee985b 0x20d26ccc3850c55) (w 0x2e742834a8f951e 0x18241fe4d9b8b0a 0x5b441243fd8602 0x154c5c785809b3b))))) (q (q (q (q (w 0x367e0fb8aee971f 0x36863dd81f70f79 0x5926d1c2bf0461 0x20fa6d2c585187e) (w 0x22fc3fd881d1a06 0x196c4a5490b9216 0xe041c88b8c9a07 0x26c61d089b09b4f)) (q (w 0x2d2a025c04b125d 0x36a62388b7d1506 0x6924e2c2411389 0xcba6d5c1ed1746) (w 0x2a0c54e4dad82d2 0x2a762298a19183a 0x16c0038beb16b5 0x16ec66c863097d7))) (q (q (w 0xdbc38e82c30992 0x16c5f58c3708ea 0x129c09581ed03e2 0x9ac6ca830486df) (w 0x2d6c5df825b076e 0x7b40bf81f1186e 0x129c095877518be 0xede583839e84d7)) (q (w 0x9ae3ba826b06dd 0x2e421b7c6ed0e3d 0x16ee2388c2d0f4e 0x30ba318cda10f7d) (w 0x5b42978b2f13b2 0x1dd60b68c2e8e3f 0x2bbe41f8aef1039 0x369a583c2bf1951)))) (q (q (q (w 0x32a25adc38d070a 0x127c6be4beb8586 0x1c7416181250c5e 0x4945084cd988ea) (w 0x2d403582209423 0xbec1534d958172 0x369e1418da1868a 0x2fb45e982a115d5)) (q (w 0xb043b78bef175e 0x8342214daf99c2 0x35e46d7804c9b63 0x27e452f8c929b67) (w 0x33ac296871b1236 0x25142f8834d10ce 0x264432d894b0ff6 0x35e4026860b0ed6))) (q (q (w 0x7c252fcdb3132e 0x33ae0fa811717c2 0x30da6dac65b0e61 0x2ebc6264db7823e) (w 0x2be26dccce10466 0x2c7c3784af98122 0x37c5ef46f18a5a 0x11c43e04dbb860a)) (q (w 0x2ea408f852d1236 0x363c1a689950cb6 0x20fc08b8af89b1f 0x80432d8dbd8fb2) (w 0x36fc6c78d029b7f 0x297c6d98d79009a 0x363e2208bf694bf 0x2bec68786a10a45)))))) (q (q (q (q (q (w 0xcfc1a2876b00ca 0xd846854b17962e 0x2441114db38682 0x93c5f18bd29b7f) (w 0xd840cd805b187a 0xa0c3c3834506ba 0xb0458b4c3d8582 0x33ce10b8cf2962f)) (q (w 0x342e6d9827d1a15 0x318a58bc00d162d 0xafc11740e381c6 0x34a2631c341067e) (w 0x11146a34d29822e 0x40c2bb85730d76 0x85c0ad4d4789be 0x34a40f64db381de))) (q (q (w 0x8426e0c7e70e5a 0x370e26584d10986 0x6460c88b571425 0x13404b89a9132d) (w 0x37162978b2e96af 0xa0c1a282c11af1 0x15cc1a380e29b8f 0x1d840358375027e)) (q (w 0x113c18786d70e32 0x7743fd86e70dc6 0x38e080811f14b6 0x43424081351af9) (w 0xc3a586d5049a 0x266400d80c50d76 0x1db422d86ed12d2 0x5dc2b5857315ee)))) (q (q (q (w 0x43644386bc8007 0x111438c81358e5e 0x11160ee8b0d0dc6 0x1714443863f0cf9) (w 0x1e644fe87230f4a 0x351c357876d0eca 0xc3c2228103020a 0xfc007444582ee)) (q (w 0x1ac10b8cf90162 0x21c240c9350fb2 0x11143fd8d2b089e 0x14ac2978529103a) (w 0x5dc07180030a4e 0x12434982ef1236 0x197432c8d77132a 0x196c49988db10ca))) (q (q (w 0x1fec518886681c7 0x148408f85270a9e 0x111649a8471199e 0x6c04186cd0d6d) (w 0x25a44cc8b2f0692 0x1c8c376876106ea 0x5dc287875b13ae 0x120404387d88037)) (q (w 0x6c293852f103a 0x47c6958dc308b6 0x246c071867b12ce 0x350c4328933088a) (w 0x26546bb89910cb6 0x2d5c6e380490ad6 0x1fea041c04d14be 0x246c29788671b7a))))) (q (q (q (q (w 0x65432d881d1462 0x38e0eb819302fe 0x1104222c61111f1 0x24d461e8d78889f) (w 0x1112240c1890cb6 0x132422d85130852 0x25146c18d8f0742 0x184430587c111f2)) (q (w 0x1bb451089d703be 0x35dc3b687610202 0x59c2bb8b0d132a 0xee44d680b68853) (w 0x6843ec8611042e 0x130c2638d7708e2 0x13444b38211023e 0x20fc22784290996))) (q (q (w 0x15ac07184810cb6 0x16c02a804d14be 0x11ac31740838106 0x10a66db87e681c7) (w 0x2fac66c815501c1 0x35dc16184750e3a 0x11162b58997024a 0x1cc2227c2170395)) (q (w 0x1116041865b088a 0x328a240c22f0689 0x10a46268239047a 0x13462538b5b0853) (w 0x35406e87c1132d 0x1114041804d1b6a 0x81c10088048107 0x17161008832888b)))) (q (q (q (w 0xee231fc54f0a41 0x80441f467d935a 0x1be436ac65b0d9b 0x8246e0476583ea) (w 0x1d960fa87650402 0x1b523ccc36318c5 0x7d402687650886 0x8243f144438106)) (q (w 0x34675817f040e 0x317c40e47658daa 0x7d432d8731040e 0x13404184430eca) (w 0x1d96100872c8887 0x110e04184430da9 0x219a3d2c0410165 0x110c44949678696))) (q (q (w 0x4a52fcdc714b7 0x2a9452b8279049e 0x35e40928b07046e 0x24fc52f8749132e) (w 0x296a52fca5b0886 0x25c4d44b078c22 0x275c55a8b0896af 0x2cbc5e187610202)) (q (w 0xa1c4a74ab58882 0x144c1ef83e300ce 0x275c584806b08b6 0x2c343b081010fbe) (w 0x4d2143c8ff0aee 0xf241dc413589ba 0x47c10b84c7016e 0x1f7c03581351002))))))))) (q (q (q (q (q (q (q (q (w 0x239c43886e30e32 0x138209ac4cb127a 0x1cbc3a886bb0206 0x131c1dc83bb0716) (w 0x25ac4cc81010102 0x21c414384cb026a 0x199c024893d11ce 0x14a429584411292)) (q (w 0x5dc55a852f1046 0x2d5c4228b0711fe 0x297c462899714b6 0x1f7a143c4431242) (w 0x296c14384e1810e 0x153c41142878886 0x2adc5e1865702d2 0x1dac2208b131926))) (q (q (w 0xfdc1fc852711fe 0x333c53c85210202 0x2d5c422828708e2 0x296c49f89971af2) (w 0xa1e2218a5f118a 0x93c17181550651 0x2fac38e830501c2 0x35e409282c308ea)) (q (w 0x296c1438749132e 0x30f444942878886 0x24fc57d8aeb17da 0x2ad447f47518582) (w 0x1d443b586091293 0x248429789971af2 0x6240cd88451046 0x1840b384430326)))) (q (q (q (w 0x184447f4751850e 0x5fc41188930e3e 0x18444a44a5f918a 0x253c52f884514b6) (w 0x59c3a889971242 0x224a4a4c443050e 0x110c4a48a5f8c16 0x25ac09a8b0c9293)) (q (w 0x23fc2208845118a 0xbfc10b8ae4826b 0x26b43b880b7016a 0xe7c09a81011612) (w 0xd9c14e86a90bfe 0x1f7c153824f18da 0x2eec5a38a5b0c22 0x59c474893f0ed6))) (q (q (w 0x265c030805b00aa 0x14ac29485270ea2 0xa1c297882302fe 0x252429689571af2) (w 0x110c52f84431242 0x47c4e68d60826b 0xcbc35387110c22 0x30b415485270a96)) (q (w 0x35e42388b110b76 0xd2c49f876b1126 0x62c52f88c51046 0x1d444cb8135032a) (w 0x4d614381670886 0x18cc297c60b0ed5 0x37406d8a5b1af2 0x110c14381350e92))))) (q (q (q (q (w 0x317c6378748826b 0x80441187df108a 0x110c09a81f5040e 0xa1e1058c66826b) (w 0x11fc1ca849518b5 0x152e01f80b48887 0x2ea2221c4431611 0x17fe29685bb869a)) (q (w 0x15cc001836f0ed9 0x1d4606f8b6686df 0x264432d85bb1295 0x134626889c68b77) (w 0x64625381950321 0x196c2dd85111235 0x36c06e86328a23 0x25ae10487ba9293))) (q (q (w 0x20f252dc2070e89 0xd346914a5f8402 0x4946674ab58e1e 0xdd41f4832e960f) (w 0x327a1f4c7210e22 0xa0c1a24b5b975e 0x38e32380e296cf 0x13ac27189831721)) (q (w 0x2fae3218b548c8f 0x30b616184750c65 0x27a62dcbe30651 0x27e53b80151816) (w 0x68a33ec67d098d 0x33723ebc4510fae 0xfcc28e4c0b89d6 0x328e24d815c98c7)))) (q (q (q (w 0x33ae0088015002d 0x34ae1c28381097d 0x148c239805f1425 0x4ac0c88b0903e6) (w 0xc1408b83289427 0x8e41168231189a 0xbe43474d47847a 0x2c2e0928b0a9aef)) (q (w 0x360e1f9819b0a45 0x164c1198d750369 0x164e6318ad8836b 0x318e1c183ed1505) (w 0xe7a358c2710d61 0x13ac274893f11d2 0x36d62758d2a9b1f 0x2a5a28ac515086d))) (q (q (w 0x281c2b34c919922 0x2aca6dbc2190292 0x46457c4ab38252 0xe642378ad89b7b) (w 0x371e10187bc9b83 0x1302049c1230125 0x34ac59d44c18762 0x2a543164b3b92b2)) (q (w 0x292254ac68b157a 0x372612482430642 0x231a28ac515097d 0x372e40688c11936) (w 0x2d263208b491a19 0x2d524f1ca8313c5 0x337424b84a31742 0xf2425f4ba189d6)))))) (q (q (q (q (q (w 0x373e60e87e09b9b 0x2b82675c00b19d5 0x37461c38385002a 0x2aba6e9c0d301f5) (w 0xb8c07e4aaf8326 0x1eea6eac15d02c6 0x30bc4914dc79b8e 0x248a6ebc9511202)) (q (w 0x10441fd4d9d9b3a 0x376e528891c9bb3 0x27e45138dd70a1e 0x377e37c804c9bbb) (w 0x9341aa859b14e1 0x131a243c699090e 0x3152015c02b004e 0x2104402859b8be2))) (q (q (w 0x121a538c8371066 0x1eb46e54c558196 0x23044068ae913ae 0x378e0fc87bc9bc3) (w 0x1ff43f8859b0fe9 0x143a0fbca7103ee 0x86c3f04de582ee 0x379c6e785849bcf)) (q (w 0x23fc32d88f89b9f 0x25a43aa8de49bcf 0x37ae32d891a9bd3 0xee26f6c34d14a1) (w 0x4ac4d484c70056 0x17162e288f29bdf 0x1fda6f8c2011255 0x30c1144df383fa)))) (q (q (q (w 0xcbc16682f31beb 0x1bb4361837512d2 0xd346b387b70e46 0x20cc47a88f102ee) (w 0x27764ee8a5085e7 0x330c41c834d1716 0xfa26fbc9151256 0x37ee0808df98eb2)) (q (w 0x21026fec201106d 0x5fc6ef4df19be2 0x275c4fc8d109bbf 0x26d45f387190e36) (w 0x1fc4440830f1976 0x13b4274834d11fe 0x240447b88f109d6 0x26d629388f311f6))) (q (q (w 0x22043f882031025 0x23cc47b84ed09d2 0x27764ee8c2e9bff 0x380641b81f9102d) (w 0x29c4701c1fd0fc5 0x8246af41f783ee 0x1d8c4fc8dec9c0b 0xd346ed4ded8ae6)) (q (w 0x2ece5d987b49bb7 0xbca703cddb0882 0x121a179c9010b8a 0x25a46f2834d018a) (w 0x27e46f6884110d2 0x1d8c39186ed13ae 0x121e2b9876d0ec2 0xd342208bb314a1))))) (q (q (q (q (w 0x15ac70384871be2 0x26164c2894e890f 0x157a4f7c9ef16b9 0x1f4a5d9c393072a) (w 0x19a44a5496b92d6 0x23cc5d488fe9c13 0x1d563aa8c2e9c17 0x383641f86691055)) (q (w 0x27ba707cdfd1229 0x27be38c871b0e1a 0x286c5698dfb185d 0x37926fdc1771256) (w 0x2282381c1770e06 0xd346b34e118cd2 0xede51e83b69acf 0x159c6f78d890771))) (q (q (w 0x351a6c4c12b098e 0x7c40f6802b02fe 0x384e0958d89041e 0x105619784150d31) (w 0x275c36187ad069a 0x350c0bb8de50eb6 0x116c23a89611c26 0x26dc3b587a71722)) (q (w 0x2f9a70ac32b0a4e 0x26dc48d4e17861e 0x385470cc9210cb6 0x7d4135889c9c2b) (w 0x23fc6f38e0b0cbe 0xd34195861905e6 0x28841d08bf685e7 0x294422d87ad097e)))) (q (q (q (w 0x2614705c4410e4a 0x17fc3e94e1b9436 0x9ac0fa820d0fbe 0xac0f845ff8656) (w 0x387e1dc8e1d836e 0x4ac26385ff1bde 0x17fe1a685271c36 0x21142f8844116dd)) (q (w 0x1d8c5974b6f9082 0x388655a82011c37 0x17fc6fb848716de 0x158c30c84a705e6) (w 0x3b2179c5271766 0x381c3d986bf0cee 0x23c46ed8921123a 0x149c70a82f3122a))) (q (q (w 0x17fe3038de685e7 0x7e463a867517cd 0x384c3ad8c410e46 0x207422d84750c2a) (w 0x159c3038b4b12c2 0xbcc32d832b0a4e 0x47c66f89688cef 0x143c22d84c30202)) (q (w 0x1edc3d686ed13ae 0x219446d89330bea 0x384c1dd8c4102ee 0x258449a871d1102) (w 0x19dc19585270c0e 0x17d61a682f30cb6 0x6bc1aa8137134d 0x1eb40fc8d8517ce))))))) (q (q (q (q (q (q (w 0x275c42286ed0dc2 0x27bc30a8e130eb6 0x5b422d847505de 0x181c4118b4b12c2) (w 0xbcc19585270ace 0x25a233bc5f5069a 0xcbc0fe87110d82 0x40408f82a91002)) (q (w 0x2dbe0bb84c30c5e 0xa72620cdf512d1 0x1c1463681c9038e 0x47c0208a9302ba) (w 0x7d40fe87df1002 0x1b0c19782cf1882 0x1c0c3ad82710dda 0x18d45b7845b1bca))) (q (q (w 0x24fc440893d0c32 0xd340bb871d05de 0x182c5af42cf8a4e 0x143c154845b0c5e) (w 0x1eb436189d7065e 0x17bc16786990f6e 0x5dc2a9834d0a4e 0x25a40fe8800859f)) (q (w 0x116c2618101023e 0x1eb437689d70a1e 0x5dc167869b0f6e 0x258438e8e13108a) (w 0x17d41a686770c0e 0xb3e179832b0a4e 0x1b343ec80931515 0x196c494851103ea)))) (q (q (q (w 0x4d2288c32b12c2 0x17d66f7812b1c3a 0x25842fa8e211089 0x181c288892f11fe) (w 0x149c16785631766 0x11d416342cf85e6 0x17d612c804c8a23 0x248432d86071235)) (q (w 0xb3e17982cf0cef 0x2d54107856d1a35 0x19144e08d6885e7 0x377462a832e8adb) (w 0x2cbc3b687630d86 0x8044f78b2f137a 0x1864434884102ee 0xf242c247039c16))) (q (q (w 0x36242638881041e 0x19a444e47058256 0xc2425d49bd91f2 0x85431a8d5f0f8a) (w 0x304c54b81f50426 0x84e66e85270ace 0x2dbe4a286691151 0x1eb44eb850d07c6)) (q (w 0xbcc31a8c418d32 0x1e9c570845b0426 0x1c144de85270ed6 0xcac1678cdd0126) (w 0x84e1a689cb136e 0x116c31a8c731bc9 0x159c5388b95152e 0x3192179ccdd0a4e))))) (q (q (q (q (w 0x275c1978de50552 0x1edc3d681770d86 0x1052382cd671066 0x1d6c4eb86c30f5a) (w 0x29c606b87a8882b 0x315626185950c66 0x21040bb84151bc9 0x1c1462a845b0e4a)) (q (w 0x149c3b582f31102 0xb3c66e89b70656 0x30ba109c9cb0426 0x19a179c5f11a9a) (w 0xd3410940a38146 0x37bc70f84c68427 0xa4414544158256 0x182c5ec860b0ada))) (q (q (w 0x59c1f18b6f0bda 0x1eb44eb850f0a1a 0x149c31a86250d32 0xb3c54b845b0656) (w 0x107c20e839b0126 0x2d2c24b855f0822 0x158c5d98415137a 0xa2e1a689b70426)) (q (w 0x85c0af81c7016d 0x4ec3e684390fe2 0x15d4183807d0202 0x2f9c4cd89690ae6) (w 0x2ad44f786e50ec6 0x20cc2e2834d02ee 0x37da208c52711e6 0x31ea20ec4a70e06)))) (q (q (q (w 0x272c20e456d8636 0x84c14585630822 0x337454b42138a4e 0x84e1a682128517) (w 0x274a208c70f1a45 0x18aa20ec417083e 0x1f12312c6870b62 0x189425f47038cd2)) (q (w 0x1c1624b84a30c4b 0x1a3c4508b7f05f9 0x7d425d83070cd2 0x2e5431a8c130d0a) (w 0x149c2b3828b17d6 0x246c1a689190656 0xb3e1678213136e 0x1f424cdc21b0fa1))) (q (q (w 0x154c4cd8585183a 0xb3e1098919059e 0x1d8c4fc89cb1bb5 0xac5bb499b8aea) (w 0x2cb408c84c70772 0x266c0fa8dfd0fa2 0x125c2af8417083e 0x2ecc4db85271696)) (q (w 0x23c416789150882 0x7f46f442138426 0x47c0958803108e 0x1ebc5c542cf8202) (w 0x302402647af8402 0xb3c26383b91337 0xcbc33482a9115e 0x116c30a875b0d86)))))) (q (q (q (q (q (w 0x20946ce8a2f1696 0x252c49185270ace 0x255a167c213136e 0x373a54bc94b0cb6) (w 0x84c4a182cf0aa6 0x105433488ae859f 0x2d3442344159296 0x2d2c220845b082a)) (q (w 0xb3c2b18bb31262 0x84c48089230a4e 0x37fc4da4213936e 0x10564fc8dda859f) (w 0x13ac2b585ff059d 0x11d46d542cf8426 0xcac3b586471722 0x1ff22ffc9cb09d6))) (q (q (w 0x7de0fb894f1c2e 0x7da323c1f91c05 0x332c4ee89ef1396 0x13ac276834d0bfe) (w 0x127429382cf1b1a 0x26dc10984eb0af2 0xb3e6c3893e83ef 0x13ac4db81f718fe)) (q (w 0x121c6fb41f78426 0x2ad41008b22890f 0x24522bcc92f108a 0x82458f45ff9c0e) (w 0x26d647987f11ace 0x2774106809111b1 0x1c9246cc7d31256 0x262e4c589ef869a)))) (q (q (q (w 0x36344c589ef129d 0x1dac5c8845b1bce 0x171455a8b229317 0x182c3e149ef9066) (w 0x25840f88c5f181a 0x1274284820b0232 0x1b5419585ba8f87 0x149c3e185791302)) (q (w 0x149c4c586770996 0x84c24e8bb30ac6 0x1322bcc9b703ee 0x15ba2ddc34d11b2) (w 0x1c8c0958c61060e 0x18d43b687fd16de 0xd345b985731bda 0x38146168a8a8cef))) (q (q (w 0x13433b81f512d6 0x1dac27984cb0a4e 0x26dc4da85630b76 0x132c0fb857909e6) (w 0x26d42ff85270426 0x13cc0fb84cb0a4e 0x23c22bcc2130af2 0x21022ddc8f313de)) (q (w 0x121c2dd45ff9756 0x186429384a70af2 0x7de10981f70996 0x4ac4d481b703e1) (w 0x7de4e581f6890f 0x23c22bcc03f0175 0xf8c53545bb8882 0x1b56708891a8cef))))) (q (q (q (q (w 0x375c3e1c6071a05 0x80c1ba871913ae 0x20942938a2f061e 0x31fc4ab88031b3a) (w 0x250c10984eb09da 0x2bd45c548d983ee 0x9ac6aa49438402 0x250c423820b0656)) (q (w 0x24c4480895107c6 0x255c3e18a971246 0x158c26585270a12 0x7dc109849d1766) (w 0x1224126426b91b2 0x4043a58309027e 0x26a426486bb115e 0x256c03e83a1003a))) (q (q (w 0x1434423845b15c6 0x59c0bd817702f2 0x129c4a88dd707c6 0x240447588750c32) (w 0x28843b686d91246 0x8242b9876113ae 0x149c26584f31006 0x84c498826b1396)) (q (w 0x2b820fbc1f711b2 0x84e04984c30256 0x28c41a5865b1045 0x258419583e904d7) (w 0x363428787590913 0xec46a38a1502ce 0x2584026812b098e 0x26dc3b5821308b6)))) (q (q (q (w 0x1b66049832b03ea 0x1343e1c60f12c1 0x16144d6812b11b3 0x279c4f285270db2) (w 0x1b660fb832b0ab2 0x262e4788de91065 0x29ec4c28ad31405 0x1d640808488936b)) (q (w 0x27be6c989448913 0x3634617848915a5 0x379c6a18cbd13de 0x161255ac9b70913) (w 0x2ad40fa863108aa 0x47c4da898a8c63 0xebc22d84c70202 0x115468349b5876e))) (q (q (w 0x12264da8488956b 0x16144d6811f11b1 0x1b64318848903ea 0x27942a885550a4e) (w 0x7dc195855913ce 0x18c61d889928913 0x29ec67687751309 0x81c67646d993ae)) (q (w 0x349c26347759436 0x26d66f7812b034a 0xf8c263807d10dd 0x25844f7812b090e) (w 0x286a437cd8d0a4e 0x2bd667689850e3e 0x23cc478885b1025 0xe4c4da8960963f)))))))) (q (q (q (q (q (q (q (w 0x26dc3b58b470ac2 0x24c244832b03ee 0x2c8c4378de69647 0x26dc3b5821308b6) (w 0x19ec00d42138656 0x130c024845b0006 0x2f5438e811f10ae 0x379c4f8865f0fe2)) (q (w 0x20cc2e2834b10ce 0x232442a88ff1026 0x186425388f311ea 0x20e41a58dfa8007) (w 0x259c3fe401b9032 0x275c617881f129e 0x30423f8cd610ec2 0x1fc408f84c308b6))) (q (q (w 0x6e6658af50036 0x111440c81f91071 0x111400d8002888b 0x4041f48a7a8007) (w 0x11045978bc3139a 0x245441b834b197a 0x111400188f1102e 0xe10984890a4e)) (q (w 0x130c57080d70c65 0x2edc6c08ad28037 0x249c479892b1072 0x36045db47f18a4e) (w 0x215629388f71316 0x21546078de50bfd 0x156c1db845b0fe2 0xede29381f70aba)))) (q (q (q (w 0x257432d895b1251 0x1d5c263873f0742 0xf8c5698c2f0202 0x379c6a189ef02ee) (w 0x1fda1dbc527076e 0x2edc0fe83af166a 0x17fe4938a1b1072 0x131c08f82011405)) (q (w 0x297c6ae8bb7075e 0x8044b645ff8bfe 0xedc2ff87f19a86 0xc109848903ee) (w 0x47c1f440039c32 0x30bc43387590fca 0x21144208a030696 0x572109cccb100a))) (q (q (w 0x9aa1dbc0ef0226 0xe4c2ef426b8656 0x177e0968b1a8913 0x1daa001c9cb0005) (w 0xaa450e85ff8c1e 0x30bc3ad86c3065e 0x5b41a58855809a 0x24ac48a88f31032)) (q (w 0x18b417b8a9490cf 0x29743b582651b6e 0x281c4f285c907a6 0x21be320868719ba) (w 0x16ce09585b3098d 0x131c17081190641 0x287407185b1167a 0x1a1c50385b31356))))) (q (q (q (q (w 0x38e0498641157a 0x1dac4da89ab0c59 0x281c320809301c6 0x1074051823a81c7) (w 0x8841908bd50c1e 0x1c7c42040a3883e 0x2f0a190cde9100a 0x17a41908837197a)) (q (w 0x52c0a4898b0176 0x28742d884c70202 0x26cc051831b1356 0x105c20f82e106d2) (w 0x11d424b8561167a 0x376455e862508b6 0x19043438a0710ce 0x122407181a10a4e))) (q (q (w 0xcac0fb800310de 0x21bc24486410516 0x38c22281f70006 0xc437832b0912) (w 0x11d43d440a383ee 0x29743b58c390c5a 0xcac0518bb70b92 0x19043438cdd140e)) (q (w 0x228a001c1f70006 0x272c00140a38cd2 0x38e27489e48007 0x27c42b986d90ec1) (w 0x183c49441a18eea 0xc86497865b009a 0xc8420ec9e701c5 0x16c619581f70006)))) (q (q (q (w 0xd2c2b989cd07d1 0x16ce65d88131a8a 0x183c4f78bad0de9 0x17a42b8876113ae) (w 0x189608f84cb15f2 0x30bc03f886906dd 0xdf437689d7197e 0x2bdc109876d0ec2)) (q (w 0x18942228ccb0ae6 0xbbc1958619094e 0x132c0d0811f0b66 0x142429385b1009a) (w 0x7dc20e849d0912 0x6864e580030656 0x2ca418182570105 0xc1c18588a1023e))) (q (q (w 0x1db4026872306ea 0x205c103834b0ae6 0x14240d08921122a 0xcac293841d0912) (w 0xc24e84cb03ee 0x20c2ac83208107 0x89c2f141a183ee 0x5e437e86b308ce)) (q (w 0xde400e873302f6 0x29344ad8b27185e 0x15c43b08a2113ae 0x16941f1844115c6) (w 0x764b0898513e2 0x350a0bcc9b71bcd 0x4d41f180331286 0x5e4026860f13de)))))) (q (q (q (q (q (w 0xeec1ec83cb003a 0x186429384a70a12 0x290200ec49d0996 0x16fc0fa8a5f1746) (w 0x12dc1f189af058e 0x18b422d898308ea 0x23dc51e8937059e 0x9242ce85a30b3e)) (q (w 0xcac293801d12e2 0x15742ac80030996 0x760d081f70106 0x37946a180330099) (w 0x1a9c3b0845b13ae 0x4d4220812d0ae2 0xf2c30389611bce 0x149c284839707b2))) (q (q (w 0xb3a019c49d0996 0x7401989710c0e 0x15742ac80030342 0x7670c81f70106) (w 0x24ac40c816d10a9 0x3512019c4eb11e6 0x20e2b985710882 0x2dbc4de8bad0c55)) (q (w 0x34bc58f41798ed6 0x18ac22d86150a1a 0x275c026860f0ed6 0xcc26580830ec2) (w 0x190424e8b3d068e 0x7dc001801d09d6 0x321c63040338a4e 0x2284026860f0ed6)))) (q (q (q (w 0x1c8c2b783070612 0x132c29385730eda 0x190424e8b3d068e 0x1fd440b820503ee) (w 0x13ac019891509e6 0x1d6a019c003003a 0xf8c1a3850d19ce 0x1fe44ff845b060e)) (q (w 0x23dc51e8a49126e 0xcc5db89271232 0x13cc27581f70a4e 0x272c001801d09de) (w 0x1c3c1a5832e8007 0x4043f78d9f0dca 0x1d146958a1909da 0x441c783910ac2))) (q (q (w 0x5dc15480150016 0x234c2538b331062 0x33846da855e803b 0x2e32019c38f0722) (w 0x7401986410ab2 0xe446e886330c56 0xe1c1c683850702 0x2d7a001c32b0006)) (q (w 0x19da00ecafb0582 0x116c5268b910b12 0xd5c6e587250f5a 0x22d446088c7101a) (w 0x158c30780e482f7 0x80c40241a18ace 0x720fbc6470fca 0x6843b589611b5e))))) (q (q (q (q (w 0x76293800302f6 0x138c25f85b71695 0x159c00e84970f4e 0x182c072401d8ac6) (w 0x159c2b1801d02f7 0x84e0fc8824803b 0x159c072860f1bd5 0x7600e89210ac6)) (q (w 0x20b2163ce09115d 0x2dba185c8b51bc2 0xb1c190c6950be2 0x275c1dc87ad1812) (w 0x59c0f2850f098e 0xdbe10a87c710e6 0xa9c2e88d771731 0x131c19e8371047e))) (q (q (w 0x67c1dc805b00c2 0xdbc18588731a0a 0x116c275828b0c6a 0x189c32280e5172a) (w 0x2e5423a84eb0516 0x77409b8c428617 0x87410a87f5106e 0x21cc0b381af0fa2)) (q (w 0xd5c3db86ed0dc2 0x22e440b891d1936 0x1914313830b1246 0x6841458b950c6a) (w 0x159c001852703ea 0x4de2b1801d09d6 0x13ac66e870517d5 0x68409b8c128343)))) (q (q (q (w 0x158c00e84eb0ace 0x762b3856302f6 0x29209bc09700cd 0x30620bdc2bd04f2) (w 0x243c1fa41a199ca 0xd040bd833e8617 0xdbe3aa81de82f7 0x96e12d812d1549)) (q (w 0x50c0308185045d 0x28c49443818f0e 0xe3e0c282328147 0x1e0c4e68373165d) (w 0x4de0c0813686e7 0x268c0c2822f0679 0xe3a185c90f0616 0x1104217438f8312))) (q (q (w 0xfd63e589308797 0xb04657825505f9 0x6240c2885684ab 0xc2c5ad8960883b) (w 0x744db876b1322 0x2bec4b044b78006 0x1322b1c76b0f12 0x26dc4c88563096e)) (q (w 0x60460244b78006 0x26ac17b8a5c8ac7 0x18d4316868b0d0e 0x14344eb87ad0d2a) (w 0x220462a845b08ea 0x225a2b3c52709d6 0x2f8424345898cd2 0x256c2d58676890f))))))) (q (q (q (q (q (w 0x2cbc3b08a21149a 0x30b4243882d0402 0xf8c293804d0b12 0x22ec46388b51182) (w 0x22fc1f185f10ace 0x22f445a88c1118e 0xa0c55444878ed6 0x30b442b841d0c26)) (q (w 0x159e3b589bd0bbe 0x143c4eb87ad0641 0x18d4313833f02ce 0x2d044c9845b152a) (w 0x33743b5830b0762 0x18d422d8c408643 0xf4c1e48687097e 0xc841a381c51a36))) (q (q (w 0x337444085570a4e 0x159c02682c709d6 0x121c2758cdd1102 0x744db84b70006) (w 0x159e141822e8643 0xe0430981bf1552 0xc843b585df185a 0x121c2758cdd1102)) (q (w 0x744db8003096e 0x4de14181368643 0x7144d18b310901 0x6042b1830b026e) (w 0x1eb43588340826f 0xf8c179869502ce 0x1d8442f44818be2 0x5e44c189d70146)))) (q (q (q (w 0x5e6265876b0c56 0x9d22d5c12f1611 0x14411b85ab0032 0x116c1be80c904e2) (w 0xd1c52687250bc2 0x1a5424081670f5a 0x17c40bc863505e6 0x13cc5b782c707c6)) (q (w 0x15d42d486cc8033 0x1cfc3b08bf70c2e 0x275c2f884410d7e 0x2dbc1f1850d0eae) (w 0x2d2c163845b0146 0x2ecc6ec81370032 0x1e9c2af89bd083e 0xc24383210ed6))) (q (q (w 0x149c00e89b7096e 0x159c1a24019809a 0xb046048381037e 0x64616804d0193) (w 0xc00e84b7090e 0x32200cc9b70ed6 0x246c00e8e11185a 0x1dac00180191172)) (q (w 0x182c00c8885136e 0x12745a54019809a 0x162445f401d892e 0x26dc33488be8193) (w 0x161209bc003112e 0x25820bcc455042a 0x80442241bf8c0e 0x8044154237925e))))) (q (q (q (w 0x197c11b43219146 0x35746f988388903 0x1276275886e890f 0x12de0f68dbf03e5) (w 0x35fc153807d1ab5 0x38343b687230c76 0x11143e985e90106 0x274c1348cc08107)) (q (w 0x12dc11080830176 0x132c2798983014a 0xccc1cd8417083e 0x1584145834706c2) (w 0x276c3158b3d167e 0x183c3b58bef168e 0x122432081370a4e 0x13400c88d9093a))) (w 0x107 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8966113035201688485947),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80274013634694),(12,76171292748756839694975170),(13,73450582442805770187129014),(14,69521389057112788866498754),(15,114910240563337),(17,109962371203209),(21,118761685377159),(25,9298253509369731408067),(30,65289410570967669760229511),(34,968361341193633816),(37,5111781306086415285293226949607455),(38,174),(43,770203506942501000),(60,9187491965288492302489),(65,4929204956426936753499416722587804),(71,7933036814230610911367),(73,1094493471136538771),(76,851282596369686674),(78,1117027414004408500),(79,68917073721254765286047891),(81,126458871070816),(82,1026919683100868776),(99,777460802746696892727100358698),(100,126456320933946),(102,127242468005662085500534803),(103,534854176828936409132123234440),(104,720663361621237907),(113,76472970819354333613318338),(114,133605763907758),(118,13577366647034503503951),(121,64383048328715367900954771),(134,123624471422195407838773273),(154,1117019163707097185),(155,73450397984372232077918390),(158,7674566196924947480715),(160,1121529911972421813),(161,1094478076094898330),(171,537330963638765373199603695760),(176,4381525416582647045594305558364296),(188,1013428676904345745),(189,73450656103665879947215002),(200,8080642278820653785222),(206,837756402579759239),(208,65289927304997659861041304),(209,8412728724089973891266),(216,309514329630138465305336471574),(217,5760867891106229390697611940495370),(218,70730536237648054674604166),(223,16644923574),(228,121508719665298),(236,1558361475654434842),(243,626472924476817990714052501698),(251,86871888822305),(264,14362820694),(265,1134992876326101023),(274,161631833481222),(276,4206308038458818846738),(277,445884951620042758),(278,873790146729820294),(279,873792345753075846),(280,873796743799586950),(281,124804368777350),(283,1117015863494377505),(284,873791246241448070),(285,873793445264703622),(286,873797843311214726),(293,1026919682631073959),(294,12470512451469814947858),(298,616567590331079147607972741289),(301,8966158069546815512711),(302,8966090515553747280019),(303,6383294111765278867592),(304,1035927981128999046),(306,76473745596118426715701408),(307,1049465169229701254),(309,1117019161894559803),(313,1139539913106481325),(314,2435231450148756340742),(315,3911160132179350274058),(320,1094475876803010707),(323,824246153520562329),(325,1121530463070650568),(326,124806113878154),(327,1053944578930204810),(345,11289920813158069854226),(355,138553901629564),(356,1089971177462849682),(357,1089973376486105234),(359,16644882661),(360,103916131229862),(361,25942769225122153660684405521167855158816384720922),(363,16242098350),(364,128150416794022560659816468),(377,37783211989518006096617498),(384,1090000867967975594),(389,73449401725068867697614982),(400,1008906382692761633),(402,136351858475160),(403,968361341596418201),(413,6936818042713054355603),(425,2974031),(426,14020966716625668972576),(438,138551150198940),(439,264946977058585738679398121486),(441,1634859997224099901),(448,73449401725068868234485894),(452,130306826453197),(453,14499591248083033849922),(455,1022419930287661190),(467,16617114724944771795730637837180223498),(469,12027736550504451858438),(475,65289927079803932852248712),(476,1035941177416278150),(479,5132066197314388150353245138157755),(480,1139547610359202005),(482,13578388964699202461728),(483,125732122559049518329413640),(485,1504255607157866510),(491,75264635291046463315312792),(494,65289669010057027776749704),(498,57491443542417847953778846112267059206),(499,2974049),(500,129361814882669232803545114),(501,12175328513094859710474),(506,1135035763991093344),(509,1053962173398221003),(510,73148720008353628869181578),(511,8634062630277010899082),(512,1053962173263995018),(517,4206308054402073018419),(520,1032515439619671655611281924127),(521,9298262528113656627335),(522,126039150752905031951532091),(526,7600900817820719300686),(531,1040449725516931207),(532,614083246406513842272831848534),(538,3984965147614729855008),(545,599232500292500697545736077446),(546,123155906789409),(547,123708749971630),(548,824246703410585742),(549,8412670175645416308881),(551,56825306493165181198278796),(559,1121529912375042229),(560,9003105606939157643476),(563,194621209362531),(571,1094495670428213395),(572,1089990970954121427),(573,981902380739747986),(574,599233709255209296722970951818),(575,1089990970819895442),(576,1117015863493845025),(577,114857140170669537048207420),(579,123155906756641),(580,1008927827197239452),(582,1089990971155439762),(583,6715331001493094449206),(584,16644980950),(590,5132066197314314367882199597506754),(596,29319845736439718850330655),(603,67706302975003145121497238),(605,4612208486565724749856),(608,7969961829224621981831),(610,8412701700842472407194),(616,74961665781691036130656342),(619,2515266406971510306941989988876316),(624,1116988924453019768),(636,9187505488733100589209),(640,1121523314298642585),(641,1135044011537080521),(642,5132066197314019215469570044534936),(648,73450176591902205642440883),(650,547235694022723810578241470606),(652,66800641758581733673123996),(653,626472924144776597936163848386),(663,15436898479),(670,8966176069101918019757),(675,9335079443522806939842),(677,7674606727122570559628),(689,7932942221043364503687),(690,3984965147614998290464),(691,7158178969948368552070),(694,1121514516997619865),(695,1441205211099496473),(700,7674606730971398152332),(709,118211795427475),(711,1117027414004367540),(712,16242229475),(713,8634067138824709456011),(714,1121514518809747640),(715,1621361843598311496),(716,37480722275694266527842370),(717,4612167953620597694493),(727,846779544618852499),(733,981897974974726225),(734,8412701696994047139994),(738,1008919576832491553),(739,13724918087124272185396),(742,8965959893569615552647),(743,1117020816129319062),(744,128108541313192),(745,9298140884736309698590),(747,9187568539678377894089),(751,972895730502393991),(754,1094502817254269082),(755,9335174031210683580598),(756,113259362132049),(757,1013424278857834649),(762,15503646887),(763,8412728714190879137937),(766,9187573047126564462797),(767,15705333935),(768,9298226494914899878030),(769,824246703410520199),(770,130307833036972),(781,1094498968963309715),(782,4206308040108220506130),(785,76473745605103084304244904),(792,8412683683695116361863),(796,36272091640017462015459362),(797,175934276075552),(798,100616656593031),(799,1139531116342124698),(804,1139544311555645621),(808,76473708765685620539818156),(809,1139513522210095258),(810,1135043461982617785),(811,1135043461982617780),(822,14905509706191610757174),(827,13356005718149586182223),(830,69521204589669852747317382),(834,134704335896755),(847,8412710713539151020189),(849,3579064710502537232398),(851,8412710711340798935190),(854,76473561155699287719903404),(855,14351864145614343323654),(857,14499438098204019736582),(858,14647012050793696149510),(859,213311967100962),(860,14942159955973048975366),(861,15089733908562725388294),(862,224856839192610),(863,3481969),(864,3514655),(865,3547451),(866,12765709898993713274909),(868,3318029),(869,3350797),(870,1035914782559707169),(871,116009685147786),(872,297140974714950986839901093940),(873,118477903405421912725274630),(874,126458468417626),(875,3449113),(878,3416349),(879,3514653),(881,3383583),(885,6715308475241841565725),(886,3547423),(887,100953275899650753730043978),(888,37783211944481459865616416),(889,3187015),(891,222108060123170),(892,788217906391629963),(895,8966176086144348250251),(896,1089970077414260850),(897,12214992999),(899,3219763),(900,819742553087795254),(902,3383611),(903,3416379),(905,3121467),(906,3350845),(907,80273610948675),(910,1094493471136735379),(911,32342344752912630836101149),(913,3547457),(914,37782879880570134554337340),(915,1121529913046376658),(916,1121529913046393045),(917,14942313105852063088706),(918,711649014735487006),(919,15052993570294320398402),(920,1035908187906162790),(922,1139531665762648237),(923,1089951383434608754),(925,3984965138268276998214),(927,3481935),(928,3514703),(930,702641815480746012),(931,282280555275775397087943393298),(932,1116972981198831736),(934,2892119),(935,3449175),(936,116010826260627),(937,101167352135815),(940,3514715),(942,8966104026352293486731),(943,1053922586415644778),(946,5829828728713110102049),(948,73450729886136376067539078),(949,15705358563),(951,1859759),(952,136355885244595),(955,3383655),(957,57128644878783260614418486),(958,4612208495364770857040),(959,3416427),(960,3481963),(962,1711489362825216060),(963,1094478076094898346),(964,136355885326525),(966,2434136767347830231678982132613144),(967,8966104026902922125513),(968,1135030266030686301),(969,122408351372412926619615298),(971,134706416558269),(972,626456299680560257235109888134),(973,927841585306673206),(974,1013428126947156118),(976,563003285641297949),(977,6715403060186577027126),(978,62871558931738411075223692),(979,133605831188693),(981,133605831123122),(983,29319845736435871566487583),(984,37783211994004011390222362),(988,1585386372356243487),(992,968389380350853254),(993,16644489391),(1003,1013426478418354370),(1011,684627416971264024),(1016,1117019166458757153),(1027,139104597278893),(1043,1441184320109936669),(1044,136351656902713),(1060,1058448728716075162),(1061,873792346357121158),(1062,819735405792378934),(1063,837749804301860922),(1064,1058448728715903115),(1065,1508723469435748366),(1067,927821796849270862),(1068,8412728728487013326993),(1069,12765583798204147130397),(1073,1008886590141939808),(1077,23879015370781403396653070),(1081,9298001285247925452954),(1083,1135006073687965820),(1085,123615100291544634567647238),(1088,8412728729037172129949),(1091,1441184319908610073),(1092,102816485294234),(1093,819754099772031030),(1095,133605831155925),(1098,981904030141407378),(1103,15436791990),(1115,6973711533059362496566),(1132,2031798),(1153,126458468679770),(1155,68915671624574580175495336),(1157,5801338663746843266007961497813024),(1158,128658297241706),(1159,846779546028187787),(1160,12550774955),(1188,133605830647955),(1196,1094495120471548102),(1197,1504255607157899334),(1199,1026942225639678146),(1200,16644882614),(1201,2629919),(1202,1445673074652561430),(1204,10551947470165694996502),(1205,123155504037921),(1206,136354878718048),(1207,8264979067335235330075),(1208,8412692696941886718105),(1209,1585320401054597151),(1210,8486484160886587252763),(1211,1589788262728417302),(1212,207),(1213,68917073748282960992985282),(1214,1013397337870123150),(1215,1013412731167154318),(1216,126458870571104),(1217,119861331779735),(1219,1094495670428688586),(1220,1026940026280878283),(1222,986376289995858059),(1223,623997044361353740367232049351),(1224,136354878406714),(1226,15436791929),(1227,16644882646),(1228,10551947470165694996494),(1229,118209782366343),(1230,1589821252104241226),(1231,16644751542),(1232,123155906691105),(1233,8965991420966902775942),(1234,1013406134097330321),(1235,9150125523854927757336),(1236,968374535870169230),(1238,118211527385238),(1239,29319845736440270149992480),(1240,118761684787223),(1243,231),(1244,1121523864993988761),(1245,136351858401432),(1246,126457663111246),(1247,1013428124329910414),(1248,968361891486449817),(1249,6899902026121131114550),(1250,8929061902373466005673),(1251,963850593868234838),(1252,7895994680904189681750),(1253,235),(1254,3514721),(1255,1094478076094660755),(1256,3579078221848289452046),(1258,601707171482019217629267410998),(1259,3383643),(1260,2892123),(1261,1121529913046163637),(1262,37782879880570134352855066),(1263,1134987379708313724),(1264,9187505488733838868674),(1265,626466576952123673864243265696),(1266,9335079445721964413122),(1268,878304192523108507),(1269,1058466323049701515),(1270,14765744323),(1271,136355147202666),(1273,117659959279646),(1274,1040432131183337622),(1275,4612172457219889520669),(1276,3416445),(1277,36271464193988486148407320),(1278,14315123807345938333762),(1279,16980418748),(1280,136353804435486),(1281,136351656951838),(1282,1013412731167121555),(1283,1139547611231617208),(1284,133606032556210),(1285,1094478076094898315),(1286,842270997591875723),(1287,986391133402873998),(1288,986407080079843475),(1289,569518917071996022524854132870),(1290,788217356300238987),(1291,842269348257251467),(1292,14430003350),(1294,1139547611231699122),(1295,986406526632845459),(1296,3383631),(1297,2892111),(1298,29319698112943135964528654),(1299,3416411),(1300,1139547611231748312),(1301,2744607),(1302,990912328639307915),(1303,138548934582331),(1304,1035930179346415677),(1305,1089973374874959933),(1306,103366643761299),(1307,1013428677710037149),(1308,95667310641286),(1309,121508115734677),(1311,972895731307430035),(1313,1035923583082487942),(1314,16242098279),(1315,8486340030308973068315),(1317,9298172442926029996188),(1318,3383659),(1319,136351858475181),(1320,1711436585058926652),(1321,118761685803158),(1322,8929206035155875692742),(1323,102816753819802),(1324,2213875032012842336282),(1325,5756041752418271895585),(1326,128107534688406),(1327,125904685375521),(1328,8265127720761850642528),(1329,564568667961421533672442667153),(1330,1026919682631098536),(1331,990912328639144095),(1332,1711436585663029340),(1333,1630371791766306890),(1334,1711436585662906397),(1335,1008902534469902432),(1336,102266997989527),(1337,1008892086827352125),(1338,14698438810),(1339,1013428127551529110),(1340,1094495120404332698),(1342,118211594215559),(1343,8412710712439907877058),(1344,9039931536143424225474),(1345,8412728726839155589314),(1346,76171514204269013838307544),(1347,8043730777923791315082),(1348,9187505493132019597506),(1349,7932924198398517723281),(1350,623997044361362754163825082568),(1351,133055269552158),(1352,8412728729038447247554),(1353,65288746528717261354746001),(1354,75264635376617605148623000),(1355,138555109982332),(1356,1292583126337929242),(1357,37782879907585684803240006),(1358,68917073721255861844885649),(1359,9298280542513307254996),(1360,8597209675625951494338),(1361,720663361889640587),(1362,1094477526070509718),(1363,123709555318944),(1364,1094477526070542490),(1365,123709823721632),(1366,7969961822627082592394),(1367,1013412731167056011),(1368,1094495120471548054),(1369,968361891486376071),(1370,1013428676904296593),(1371,1094498968963555482),(1372,1013405584341549195),(1373,1139544861244612796),(1374,136905573990569),(1375,118211594494102),(1376,1135011021960085660),(1377,995408227322675336),(1378,1139544861848600780),(1379,9187568541327712297144),(1380,873796744135131270),(1381,120410617782426),(1382,6973675491067398676618),(1383,10551929440923711389721),(1384,1094498968359362743),(1386,1099011915513651410),(1387,1121520016703504534),(1388,8634067138824709456076),(1389,1441220603993653277),(1390,9335147004664445837516),(1391,104576695564619044209549341),(1392,8966135548799832473746),(1394,64986588856281901023961222),(1395,8412728726838417309849),(1396,104576031414278396255133725),(1397,134702725243050),(1398,1292586425275514912),(1399,708171221535739103332985470998),(1400,62871522074282909435568268),(1401,12765709902292852490266),(1403,29319845736440270149648410),(1404,788217356233130129),(1405,1099011914909311159),(1406,1657384043413250121),(1407,8486470663288824971407),(1408,810742502202245148),(1409,1589814654229102662),(1410,29319698112943136233275424),(1411,73450656243292862095245459),(1412,8486470663288824971398),(1413,69521315270132644193656966),(1414,29319698112917294823981078),(1415,1657384043480358991),(1416,1094498968963571890),(1417,1094498968963571893),(1418,61057026490673648194666635),(1419,626471110608410154864590667915),(1420,1585320401054588960),(1422,73450582456316567458594962),(1424,8929066404873044705419),(1426,842269348726947979),(1428,1040432681274695830),(1429,1121520016703463627),(1431,1585320401323024416),(1432,968376734960574611),(1433,107214665932886),(1434,972895730301067417),(1435,1878069771875745852),(1436,1657393389530579024),(1437,601708682971479263127449272524),(1438,76473561110659443088392348),(1439,42041784876348427154792627861454028955),(1440,118761685926023),(1441,12987070831177165439005),(1442,76171514204267911373545639),(1443,1139544311555875029),(1444,76473745663669672883962008),(1445,69521204589670402503540930),(1447,1139547611231781084),(1448,109413756493959),(1449,995413729444282515),(1450,75264635318071910108684488),(1451,7932924206644854997131),(1452,1121520017039089872),(1453,76171477315281164759916679),(1454,1032515441575152628765896966170),(1456,123708816728209),(1457,130307229155533),(1458,1089990971021205705),(1459,842270998598467723),(1460,1121529913046130869),(1461,58639691477383589835980938),(1462,76473524203656097062863002),(1463,128658296979562),(1464,1089992620221554834),(1466,1121496923670519958),(1468,1013427028308377744),(1469,1053937981860438159),(1470,1058469622188753101),(1471,128108541313191),(1472,626472924476817976968210743453),(1473,9335174031210079281335),(1474,1504255607157899278),(1475,986391134678106271),(1476,788217906391597191),(1479,8301994203254759858316),(1480,9298276039463033012434),(1481,8929264583050610270409),(1482,616563661100750440629039333570),(1483,3579064710502537543712),(1484,6715403066234830438534),(1485,846779545692659851),(1486,123709354016928),(1487,133055739748507),(1488,75263934301257564868436168),(1490,810742502202261534),(1491,824256600088977543),(1492,4612231007314788188192),(1495,76171477315281164759933111),(1496,4361178634399294756335854894129287),(1498,972895731106177177),(1499,9335079443521531822237),(1500,1139544311555596466),(1501,1139544311555612853),(1502,1135043461982617789),(1503,1040450275608019079),(1504,8929066404872709161106),(1505,29319845686869884500394006),(1506,76473745663672971553325268),(1507,1058449279075721355),(1508,87421443252359),(1509,995415378779332754),(1510,828762947488833683),(1511,777500098112323837167787278395),(1512,599233709292125307270466224332),(1513,1094477526137757862),(1515,1139544861848338604),(1517,117112015798416),(1518,37782916796570231252451357),(1519,8929061901822569136274),(1520,96217938935951),(1521,833262149740863630),(1522,1013397337601654926),(1523,1441220604195176480),(1524,990912328638898323),(1525,616567590294190183953049755848),(1526,9298276039463032750258),(1527,1099011912761753775),(1528,9187577545778120958102),(1529,75264598406562216347639958),(1530,73146875099735434166681735),(1531,12322906976431257542726),(1532,12322906976431257542670),(1533,968361891486474387),(1534,73450730012249808406995078),(1535,6826115058623392628870),(1536,6899888524119080394894),(1537,56524034363529498866114703),(1538,968370137823658119),(1539,7932924197847889428614),(1540,968374537145409671),(1541,136904567431383),(1545,76170628652458287555674268),(1546,1139547611231781052),(1547,1053929182612791326),(1548,65289927304997658451706002),(1549,788223404419457159),(1550,8412728724089973784721),(1551,76473265980763713637466300),(1552,1121530463070388391),(1553,75264044999739153810210976),(1554,990912328102027403),(1555,1058466873409249419),(1556,963872035687309342),(1557,65289410570967669760229521),(1558,1094498968694874259),(1560,990912328639144093),(1561,4908912642396202648349303235002568),(1562,9298212923638247186507),(1563,6752183951195412414550),(1564,70428415467721786926940354),(1565,1094503367748239538),(1566,5132051337498636936644635561001099),(1567,941344690761965702),(1569,4612208486565456117789),(1570,58639839069350577686372486),(1571,896308694488260742),(1572,68917073739262014017216666),(1573,68917073721255315042222240),(1574,7158165463545855164550),(1575,716156463526002742),(1576,1008925627905581208),(1577,117570471193471488694116358),(1579,104576695564622343550132250),(1580,8486470661086043488339),(1581,74960226922158432969752718),(1582,37782879903088682245521440),(1583,824246703410618515),(1584,9187577528183787217046),(1585,68917073739274662092333259),(1587,824246703410593945),(1588,1099011915244781735),(1589,1121523863249158325),(1590,1116991675178483832),(1591,87421711687819),(1592,123159664549984),(1594,4612208486017445126173),(1595,128103306305670),(1596,7674777876003038527624),(1598,1139540463198101692),(1599,68917073748281861346967709),(1600,56826413437437686706421902),(1601,124806650757288),(1602,8412557571359201657000),(1603,76473745663672971553079447),(1604,8412526040113757872262),(1605,1135041812513841332),(1606,9150566931049000927325),(1607,136903225057464),(1608,623997044361362754164160659656),(1609,1099011914909573335),(1610,1094495120471548039),(1611,37782879903081534144643101),(1612,1012654900665982928595003260938),(1613,1711436585058926621),(1614,68915671624569631903293594),(1615,1094477526137757831),(1616,68915671629080378624761991),(1617,65289853522512868277403784),(1618,52896334436872588398510110),(1619,842270998262898835),(1620,968375087236792467),(1621,1040432681274720431),(1622,127004197077022),(1623,1121521114201645228),(1624,1094495120404078731),(1625,68917073707745065244491800),(1626,9039737850567819231261),(1627,824254950418882710),(1628,846779546028318867),(1630,981870484633411611),(1632,1139547611231748280),(1633,8265123242997524987979),(1634,16242229430),(1635,1008905284121591904),(1636,98967590600848),(1637,711654509138894875),(1638,1035926881885814886),(1639,8966144560948835467414),(1640,1094502817254269129),(1641,1094495120404390089),(1642,1842027227270045730),(1643,65289927305004256930644102),(1644,74962366942651357987012755),(1645,1441184869798633497),(1646,16711983320),(1648,138555110088899),(1649,1099011913835569335),(1652,8301877102517555536017),(1653,1597584),(1655,73450287285873046319087750),(1656,123315045737123898500644930),(1657,56825306493165181198278795),(1658,788217906391629969),(1659,7158160953350030549130),(1660,76472675437228434505547921),(1661,1121530462734844057),(1662,117653515804703),(1663,1013428677307007121),(1664,68917073725751215135105169),(1665,138553901154425),(1668,14362787926),(1669,76472970648196653763477643),(1670,1139547611231649980),(1671,8966135553199758000274),(1672,7708172341677700124820318760296474),(1673,8080601748622762098766),(1674,68917073725761113021481105),(1675,66498483964537087903039633),(1676,75264044999732556740444320),(1677,75264044999732556069077149),(1678,66196547657538609962229900),(1679,76472675473257231524511897),(1680,76472970819351583693226144),(1682,16644751535),(1684,6752197464743073595422),(1685,14497276099),(1686,62870046285209169762017416),(1688,85771571437601),(1689,8634098644228005576842),(1690,8154420235271450837128),(1691,126456924520550),(1692,6973711525362110013470),(1693,1053955570891857998),(1694,4624926718783162843926515575586956),(1695,65289853400915678606860424),(1696,16242229462),(1697,136354878177310),(1699,74960558977053760920043654),(1700,5111711970866114490478215791067284),(1701,104576031436796394391986205),(1703,133053122068510),(1704,15436529779),(1705,73450656238788712510881960),(1707,128658296430698),(1708,10551974491763392094230),(1710,86871619936289),(1711,126456052252696),(1713,138553901891708),(1714,136353804419100),(1717,626472924476817994559859818664),(1718,69521167673662056447795350),(1719,9298276039463033053394),(1720,66800715464475091397607563),(1721,8523418197380820164758),(1722,1022435325195247754),(1724,16644980966),(1725,133056343687246),(1726,74961665925842512922214550),(1729,990912328303599755),(1733,126458199769116),(1734,136354878668890),(1735,8302012232500166361208),(1736,8966104026349407748235),(1738,554660007572326078031594610824),(1739,50780788066544879878111366),(1740,134156727894211),(1741,74961702814824861019668632),(1743,10551803339584254976022),(1744,56524034363538295227605134),(1745,7158178974346951868550),(1746,4564077006535383658608659358941318),(1747,56524034363529498933182603),(1748,40380067307745012927016967075641491650),(1750,11584825526706189361181),(1751,9298276039460415529135),(1752,6752224489640446550161),(1753,55616380669045303061651592),(1756,623996742166607659126263726214),(1757,8929174493463661822102),(1758,968370137823649937),(1760,8966171583096624423118),(1761,7748470262960195641433),(1762,12986944727088460202013),(1763,85772108693537),(1764,136904567079064),(1766,972895731106586825),(1768,133603750527158),(1769,954879131560116373),(1770,534854175943384603354314457224),(1774,8458388797232750554108603306311706),(1775,87971601817739),(1777,85771570913311),(1778,12765561280206010277919),(1779,136354878570574),(1783,569517707998561919610821795994),(1784,1053965468711075873),(1788,104881067035472992015745050),(1792,981871590655082529),(1794,1035927980054683681),(1798,126456052301854),(1799,1008926173902356513),(1805,1873550777474736160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a2afcc831ad5 0x6240e540839396 0x18c40a381490462 0x287454a82c514ba) (w 0x2e045eb876b0536 0x27fc4f086870b92 0x1322b0c64106c6 0x15842f385898ede)) (q (w 0xd8c4ff8bb70aba 0x15742ad8559077e 0x6409b88d90106 0x4de4db89908107) (w 0x177c42543bf8006 0x279407181430f0e 0x30b457d85a30f12 0xefc04180190b12))) (q (q (w 0x1e2450584d081c7 0x1dac3098afb1812 0x38c16084a7136e 0x2c221dfc083077e) (w 0x44461681b50b6e 0x1c0068cd908ea 0x272c04180e3077e 0x4461b0853c81c7)) (q (w 0x132c391863b140d 0xd1c28689af0eb6 0x743158b3d08b6 0x122410389b70ed6) (w 0xf8c3208527101a 0x22ec45a88b91182 0xc00c80e3093a 0x1dac17b8a1c836b)))) (q (q (q (w 0x281c34385c914ba 0x6d42ae8bb713c2 0x6407186410106 0x6d64e58003117a) (w 0xd741b082551905 0x2e0c12d82331416 0x9563208ce308ea 0x32bc503898305fd)) (q (w 0x338c12a876b0222 0x6d43208b830582 0x6600c808301c6 0x54568865f1099) (w 0xe1c1c2800b0022 0xcc315864111d2 0x641c383851166 0x378c3df40038006))) (q (q (w 0x2d2c00e8c328033 0x19944a940338006 0x196445640838cbe 0x2e4a041c0831156) (w 0x8ba071c88118fe 0x4461828c09024a 0x2962025c04b1089 0x2ca418283070552)) (q (w 0x2d945ca41b584b2 0x149c496845b16b2 0x23945748d4b0a26 0x247c47e83e302d6) (w 0x9566bc8947148a 0x1e5c1ba833f1465 0x37c3a88687060e 0xcc5cf847f14ba))))) (q (q (q (q (w 0x2fdc21c857d092e 0x13ac26384c30742 0x24b447e891f11ca 0x1d840ee81011b8a) (w 0x275c39186ed0e7e 0x35e412a875b0eae 0x251c0d48cc5148a 0x23f448f816b03f2)) (q (w 0xd76548803284ab 0x22fa1dfc3871b31 0x29d2244c81d06a2 0x2b1c2be449793d2) (w 0x134662288c2893b 0x13229ec9b1085d 0x1ac0e6455b95f2 0x1586296891e8abb))) (q (q (w 0x1f72071c54501c5 0x137439745a98436 0x26dc66245ab89b2 0x1c8c66d45b185de) (w 0x253430588908b67 0x90413681608b6f 0x33ec4dc85d10932 0xc6c0068a770986)) (q (w 0xac10f80a1023e 0x155454640a189d6 0x49404f8b530bae 0x114439b8b591422) (w 0x16c4455893b0112 0x2d6204fc4eb0056 0x184405041618a86 0x27e2d888ab013e)))) (q (q (q (w 0x27a050c11f043d 0x284261409f8c1a 0x11340d18b550932 0x16c445588e51276) (w 0x3242050c60d09d6 0x9b6472893b13ca 0x9b41d685150bad 0x28228ac4eb16b2)) (q (w 0x27c306851508a2 0x2e840d1409f8b52 0x27c2c08585089a 0x27e472893b09d6) (w 0x27e04f860d1a81 0x2d643cb8bf104d9 0x131c1d0842f0872 0x27c47e81e10202))) (q (q (w 0x1b8c4db8d4109d6 0x7f41ba87191442 0x16c4455831b0ffe 0x28618383471086) (w 0xee41e480b50fb9 0x95c17c8ae5098e 0xa5c050807d054e 0xc6418d87010522)) (q (w 0x3504275809f062a 0x16c4455804d136e 0xd8c6c18acc8143 0x271417e8b2b098a) (w 0x17445bf839f08fe 0xf4c3a884991916 0x127417487971872 0x134050868b0d1e)))))) (q (q (q (q (q (w 0x16c445588e51276 0x26dc6a084eb013e 0xe7c20c8c1e8143 0x239449d8c8f151a) (w 0x367c268804c893b 0xd5c34c87b70dda 0x150c2a289551042 0x40408f8a550ffe)) (q (w 0x2e7c2ef8a5d079a 0x12745ac852704da 0x1a3c31a8c390932 0x16c445588e50d16) (w 0x3504275809f1086 0x367a24ec0a1136e 0x2b6c46187190dc6 0x15144aa88731042))) (q (q (w 0x40417b8a551576 0x1a0452e83cd173e 0x28404f88e51872 0x1ffc0fe8315060e) (w 0x16c4455849d0636 0x13ac13683951086 0x16da050c9b71a82 0x150c2ac882104aa)) (q (w 0x27c49d80a1150a 0x210c4db8d4109d6 0x95622a87dc8143 0x2d5424c8c1d0fb9) (w 0x2845ac8255172a 0x24ec04f89b71a82 0x65c5ef409f91ca 0xee406e803108fe)))) (q (q (q (w 0x2d5424c81a31bde 0x131c472893b135a 0x16c4455812b0986 0x2866a084eb013e) (w 0x2842c282150fb9 0x26dc04f8d4109d6 0x27c4db8d78813f 0x28615b8ca8813f)) (q (w 0x247a12ac125147d 0x1a8c39b83e31616 0x22ac03e8087011a 0x23f404f892d0b62) (w 0x88403b80b484db 0x37418c8ae51352 0xade0928b090ea2 0xa9c18c82831389))) (q (q (w 0x1bc05a8023008e 0x16c445582b70e6e 0xc644834047813e 0x30241818bdf054e) (w 0xade003812d04ae 0x2784277826d008e 0x239449d84cb09e6 0x11e0fa85b11156)) (q (w 0xa9c05a82f915c9 0xc6c380827b00da 0x16c445582b7062a 0x47c6ca426d9276) (w 0x174452e83db0256 0x16c4455826d0d1e 0x2c944e243db813e 0x22ac1ed8319049e))))) (q (q (q (q (w 0x1d411043db8b62 0x2b944d48701016a 0x37418a83190636 0x1cdc09284c30ea2) (w 0x22ac49d82b707b6 0xc1215bc09f0b62 0x1cdc09284c301be 0xadc0158087054a)) (q (w 0x182c308894d008e 0x11e2d888ab0c1e 0xade21d852b0ae9 0x1f7224ec1250e6d) (w 0x193c5eb44d1810e 0x131420784568a2b 0x1ac6cb8047191e 0x5dc4e28821123e))) (q (q (w 0x134449d832b02d2 0x59c09681250e6e 0x23f422087dd161a 0x357408088430c22) (w 0x183c6a0812b023e 0x27c49685b11156 0x11c6d388c2808f 0x1cdc2688b0d02ce)) (q (w 0x47c6ae812d024a 0x183c6a0812b1086 0x110408085b11156 0x27c496861111fa) (w 0xa0c0cd8da0808f 0x1f7464783da881f 0x295420789c50ba2 0x1a2c61c84bd0932)))) (q (q (q (w 0x184402384cb0d1e 0x4b4092873709a2 0x16c4455860f1a82 0xb7c610404791ca) (w 0x11c17f83030596 0x342d888ab0c1e 0x2d140cd8d0a85bf 0x24ec16f86110886)) (q (w 0x93c3078d4105fe 0x22ac023830304ae 0x2e1216fc00d0b62 0x31e43ee43db9456) (w 0x27c49685770872 0x8b43a887c0881f 0x11c181825705be 0x22ac472860f1a82))) (q (q (w 0x4b424e40478b62 0xbd46dd87c085bf 0xc54165800705ee 0x12762d888ab008e) (w 0x127425ec60f1a81 0xc1416f84bc893b 0x174216fc5b11156 0xa6c0e944c594ba)) (q (w 0x20843d785270d56 0x26a438f83e31086 0x34c4a68441123e 0xa9447e8b0b01ba) (w 0x350430887c10c16 0x96412b82f9045a 0x1c04472849d05be 0x1ffc1048319062a))))))) (q (q (q (q (q (q (w 0x16c445580470636 0xa6e461809f125a 0x23f4585871f123d 0x24b42d888ab0c22) (w 0x182c4a68d41013e 0x1c041b388210412 0xc6c3ff8319062a 0x24b402385b11156)) (q (w 0x96412b822d013e 0x22ac14d88c311ca 0x1f046a0429b8b62 0xb2c3078dbb000e) (w 0xc5414d82df05ee 0xa6e2d888ab008e 0x3204152c08d0fb9 0x9e41b08cb90e6e))) (q (q (w 0xc6418a87010536 0xa6e2d888ab008e 0x184430784431a81 0x342c19e819b05ee) (w 0x34002893b06c2 0xc6418a870104f6 0x12762d888ab008e 0x106417c89ad08ad)) (q (w 0x1b413682a7053a 0x9ec04f87dd010e 0xc6418a87010536 0x35042d888ab008e) (w 0x77a2d4c6110c1e 0x25c42185b782d2 0x2c43ee45e380fa 0x2cbc2938a130442)))) (q (q (q (w 0x16c445588fd0886 0x27c49687ff0412 0xbe457286111a82 0x178c30782a71a82) (w 0x1c6439086e3139a 0xd9c14b856f1042 0x127446185a9068e 0xa6c002800d04f6)) (q (w 0xc6418a8701060e 0x11c18d87ff0412 0x27c49685b11156 0x1b2c07481b28537) (w 0x15d420485ab0da2 0x1b744fc89cd0d36 0x136425d871b0e42 0x1e8429d8adb09ba))) (q (q (w 0x824471893906ae 0x1f72074c09f125a 0x183c6a0843904da 0x16c445580470632) (w 0x131c17c82a68367 0xe544c7426d84f6 0x19c1fb826d0772 0x132c296891f0316)) (q (w 0x82449d85770aea 0x1c4002809f125a 0x183c6a080e91042 0xa6c4aa804904f6) (w 0x19bc183831b0ffe 0x11c18c83150e02 0x1c60d985b11156 0xdd446183471901))))) (q (q (q (q (w 0x1c43b6872317ce 0xc6c3ff8209060e 0xa6c4aa809f125a 0xc6418a870104f6) (w 0x13442d888ab008e 0x3a608186ba80e3 0x10b467880530d75 0x24e426e84410aea)) (q (w 0x1ffc104886d11c6 0x16c445580470636 0xa6c4aa809f125a 0x247c2d28b0a80a7) (w 0x10fc3c9852d0cda 0x41402989730ae6 0x210c25381df03c2 0x25404884bd11fa))) (q (q (w 0x82433788e31272 0x1b8c03e809f125a 0x1c844e687191442 0x25541528737017a) (w 0x11c18d87ff0536 0x1f7403885b11156 0x25615f833a80a7 0x9e404a82a50e6d)) (q (w 0xdd441088c3068e 0xc1c0298adb17ce 0x82418c83150e02 0x22ac023831b0ffe) (w 0x255404f892d0b62 0xb7a029c0710536 0x95c02383150596 0x2562d888ab0e6e)))) (q (q (q (w 0x95c04a8279054d 0xc6418a87010e6e 0x1c42d888ab008e 0x1584528409580a6) (w 0x35044a689f91616 0x183c308860b0e36 0x27c49683470ade 0x11c18d87ff060e)) (q (w 0xa6c4aa85b11156 0x2cba05ec095000e 0x22ac47e8b0b0ac2 0x1c04f892d0b62) (w 0x1ffc10486111a82 0x27c49680470636 0x183c04a829b12aa 0x1c844e685b11156))) (q (q (w 0x2f9c64088c28367 0x1ffc10483070366 0x16c445580470636 0xa6c4aa809f125a) (w 0x103a05ec0bd00a6 0x2c2c5088ae50996 0x26a44218177123e 0xb7c12c82f91a82)) (q (w 0xcb419882a902ce 0x1c64390870d139a 0xa4c461834d17ce 0x1c05e827104f2) (w 0x25540388053012a 0xc5438083070536 0xc6c3ff82090632 0x24b42d888ab008e)))))) (q (q (q (q (q (w 0x63464e4047813e 0x11c3078d7880a7 0x288c2ba40479122 0x60410681ec80e3) (w 0x7344af8164812b 0x5744af80ba813f 0x6ce0de80b2817b 0x6f62c08a3b02b9)) (q (w 0x34b2136c19310a1 0x54c05d429b8112 0x5e444042a5839a 0x5fc0e642df8b02) (w 0xc241ba42f980d6 0xcee2208a248613 0x1432180c5190601 0xafc65343f78a5a))) (q (q (w 0x1cf45138512881f 0x66406c83fe893b 0x5045b688728977 0xdc40e285228283) (w 0xb043b58b171a1e 0x8fc5cc44d18286 0x79c50345199582 0xf9c33b4561990e)) (q (w 0xa5e14b80ba87cf 0x2992287c1670a1d 0x1a422b7c31f063a 0x150c5e8431d863a) (w 0x85460e85828b4b 0x156410d85808b53 0x8540bc8d208b63 0x3f607e815c8bc7)))) (q (q (q (w 0x11e22f3cd2b119d 0x185632684799866 0x2662312c8530859 0x15d231dc1771532) (w 0x14d45ae46478a4e 0x23bc33388f88c9f 0xdd40fc88128cdb 0x772340c34706be)) (q (w 0x32e402646918962 0x2f2455789c68d2b 0x1fcc4828835140a 0x844101820703f2) (w 0x84467488828d47 0x345a358c6a3102a 0x7d405d45578aae 0x33f441a46cb806e))) (q (q (w 0x1dc05d46b18d62 0x1b8660e80ba8db3 0x1fcc41a89c90099 0x1ac448282090402) (w 0x1a8e3e786a3102a 0x732358c0ab1a79 0x1dc55046f581de 0xbb237ec0b104de)) (q (w 0xf4407e42ed8c8a 0xb8463540fd872a 0x1c064db889e8c8b 0x2794382c4fd1569) (w 0x19340d1472190b2 0x14520d1c57d0d52 0xf8c2894515848a 0x1cde54885808e67))))) (q (q (q (q (w 0x133626684cf0e5d 0x6b607584850359 0x209a267c60f0269 0x25941ba475183f2) (w 0x1b3c3b58ad08eab 0xa0c1428bd304b2 0x1b3e0fc8822850b 0xdec1bf85dd11bd)) (q (w 0x1e4e33080468eeb 0x30aa2d7c0d50b5d 0x110445a4797842e 0x1cae21e872a8f43) (w 0x56c0af83d914fd 0x1f060c281ca8f53 0x6ca3e5c2891735 0x1e4c3ec41b3836e))) (q (q (w 0x6de30782c1010e 0x1e4c69b860f1471 0x1f3e15f82310582 0x20fc49481ff0ff5) (w 0x4b416084bc83ff 0x1323e7c7cf009a 0x86c61144bd897a 0x10023eec88116c2)) (q (w 0x1cd2200c5430aaa 0x4c239ac55506c2 0x32723ffc9e109f2 0xbec59248158312) (w 0x1e4c41f48178f9e 0x1f3c0db88169043 0x1f3e24c847e836f 0xc020dbc1b70099)))) (q (q (q (w 0x9f414e42898512 0x174e2e988388603 0x1f4a40bca5f124d 0x6243c845e98bd2) (w 0x1e4c49448278336 0x140368d969087 0x12ae255842e80db 0x20f44188c1d1a35)) (q (w 0x337468a484b8436 0x214e10a8a8a90a3 0x1b8c0b586910d89 0x181c60b469193ae) (w 0x1c6c4fc869b0d22 0x20fc1ab85350e32 0x1a6e33387190d22 0x29b41aa84930c71))) (q (q (w 0x1a4436d87ad035e 0x219441f893302d6 0x199c3318357136e 0x6be34d85350cba) (w 0x2992249c52d0951 0x1a3a31cc26314ae 0xfaa348c31b09fe 0x13542ec84b50746)) (q (w 0x14cc2e3872f0d2e 0x118c6f285130a62 0x8a439c879f0002 0x1d3c38c88870d7a) (w 0x1b9c3718a2713f2 0x19ac0838acf0dca 0xd340bb865d0cc6 0x1c644fd8be68003)))))))) (q (q (q (q (q (q (q (w 0x219432e866b0dc6 0xbfa1d1c6671266 0xc6c1d189690202 0x265c19880010ff6) (w 0x236c43284a7113e 0x199c1a681771266 0x1c1c38543a38552 0x42416683110566)) (q (w 0x1c644b48acf17ce 0xe8c388870d0d82 0x5dc32e86630cd6 0x10e41e3872e8567) (w 0x58c2c386bb006a 0x14c4299804f0b82 0x144c34884ff0a4e 0x12c43fd83071bca))) (q (q (w 0x12cc08484ad0216 0x25a45678be70202 0x1b043ac87191332 0xcbc388870d0e1e) (w 0x236c432889f0566 0x124c49481771266 0x199c1a684a7132e 0xcc4000832e806b)) (q (w 0x1fec56786e50e1e 0xd346c580350432 0x5dc2498929035e 0x20fc46d8865094e) (w 0x7ba000c6671266 0x252a01ac06509a2 0x633389030002 0xc0a027c5b516fd)))) (q (q (q (w 0x4942644109836e 0x2a92085c3b308ea 0x1320d7c031005e 0xa42e642b384ae) (w 0x103c14885ae8053 0x18e46418a088623 0x98c1608aa90522 0xe1456843a385c2)) (q (w 0x16bc1d9c22f0466 0xa3456843c78f0e 0x3420780d90622 0xc141d18142851b) (w 0x1da2188c2c105fe 0xc444a4876f0b72 0xb04003828d060a 0x240463a8832851b))) (q (q (w 0x204c1b0819311e2 0x8b4644841d1a26 0xa8412b86110f0e 0x18d42d182e5009a) (w 0x2b44316838508b6 0xbfc18882630b12 0x98e14682c1060a 0x1a046898307193d)) (q (w 0x1b8c327871911e2 0x20cc0fc81dd0dca 0x59c1a388131202 0xd84160835f10e6) (w 0xe8e0808979048a 0x65c093812b19dd 0xd7c43983a30326 0xa34160824506c2))))) (q (q (q (q (w 0x2fbc6348a428747 0x90417482d1077e 0x9b402e803485d3 0x13201acaa90582) (w 0x2aa41d983bf8506 0x2aa401a83b287d7 0x64c0cb8cee806b 0x4ac17489b7006a)) (q (w 0xe8c14682c1024e 0x25e442b403584c6 0x168c61e804c883b 0x6241b885890c5a) (w 0xb0417480350746 0xfac146841d04c6 0x18443364035851a 0x4b402682e98c1e))) (q (q (w 0xba201ac263006a 0xd450583c7025a 0x169201ac04d04c6 0x68e2a18a890346) (w 0x132084c10905f9 0x49c0f94263849e 0x177a174c1970136 0x4221d1c39f13c2)) (q (w 0x94e12983eb8632 0x1daa1e3ca0b078d 0x107658884711ae6 0x24c2231c63f0889) (w 0x46c69444b18402 0x13562718d8e89a3 0x2b72299c6410c55 0x5f46d845a58732)))) (q (q (q (w 0x16d60038b0a8b5f 0x155a17cc20d05f1 0x34ac55645578436 0x164e51685928b73) (w 0x12ea2e3c3930c61 0x8fc03644bb801a 0x17366958b4a80db 0x30e22ecccdd1509)) (q (w 0xe545f546319a56 0x761ca801c8c73 0x3f2113c22704ed 0x34ac01940fd87aa) (w 0x9de10682de8067 0xd7216fccdd1921 0x2f1c144435d9a56 0x185633f86148513))) (q (q (w 0x171a327c66f0269 0xe7431c4397872e 0x761c8801c8b8f 0xa22311c3150c45) (w 0x190430a42898f96 0x18e62798c948c2b 0x1daa336c9cd1631 0x66c5b345cb8b96)) (q (w 0xf6e1ed81e08d03 0xd1234dc2510459 0x85c05846c5877e 0x248456f894e8db7) (w 0x1a92383c9571046 0x168c2d0893b0006 0x13e1e6804e8e17 0x110439cc5f117b9)))))) (q (q (q (q (q (w 0x20fc33388348e9f 0x13ac1ae8b588ed3 0x1f2e538862e8f3f 0x73a269c4d31609) (w 0xd8c18548559a92 0x1cce0bb873290bf 0x18ca381c7030fb1 0x69a433c475058a)) (q (w 0x30d449141a780b6 0x21b6334884c90d3 0x292437ca270e65 0x28746868b4f0532) (w 0x221636083e89107 0x221e0fa81d10889 0x22466868299169d 0x10562ba84150ec5))) (q (q (w 0xd4e2ee83530859 0x36ca450caed03bd 0x25c41db48ab8226 0x233e29689009187) (w 0x231a471c11301c1 0x2396517880d06ae 0x1492467c8cf11e1 0x8ea477c52316e2)) (q (w 0x34c43e945df8bbe 0x1d761fc875c91ef 0x18ca47eca890d1d 0x148456480d50466) (w 0x11c45a083f90986 0x10fc6784905930e 0x258221fc5730aee 0x2a0c24f8d7d1aea)))) (q (q (q (w 0x24141f8897113c2 0xcbc1548b110ed6 0x14845e7806302ce 0x11c446e8935130e) (w 0x25844f08c94893f 0xfe406b8d750462 0x59c53c8ccf1596 0x18bc3b582a9065e)) (q (w 0x149c34c86350c56 0x237449a8471093e 0x89a24fc9f90e1e 0x146197832d00a2) (w 0x89e3f2830f1089 0x7da169c3c305a5 0x634624432d86c6 0x1aac5b086048787))) (q (q (w 0x182c24381f70ab2 0x20f4390432d865a 0x1e646a749079062 0x243c003818510be) (w 0x38323ccc83106c6 0x1e64396860f0c7a 0x241c2228363121e 0x280a196c23f065a)) (q (w 0x27ca31ec31f062e 0x18f46d988ab09a2 0x1346222800d007e 0x1cb2151c2a30681) (w 0x1346046808709a2 0x59437e80ef0d35 0x115c1ca83d10c7a 0x2c420d806b0c22))))) (q (q (q (q (w 0x20f422284d10172 0xf460fa803f1062 0x19a456882a30dd5 0x277422d81670f26) (w 0x2a441ab88370e4a 0x20fc293880506e2 0x17dc38288411066 0x182c308860f10b2)) (q (w 0x8fc418883d0ede 0xa8e1e8832d108e 0x212a196c4a502c9 0x1e4c6a187690b8e) (w 0x121c0fb860f107e 0x346c22a87dc87a3 0x353c6048a8e88af 0x1e4c001876889a3))) (q (q (w 0x2164382883f1522 0x20c441e86110c1e 0xa8a31ec3d1088a 0x353a151c3d10482) (w 0xbb215ec2b5057a 0x13445d38a030ade 0xcf419f81850e5a 0x34e4487883d057a)) (q (w 0x18f407b82450546 0x329430042bd87a2 0x9e403a829d1972 0x7d448782bd174a) (w 0x18f41518d390c16 0xbb607787c0857b 0x182c28a860f1a85 0xdc12f433f9a72)))) (q (q (q (w 0x2e9465c872d011a 0x34e415e890f067e 0x7d41e882a30c7a 0x16c45558a8084bf) (w 0x114453142a38ab2 0xaf65b08c4b1506 0xb0c23a810b1875 0x1a1c65a8c4a8217)) (q (w 0x2cec4028d430d1e 0x211c2748cd319a2 0x2a442a0853f0a8a 0x20f44bc80030a86) (w 0x2b6a19fc5271062 0x2fda1e8c80503ee 0x12bc22e87730e56 0xf8c33b850d08ce))) (q (q (w 0x29341e88545106e 0x1eb43918a2113ae 0xc1c31a8a690f6e 0x28a43478687108e) (w 0x20bc1dd85010b92 0x199c29386191076 0xb040a043d1995a 0x2774416845b02ce)) (q (w 0x17c41ab89f70e4a 0x20dc423880507c6 0x20f454889e51102 0xf420a0c5271062) (w 0x506656814109f6 0x28040a089791065 0xcfc41a876913e6 0xcfe18d8cfa8283))))))) (q (q (q (q (q (q (w 0xf460a089b71041 0xf4422ec1f91035 0x117622e883c88cf 0xb8e0b182e302b9) (w 0x12be0b58ccb1019 0x156440d881113c9 0x22e2268c3d103f2 0x2af2257ccbd095e)) (q (w 0x7e440845018c82 0x108e02f84228adf 0xe4c1ca858f1589 0x1f3c56b84bc8b93) (w 0xcf40db8a35100e 0x12f61b086ab052a 0x68c28d8a890bbd 0x193425e89ed0336))) (q (q (w 0x9cc4038735048e 0x1aac14a8341146a 0x124624881a386c2 0x10cc1dc860f088d) (w 0x15f42488b41097e 0x68c3b8809d0b92 0x9cc4038735048a 0xd843558295067a)) (q (w 0x9fc14483fc813b 0x150c1b087350bf6 0x15418041a3813a 0x1ec14e427386c2) (w 0x6dc139819f134a 0x32e413c833d0682 0x15641b087350c26 0x25e40d1809d0a86)))) (q (q (q (w 0x31845f08c8080f7 0x28d419e81b70c26 0xd0451a819f1af2 0xbec6b68d4084e7) (w 0xcf430982a71902 0x11fc139834100b6 0x1a7414a8551146a 0x150c0d1897900f6)) (q (w 0x1ee1b0809d0ab2 0xb5a0d1ca831725 0x2792139c07b0c1e 0x183c139887f0346) (w 0x150c39a824700f6 0x46c5f2407b813a 0x15642a189bb033e 0x1aac60a8c9f0052))) (q (q (w 0x50c14682950766 0xd8403d87871416 0x15d4169857280f7 0x1b7438c876106ea) (w 0x2761a586e50dc6 0x2ff20cfca790005 0x10242ee4273800e 0xb842af4289880a)) (q (w 0x3434503850119ba 0xb0c06a89f4853b 0x11ac27384c28587 0x1eac4478cd685a7) (w 0x1fda16bc46b0722 0x2062180c7e3040e 0xe4618082090406 0x22446868b8306d1))))) (q (q (q (q (w 0x1c1454843fd9776 0x1026448829c880b 0x10ce44689a50fb1 0x111e045811503d5) (w 0x1ac07d82e703a1 0x46c5ba40fb801a 0x12f60bb85128923 0x2072273c49502b9)) (q (w 0xdaa280c94b06ae 0x258c4b44297852e 0x1c5fa455f97ce 0x139e24d84e68b93) (w 0x177e354880706d1 0x343c06e80d90621 0x16122fdc2c115a2 0x2a72300ccdd153a))) (q (q (w 0x7d42c2858108ce 0x11140fb84ed0032 0x184e0fb811f08cf 0x161231ec65d0d9d) (w 0x1a6e222864d83ea 0x1a8c34d84ff0c79 0x111400c84510c26 0x1964367463d83ee)) (q (w 0x1a760fc87448d37 0x161442c841f15cd 0x1b3e38287368d53 0x201431e866b1015) (w 0x21c026463d9026 0x1cae330881c8dfb 0x202239bcd6f1681 0x295c0af47718122)))) (q (q (q (w 0x1dce06e80d310e6 0x1dcc07080f110e5 0x4a4091874881e3 0x324c3c483408f33) (w 0x1f06238852115c2 0x1e2604c87890c5d 0xbbc4b0860f1125 0x2d642f447dd8cbe)) (q (w 0x285402648058872 0x357c2798bb4900f 0x19a40fd8205107e 0xbbc4b0866b1a12) (w 0x816275858483f7 0x122424fc49f0ec5 0x1f2e3e5868a9013 0x2b8431980d704e5))) (q (q (w 0x204e7028928901b 0xe54272846b0b99 0x20866e685cc89cb 0x1472184c34d0611) (w 0x20d6410895f1312 0x149c2a688090ae1 0x79c1f8894b130e 0x237449a84cb13c2)) (q (w 0x1dac33488f90882 0xcac4b08471101a 0x19ac6848665008e 0xf7c58143f185de) (w 0x61c0ff819f165e 0x1d7439880930226 0x149c1c98a290ad2 0x24142e686310742)))))) (q (q (q (q (q (w 0xfc45588959192a 0x23e440684410ed6 0x11c446e89610656 0x11c177866b1a12) (w 0x7fe33489290cca 0x6c1f8c6090ed5 0x127c5a1480988e2 0x1a7c40e848903f6)) (q (w 0x79c1f6894b130e 0x202426584ef13c2 0x24d44b0832b03fe 0x19ac684847111ba) (w 0x24a4332804705de 0xfc439441fb8cd2 0x34244b081fb09ca 0x199402382ef0cd6))) (q (q (w 0x7d4621881c83f7 0x161418385270a8a 0x20d42ca894b120a 0xe7c31a86410ed6) (w 0x2b5c3e5801b1012 0x7ec27585fd0b8e 0x11c3358d0908e2 0xbbc4b0832b0cca)) (q (w 0x6e33488dd126a 0xc5ac8c1d0e05 0x258427288dd0036 0x19ac6848665008e) (w 0x7ee1778669126a 0x381408c855b0fb1 0x34240fd89290d9a 0x7fe33482ef0cd6)))) (q (q (q (w 0xd5452882f100a1 0x19a4499834d06ea 0xbbc00d86d50a5a 0x1d8c39186c313f2) (w 0x14b40ff8b2f0eda 0x10244a581fb1252 0xc33488f90daa 0x199402389610036)) (q (w 0x146177866b1a12 0x1c8c27983091abd 0x1b5429685710eda 0x23e422084cb0036) (w 0x258402884eb1252 0x19a4177866b1a12 0x19a4275881283f7 0x19ac684896109e6))) (q (q (w 0x191428841ff85de 0x1dac2e085330c5a 0x19042f785f9086a 0x7ec1638b4f1a1a) (w 0x13ac4f0892903fe 0x23e400180510996 0x1994023866b1a12 0x24d417789610656)) (q (w 0x6e00d866911ba 0x14cc31684750131 0x25e400d40518c82 0x201a0fdc9b70037) (w 0x14468641ff82fe 0x1f442cd87bc80a3 0xc261078c5e85e3 0x1e1a1aac21519e9))))) (q (q (q (q (w 0x13843a4436386c6 0xaf21f6c76b185a 0xfb44a942bd8436 0xfb404687de87db) (w 0x1b6c0fa804a87db 0x2b0c05886ab10b2 0xb4c1cf87df006e 0xa5414989bb072e)) (q (w 0xaa4153828f0522 0x4b46048303154a 0x24fc474800504ae 0xa4e39989208097) (w 0x184458880cb11fe 0x224c15482cd0452 0x289c38c832f06ea 0x24f437286e30e1e))) (q (q (w 0x21143b582ef12a6 0x11c414940cb929e 0xfa4584875908b6 0x211447f804d0096) (w 0x224a114c07d129e 0x77408082290c22 0x211430c80cb03be 0xaf43ef40cb9af2)) (q (w 0xd2c41184cf125e 0x2e42114c93f11d2 0x24842388ab70c7e 0x59c0b481771046) (w 0x8a41f6804a8527 0x1dac14980cb0c32 0x1d4356404b908a 0x2d8460e82a3171e)))) (q (q (q (w 0xa92065c5590b06 0x1c42164229842e 0x149429083df0a4e 0x1d84323851c8527) (w 0x77c31286e307be 0x1be2149c29302ce 0x93c1f5429582fe 0xcf45758c850ca2)) (q (w 0x3a42d542a597ae 0xb4e2a2858081d3 0x24fc6468dc11839 0xfae474852708a2) (w 0x2b6c18386750d16 0x175459c87950e46 0xd5c2f886970c6a 0x326c293858103ea))) (q (q (w 0x19c434383ea87db 0x1a5c31a83ed0b82 0xd5c2f885d51936 0x89c6e0870687d7) (w 0x23fc10e82150af6 0x23a449f8c1d08a2 0x2a440018d24844f 0x1a4c56d82270b02)) (q (w 0x23a44eb845108aa 0x45c4564227927e 0xf443ee8801134a 0x7d40fc82030b02) (w 0x313c4d24227844e 0x80c41887ef0cd6 0x179c56d801103f2 0x1a3c3218307183a))))))))) (q (q (q (q (q (q (q (q (w 0x1faa1f6c68719ba 0xf440498dbd1516 0x7e410186a30b02 0x197433c8adb03ea) (w 0x17041f682270cbe 0x1c8c35f8b3901ca 0xfac3db87ad0f66 0x2312049c5d508aa)) (q (w 0x26dc4cb804b1b5e 0x19e42e0868f1052 0x1afc1ba8b39060e 0x1edc3d9804d0e46) (w 0x7d410e82151936 0x24c2be85850a4e 0x24e1ab85d50d26 0x1fa2072c65b0ff5))) (q (q (w 0xcd4355421d8c1e 0x200410e80e4844f 0xd543dd40e589d6 0x334c54843eb809a) (w 0x15f40f2867c87db 0x183c30880030b02 0x199402387e901ca 0x143f583eb032a)) (q (w 0xfac42987ba87d7 0x26943f443eb801a 0xfae1f580450f76 0x1fea1f8c5590b01) (w 0x11c3308435936e 0x2c44538868e8913 0xd740018cd11562 0x127c659857c893f)))) (q (q (q (w 0x25e4026860b0ed6 0x1fe432d88010b8e 0x8743fd80e50fde 0x272c3fe421d8912) (w 0x77437289f914a2 0x2ac42a2810103ee 0x149c1f587e501ca 0xd43068d5e893f)) (q (w 0x87424f8003084a 0x1e4c3fd449f9006 0x127e24f8488899f 0xc21280351abd) (w 0x1f9a270c21d0a8a 0x325438e82c10d02 0x68442484ba8a23 0xeb402685111832))) (q (q (w 0x25642388ab11522 0x1fe43f1816b0fea 0x8741f587e50fde 0xa0b5c0e502ce) (w 0x12ee2a284e10c1a 0x5ae24f848902d6 0x5ac1ab84bb0fc5 0x38c267449f9006)) (q (w 0x5ac1ab87e3093e 0x5ae3f787f91006 0x27942aa81a3099d 0x5ac2a187f90fde) (w 0x23c30484008347 0xd4097821f000a 0x113412e8a7713c6 0x150c0d18003084a))))) (q (q (q (q (w 0x5ac2aa855913ca 0xfac07287ef0ff2 0x1264562408f843a 0x134307860b1042) (w 0x1fe42288c1d08a6 0x394047857d0fde 0x181c410416b8f76 0x1fe42288c1d08d6)) (q (w 0x23c072857d0fde 0x24c3f141a38f76 0x200c3f787f9057a 0x23c2be843902d6) (w 0x1eec0d187fd01ca 0x324c001408f8912 0xa049c6110ede 0x14ac4fe40e587da))) (q (q (w 0x1140f8416b8a52 0x1fcc3f482950122 0x35744b581f50cce 0x68e21a83010fee) (w 0x11a10ecb11008d 0x45407e425d8822 0xd5e2a185208603 0x17321f5c633008d)) (q (w 0xe141c683ed89d6 0xd3c156832e8803 0xd3e08f8328855b 0x2162139c273008d) (w 0x13b467f86cf0006 0x10d627f86ce8823 0x113650086131405 0x30a460e86430d15)))) (q (q (q (w 0x20c427f84110b0e 0x5060fa8141089a 0x59c25782c110e5 0x3804303881f05e6) (w 0x1a8c31e87210426 0x11740fb88110822 0x7d4222801903f2 0x30742c384350a4e)) (q (w 0xcfc22f86350c86 0x362c27f866b1016 0x20442088d650d46 0x11740fa814103f2) (w 0x50622281f70032 0x15ac208c2090345 0x97e12f89a0886b 0x11363df81fd0f75))) (q (q (w 0x11760bb834d065d 0x2c5222fc35b1905 0x11c40234489810e 0xb2e30c82ca88e3) (w 0x11a15cc2b9008d 0x18b4023449f8c96 0x12ee3158046895f 0x11a267c62f008d)) (q (w 0x18642c744e18b1a 0x14764d180468a23 0xb22292c629008d 0x186423f42c98c32) (w 0x15c6320804688ff 0x11a235c46b008d 0x11d4023446f88de 0x15ee313804688eb)))))) (q (q (q (q (q (w 0x11a160c2c1008d 0xb1402345838c86 0x161e53c8046858b 0x2a7a2c6c6190b21) (w 0x2b44023458f8c32 0x166e55b80468b23 0x11a2e6cb91008d 0x2a9402345d5969e)) (q (w 0x16962d280468c4f 0x29522fec5fd008d 0x2d1c02346298c32 0xa0614080468c57) (w 0x11a316c7a7008d 0x2564023462f8f56 0x79e0f380468c67 0x2d92281c6190a05))) (q (q (w 0x1184023463d8c32 0x190638e804688c3 0x11a321c88f008d 0x18642eb46458f1e) (w 0x11de23b80468baf 0x11a323cb1d008d 0x18645ef464b9626 0x19c65c180468cd7)) (q (w 0x2c8233ac9db008d 0x2cfc02346798c32 0x1b3e4ea80468d5b 0x11a2ecc6190bb1) (w 0x273c02346db97e6 0x1c7650e80468e0f 0x11a394cbef008d 0x2fb4023478f975e)))) (q (q (q (w 0x1e9e64a80468f27 0x11a3d5cc93008d 0x2bec02347ad993e 0x1e1e3c380468f67) (w 0x11a3ddcc15008d 0x338402347bd9772 0x104e30c84128f97 0x11a328c6190ca1)) (q (w 0x2b8402347dd9982 0x1f8e65880468fbf 0x11a2f2c5e5008d 0x333c02347e599a6) (w 0x192632480468fe7 0x11a3feccd1008d 0x2eec02348019a1a 0x20265b48046900f))) (q (q (w 0x2d12406cd0f008d 0x18646a048138c32 0x20a630c8d78903f 0x11a41ac6191af5) (w 0x36a4023483795aa 0x141628280469077 0x271241ecd91008d 0x171c02348458c32)) (q (w 0x212661680468b8f 0x36ea30dc61b008d 0x1864221484b8c32 0x214e5ad80468887) (w 0x11a42fcdb9008d 0x2c1c023487f987a 0x223e4a48046911b 0x11a041c6190105))))) (q (q (q (q (w 0x96c02340038006 0xc2e185804684b7 0x11a449c987008d 0xe0402348ab9416) (w 0x5ee0bd80468703 0x11a462cb3b008d 0x374402349079692 0xb7e30c82de921f)) (q (w 0x11f248fcaa9008d 0x354c023447d8c32 0x11e630c84789243 0x11a496cbc5008d) (w 0x158402345338a66 0xa1614280468ac3 0x210a0a1c143008d 0xd402348438c32))) (q (q (w 0xece1d98046806b 0x11a188c311008d 0x18645e043c7878e 0x123630c848c9273) (w 0x11a20ec41d008d 0xa3402346398c72 0xa60148046851b 0x11a3e7c6190f9d)) (q (w 0x1c9c02341af835e 0x23be30c88ee8e4f 0x11a448c891008d 0x2414023429d853a) (w 0x67e0cf8046920b 0x11a441c883008d 0x42c023475d8eba 0x219e43380468217)))) (q (q (q (w 0x11a028c051008d 0x1e24023436386c6 0x12e02580468f13 0x11a2e4c6190b91) (w 0xb5c02344098812 0x1bfe37f804685af 0x11a49dcab1008d 0x1cdc02342c38586)) (q (w 0xff61fe80468e6f 0x11a272c4e5008d 0x1f0402345fb8bf6 0xa9630c82a48f83) (w 0x11a071c61901c5 0x39402340938126 0x11e0a0804681cb 0x7ca0a0c40510b1))) (q (q (w 0x1016090830501b6 0x1dbc0f98843111d 0x29bc20282590242 0x101657b86d484b3) (w 0x15ec12583610679 0x1dbc32486ad0e16 0x92e23582a10c22 0x28c12587910809)) (q (w 0x7c40fa81670ac6 0x95c307809b0252 0x123422d84cb04a2 0x30140cb800714fa) (w 0x92e00280310b72 0x92c128c4eb12c1 0x1412b80310b72 0x183c12840318c1e))))))) (q (q (q (q (q (q (w 0x1cd413780088497 0x9419285cf08b2 0x131c483857d0762 0xc324870b0496) (w 0x1dbc0038b7908fe 0x30140cb86110c1e 0x7c410a89bf0062 0x2582125c09b0252)) (q (w 0x4a4307824b15ae 0xce44ff82a48497 0x189c604807b066a 0x182c0948c050496) (w 0x1a1c194424b8062 0x104c5f184c502ae 0x189c60482db0672 0x183c2b18c050606))) (q (q (w 0x7c410a89bf0062 0x55e125809b0252 0x92e0ab860f1aa1 0x26f41f1849d17ed) (w 0x131c1d086d516de 0x13ac402845b04a3 0x92c001896115ae 0x7c40b3821502ae)) (q (w 0x1844307809b0252 0x55e60281970c16 0x59c11184f304a1 0x4a40f885630bd2) (w 0x65c305860f0136 0x116c0ab8611180a 0x92c24882228497 0x4a40f8803102ae)))) (q (q (q (w 0x88a125c5630136 0x158c1258b4109e6 0x55c04d812903e2 0x1f0c41486268447) (w 0xc430781290446 0xb6c19c8c5a8447 0x183c4b083031812 0x88c57c8031180a)) (q (w 0x130a125c09b0252 0x2d02128c67f0c2a 0x9443e7826f0d06 0x9460038bd70e3a) (w 0xb1c394863505e5 0x354436a8b6f137a 0x1844307860b0f22 0xe41d8825084df))) (q (q (w 0x14543e780090992 0xcdc1378bd70e3a 0x59c005800704f2 0x1844307860b0ede) (w 0x30140cb8563054e 0x26c6e481570062 0x4a41118af90496 0x26c0188c051802)) (q (w 0x55c6008c0882af 0xc604d8c050062 0x270c30786690e61 0x64c018818f180e) (w 0x88e23883fe82af 0x12840e082e701fd 0x38626180e102a2 0x38207fc4cb0d19))))) (q (q (q (q (w 0x2cc4162870708ea 0x183c39840e18246 0xc4334866501c2 0x301c42640e182ae) (w 0x48c0ab87a282a3 0x54409181f31806 0x3860ab803101c2 0x71428c86a10125)) (q (w 0x25c018847114ce 0xd145ab86790df2 0x55c07082830682 0x132c37880a28127) (w 0x1b54610868f0c6a 0xa9c1338961058e 0xfec1cd800f17c6 0xd7c03386110c1e))) (q (q (w 0x25c28c820f0386 0x24c44486f903ea 0xa0c1a08347068a 0x55c0708b570c16) (w 0x15844b040318062 0x1c2c3b7800f17c6 0x19e400886110c1e 0x285c04b80931112)) (q (w 0xd04018836116ae 0xc60ab80e10506 0x14d41a88d110661 0x2854116406782da) (w 0x1cca049cc051432 0x90431140e188b6 0x55e2088cc682a3 0x7061cc89e3146d)))) (q (q (q (w 0x35420e1c08103c5 0x198c68441e3936e 0x92e39087c483e7 0x196445684eb03e5) (w 0x946101880a83e7 0x1fac10488a30ab2 0x81c12588a284cf 0x99c125c89b114a)) (q (w 0xa0e67a887884df 0x6ec3cb42a5891e 0x2edc1528447022a 0x6ca0ddc8a51136) (w 0x257c15284470116 0x226c5db80410376 0x196c45341b3914a 0x1f140d983208377))) (q (q (w 0x99c137880b0ab2 0x1c8419041b383ea 0x2132133c89b114a 0x214045848f0dea) (w 0x9be05880ab8156 0x9bc0358c4f03e1 0x2ae38480b90156 0x123c67c8d1f1115)) (q (w 0x99c0558037007e 0x202a055c1b303ea 0x1faa055c0ab0496 0x6ea125c0ab04a2) (w 0x22b424a85a5106e 0x115c2d482a303e6 0x8244518b610b62 0x6cc0fa889b114a)))))) (q (q (q (q (q (w 0x6ce12580ab0fd6 0x1fac0d981fd1055 0x2f2055c7c50156 0x53c0aa81590d52) (w 0x226c452885912be 0x2c402a82828367 0x216469a8c4f010a 0x226c0a081b31826)) (q (w 0x2ac10187eb114a 0x1f140fa81f91056 0x6ce40582071146 0x52c125caf910f1) (w 0x20ac10187eb0366 0x52e40587c503f2 0x6ce1cc84a50f51 0x1bac0308b9910f1))) (q (q (w 0x2e740d9801f189e 0x7e4415889b10b2 0x229410388a303ea 0x1f1401b803f0296) (w 0x7e40582030fd6 0x7c609814d0495 0x81c451814103ea 0x1fac45287c51136)) (q (w 0x202c0fc882b0406 0x3440ad401f8156 0x2140458c4f109a 0x1f1410187eb03ea) (w 0x52c40581f91056 0xcb460e40d1803e 0x1aa4059414d92be 0x52c00f80d1029a)))) (q (q (q (w 0x228c3f587c510b2 0x229440582070406 0x2e200fc1f51136 0x111c19040d183ea) (w 0x7d40dc80ef109a 0xc820a5c01f00d6 0x7d40a5815b189e 0x30720a5c01f00d6)) (q (w 0x106c0a58ae71a7e 0x7c0fa889b114a 0x7d406880b10297 0x214045884c81a3) (w 0x34407783210117 0x229444d801f0bee 0x6ce013884c829b 0x27c0ad805b01aa))) (q (q (w 0x226c452814b029a 0x27e068801f03ea 0x354190855715cd 0x226c4528c4f109a) (w 0x56c0138165003e 0x67a0a5c0d103ea 0x16c09981cd03c6 0x214035808900be)) (q (w 0x56c013814b001a 0x9e068801f03ea 0x7c04f806b0175 0x23443c409f83ea) (w 0x9c077809f109a 0xa5a013c01f01a2 0x7ac22786b105c2 0x5540a7809502fa))))) (q (q (q (q (w 0x37406d84ce811b 0x155c0f98655012b 0x2294046832108ae 0x7c05581f51136) (w 0x27e1cc802702aa 0x7d444d88a50dc1 0x22c05840d18732 0x27c06883210267)) (q (w 0x234099409f83ea 0x229404f8ae70642 0x7c05581f51136 0x92c190408d804e) (w 0x2294046807715ce 0x9c0a7801f1136 0x6e4223884c811b 0x7d4627815d01de))) (q (q (w 0x27e00f806b011a 0x229404f85f70641 0x2c204fc01f1136 0xb841b581890366) (w 0x293c0e681d501aa 0x226c45284570aa6 0x34600f80ab03ea 0xc8462780850161)) (q (w 0x51c04f81f501a2 0x1b841904027804e 0x226c4528c4f01a3 0x9e04f802703ea) (w 0x2c4013808710f1 0x2c2013c09f03ea 0x342099c1f5013e 0x226c45281330116)))) (q (q (q (w 0x57407780f9013e 0x7c04681f5004e 0x22e3848320804f 0x16c5de80951099) (w 0x20c11484f703aa 0x115c440857f02a6 0x229405680a90116 0x7c05581f51136)) (q (w 0x22e01380370082 0x17da046c2e10645 0x256452801f1136 0x1dc0578ae70afd) (w 0x2da04fc0411102 0x1e242c1839f082e 0x26444d88a5099e 0x1ac34f8bcb0cc6))) (q (q (w 0x313c0878d0905f2 0x123c0f581450232 0x226c45288b70642 0xdc020801f03ea) (w 0x2540458027007e 0x5146798c4e8133 0x7c0fa848f03d6 0x2640458027006e)) (q (w 0x9e3e280950642 0x7d4045c457133d 0x7c452889b057a 0x824451401f8f8a) (w 0x7e01387eb003e 0x22a013c21b1a01 0x226c452821b057a 0x2cdc38d408b8f8a)))))))) (q (q (q (q (q (q (w 0x2662a28002812b 0x2a62aa8ceb073d 0x2ae40882030fdd 0x2c008876511ad) (w 0x2be00a88c2815b 0x15640d1820918e1 0x2fec559886281a3 0x824099c1f51bbe)) (q (w 0x34424381a312d6 0x80c40d40d18ab2 0x80c3f441478ff2 0x7d405c80910ee2) (w 0x51c2f183d9183a 0x371c1c880ab03ee 0xe442a8814713ca 0x7ba048c0d10156))) (q (q (w 0x19e4136893916f6 0xc0411c40d18326 0x90c054838d0bd6 0x3420a3c55103ea) (w 0x51c0c98c670592 0x23dc04881f5140a 0x272c5eb40d19992 0x7b20a5c369028f)) (q (w 0x52a087c10f037a 0x33c068831f0a22 0x90c05484fd0086 0x154404881f51992) (w 0x2340a3404391ee 0xb9c0a3408d8482 0x236120808d1b4a 0x90417282eb1b49)))) (q (q (q (w 0x34408b808c81a3 0x17ac1ea82e3022a 0x154412480a909fa 0x7d404888f70086) (w 0xb8c08a80d1063a 0x17ac1e981f507aa 0x154412480a909fa 0x10e04888f70086)) (q (w 0x236122810f0475 0x2ffa068c0070601 0x45c026809704f6 0x344046800d01fa) (w 0x13f42f583d5019e 0x91412380a9071a 0x154404881f50086 0x1342021c01911ee))) (q (q (w 0x111402180910e0a 0x2361ab84628087 0x87444780d70fe5 0x27844b040918c8e) (w 0x11c456588a51136 0x110458185748153 0xc1c62140cf803e 0x202c45785cd11fa)) (q (w 0x33c451808b0a86 0x18cc32283a1113a 0xe7c29383df0152 0x166c29085871596) (w 0x11c444d801f0bca 0x22943b587ab0c6a 0xe241138aca8117 0x13ac54185cd0a82))))) (q (q (q (q (w 0x2a6321821d08e2 0x14243fe85bf12c1 0x18cc05486430a66 0x1b3c08e802d1136) (w 0x229404885210336 0x2d0a016c4710992 0x20ac01688af12ee 0x1484533880b02ce)) (q (w 0x1324080801f1862 0x2a445184cb08e2 0x226c45280910c66 0x21344f5808a805b) (w 0x2b2c4f087a7118a 0x87416284711136 0x1f12067c8a50122 0x1f42648025016a))) (q (q (w 0x7c0ee81df0202 0x1d840cb86e31056 0x107c3d384cb0ae6 0x66c2b486cf082e) (w 0x17340678167031a 0x22940488471003e 0x2d631685270ad6 0xec445685bf0375)) (q (w 0x2d42a385330ffa 0x1e9c53e80a91146 0x11c444d819b0d9e 0x22a05ac8a50122) (w 0x29f401785bf037e 0x33c45287f30bca 0x1f02017c4710c5a 0x33c017884d0fc6)))) (q (q (q (w 0x2294048821d058a 0x228a017c0b50c5a 0x132c054889d172e 0xe8436787a7076a) (w 0x148401683df0336 0x7c048802f1126 0xb623888a51136 0xb6016876f10f1)) (q (w 0x1d9c35f848301d9 0x842017c76313f2 0xc4026408b8cc6 0x199c60589088153) (w 0x9244db8ccd059e 0x2ed205ac2470486 0x1c2c23040cf89da 0x1a944ff83690a9e))) (q (q (w 0x168c2ce82490c22 0x1342d0839d048e 0x35e09685c881a3 0x205c0ab8dbd1991) (w 0x2d412382490486 0x3f63308ccc81db 0x91c12182490c1e 0x34602680d1021f)) (q (w 0x2f9c2b9830701fd 0x1edc3da8723139a 0x246429680ed14a2 0xb3c33389090f56) (w 0x167c2d1859d199a 0x21dc1a680b5124e 0x91c124824301a2 0x43c4e58937117a)))))) (q (q (q (q (q (w 0x24d205ac04d0c1e 0x1ecc45286690c1e 0x168c2ce804d021e 0x15144f640b5816a) (w 0x86c16940d193d2 0x3fe3b2886281db 0x15d2087c9a10112 0x112c21b4115933a)) (q (w 0x5dc54c41478112 0x18c0e6414b92d2 0x2d40a3406380b2 0x53610b855c828f) (w 0x231a0a7c5670099 0x11120a9c9230296 0xe7a031c1f500c6 0x51c1f780590f4a))) (q (q (w 0x22605a844b0112 0x12d20a3c01b0191 0xa2a0aac5770e9a 0x260c23d83950932) (w 0xc1c17e40d981b2 0x56e23f800282af 0x1ce0398d7103a1 0x25c20bec0b5073d)) (q (w 0x2d4541419f816a 0x6e605a8b548367 0x4a0ddc0b51511 0x2d40074013816a) (w 0x2605a8008801f 0x146a0dec0b513c1 0x2d40f341bf816a 0x79e05a869e83ab)))) (q (q (q (w 0x13e20f7c0b504c9 0x2d45db41f3816a 0x29605a80a483f3 0x321210bc0b51839) (w 0x2d46504227816a 0x90605a86a68453 0x2162121c0b50fe5 0x2d468d4247816a)) (q (w 0x92e05a8a648493 0x16f2128c0b51075 0x2d44464265816a 0x9b605a8c6284cf) (w 0x2a420bdc0b502f5 0x2d4440426f816a 0x2f605a80bc84f7 0x9da141c0b51241))) (q (q (w 0x2d42d44277816a 0xa8e05a835c852f 0x1c82029c0b500a5 0x2d440a42a5816a) (w 0xb4e05a87fe859f 0x1e7a170c0b51891 0x2d41d142e7816a 0xbe605a888285d7)) (q (w 0x23f2180c0b50785 0x2d422b431d816a 0xaf605a82bc8643 0x502065c0b50195) (w 0x2d40714141816a 0xc9605a8d1881c7 0x21fa072c0b501c9 0x2d40e0432d816a))))) (q (q (q (q (w 0x27e05a809e8383 0x2ba013c0b5004d 0x2d404840af816a 0x2d605a897a8123) (w 0x91418a82290211 0xdf41bd84bc8453 0xdf41bd83f68663 0x11041038070866b)) (q (w 0x153c46a880f12b6 0xdec1bc85270a86 0xd464be880e80e3 0x19a41abc60f11b5) (w 0x183c43e435d90fa 0x17542f7877486d3 0xdec53588eb0a86 0x16521b5c8df06fe))) (q (q (w 0x8741738ad705ee 0x10e433388cd08e2 0xdac3c187410856 0x196c47386111192) (w 0x22641bd83790ed6 0x182c1b488db06ba 0x1834464436b90fa 0xe6e466866711b6)) (q (w 0x23ac2f780710ba9 0x1dfc1bf8a6b0bba 0xdac46a895b0e7a 0x1c9a1cec37906f6) (w 0x181c46f439f88de 0x239c46d839b073a 0xe6e466865d0cce 0x20bc4588d59101d)))) (q (q (q (w 0x40409586ff0eba 0xdac46a8b090e2e 0xd7444c85b508e2 0x1fb41048b96873b) (w 0xde43d386390996 0xe6c1b588d506f6 0x29ac29988ea8747 0xdfc1ce88df0ed6)) (q (w 0x1bb4212839b08e2 0x256c39e877f0e86 0xde41bd836b11aa 0x1c4204439d8746) (w 0x237c53588eb03aa 0xdfc1bb839d0c0e 0x256c39e877f0736 0xde41bd836b11aa))) (q (q (w 0x20bc3dc8640873b 0x14842c981910e2e 0x237c53588eb00e2 0x1d8439e877f0882) (w 0x196c46d84271442 0x23544ad839d11ce 0xdfc1bc837b06d6 0xe6c238835d1132)) (w 0x239c32d88db0c0e 0x71873a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,623991301078203773051583553568),(1,995415378846400626),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,80274013634694),(12,86871888756769),(13,15435522103),(14,1035949424760234190),(15,12214255649),(17,109962371203209),(19,1013428676434567313),(20,842273745229897842),(21,118761685377159),(22,986406528108871734),(23,874060930156714312653825761340),(24,118210050777247),(25,69521389070625237620080840),(26,102816619053134),(30,65289410570967669760229511),(33,9335047883686570516513),(34,968361341193633816),(35,86871888511009),(37,337598992569934242916540277384704244015136),(38,174),(39,15637995687),(40,626472923849592661209804882034),(41,8080516178031825715357),(43,770203506942501000),(49,67707963380129261694312481),(51,940939013525403961419945697309),(54,6383294109016499798155),(56,120404174299203),(57,507612241893141447603477659787),(60,9187491965288492302489),(61,1139534413333717165),(65,16644489331),(68,524949145873950733104911097995),(69,14362820723),(70,9335038905074752634913),(71,123709487775768),(72,8338914727845095194738),(73,64986219916900675764797586),(74,1445724207648178236),(76,8302030246898272804978),(78,47688082829932397457917331615655370778),(79,557131656484337686070504300681),(80,968375087236817043),(81,126458871070816),(82,98968060395688),(84,14429937823),(85,107212853936161),(86,1008913529519095841),(87,64987289796530653948436616),(90,8302030249098034733250),(94,4482892891504940055132043203412104),(99,777460802746696892727100358698),(100,126456320933946),(101,626468390340758509767516987537),(102,127242468005662085500534803),(103,1013428127752511641),(104,8302021228702559617179),(107,7932937721842857205875),(108,9187514496482782371991),(112,104579868404599722252656671),(113,69823768112991732306780275),(114,68010231782592303374811250),(116,136129065463146919049809389030130734678022),(118,1013430327178403985),(120,41875063330742616552647318617246056595),(121,64383048328715367900954771),(125,4462655047742850250367179798225035),(126,1035926881885814899),(127,8264852994036614610977),(132,102816686727334),(133,8634044614227690414194),(134,123624471422195407838773273),(135,67707483562114764608946209),(136,532372856547274895651708911754),(138,29319845736436971480891424),(153,67707778714529591037001761),(154,1117019163707097185),(155,16644522042),(158,7674566196924947480715),(160,1013430325701976209),(161,846779546565034098),(163,126456320933943),(165,27506087995559712257204246),(166,66496713050082214595928203),(167,873801143523885190),(168,1139547610358931637),(169,5111707018196975146580953457221654),(170,240186967199498103152342990870),(171,100617260679225),(173,66801195282514881545879698),(176,9335174021314005098704),(181,117269494288334069109948482),(188,1013428676904345745),(189,6936818041063652671602),(190,116561924391106),(200,8080642278820653785222),(206,837756402579759239),(207,977399330331181209),(208,65289927304997659861041304),(209,123155503128600),(211,8043618172539877081231),(214,703175635050066454381190127628),(215,896319142465953906),(216,309514329630138465305336471574),(217,1013429227600052418),(218,571983612963129055019895357466),(219,102816619585687),(220,9187577553475373555912),(221,1121520016837673154),(222,1121515618656944322),(223,76473745623137275432468674),(224,626465669925717572863453823133),(225,10551893411576601034759),(228,121508719665298),(234,76473745555581632492617842),(236,1558361475654434842),(241,1491059),(243,995415927595483293),(247,9335174021313266729120),(249,1121515617918664857),(251,86871888822305),(252,1139532215182966941),(253,483383),(255,87421711728779),(258,1121520016703488160),(264,14362820694),(265,1134992876326101023),(267,1013426478418247825),(270,1017933926738837618),(273,70730241089747271422132338),(274,161631833481222),(275,842273747646120104),(276,1121499123834855559),(277,445884951620042758),(278,873790146729820294),(279,873792345753075846),(280,873796743799586950),(281,124804368777350),(283,1117015863494377505),(284,873791246241448070),(285,873793445264703622),(286,873797843311214726),(288,995413729243398294),(289,986406526230118514),(291,1013430875457790097),(292,9187491972985744785565),(293,98967590625448),(294,12470512451469814947858),(296,4766935777286371820168416515866738),(297,1121499123834757255),(298,972895731307700371),(300,8264965599971626868832),(301,8523364138790316728434),(302,1032479775902164654429017956383),(303,8264983614370068307998),(304,1035927981128999046),(305,12282306727),(306,986399382491603098),(307,8080642278820318175346),(309,1117019161894559803),(310,8302021240799134081227),(311,1013431426891710658),(313,8486470661086043594866),(314,2435231450148756340742),(315,8302007717352109744273),(317,1013431425616593053),(320,828762947421626482),(321,8043744285425212391538),(322,56524071293057989585592434),(323,824246153520562329),(324,1630361895557537869),(325,1121530463070650568),(326,102816619323506),(327,1053944578930204810),(329,542281209391555010140188172302),(330,788217906391654539),(331,8302025741648572702865),(333,62871780292669494613074056),(334,9335174018565024350322),(337,69521536658088626178605256),(338,1139534413803233425),(342,11585073224685896048666),(345,12282290311),(347,12986944727088460570656),(348,100617462112370),(350,1013428126678753425),(352,102816619585650),(353,8523220017003292156018),(354,102816350888050),(355,138553901629564),(356,819754100241612915),(357,837768498751094899),(359,6899906535768945041547),(360,103916131229862),(361,616559731316978837805251838086),(363,8338896712343852466290),(364,128150416794022560659816468),(367,76171514150219770190430323),(368,8302021228151058964634),(369,7969808679346279465096),(371,75264118786712700137881800),(372,8080516178032161185927),(373,75263565325837645441851527),(374,56826413324833400894414988),(376,65892213201735360400973883),(377,37783211989518006096617498),(380,76473745587108476802629746),(384,8302021228152870928541),(388,1013410532143898771),(389,58639839069350577887559794),(392,842273745968218226),(398,9187523507529656582328),(400,9187491965286881665169),(402,9187491972986416152736),(403,968361341596418201),(406,626454183912765950797248815218),(408,1558295503346032671),(410,1558314197057232963),(413,3579064710502268796942),(415,1121530462734835865),(423,74961333749325252397432983),(424,8301750990181975482396),(425,32644945174223510810738702),(426,1013406134097363089),(427,11744886851),(430,548919),(433,9334894775044075135090),(436,1892419),(438,138551150198940),(439,264946977058585738679398121486),(441,1634859997224099901),(448,58639839069354975934070898),(452,130306826453197),(453,14499591248083033849922),(455,1022419930287661190),(456,123155772538913),(459,118210990121095),(463,1121520566727778418),(467,16617114724944771795730637837180223498),(469,12027736550504451858438),(473,56524034345510701504708722),(475,65289927079803932852248712),(476,1035941177416278150),(479,12550758539),(480,1139547610359202005),(482,13578388964699202461728),(483,6936818045460558168178),(485,1504255607157866510),(488,123709890478110),(491,75264635291046463315312792),(493,29319366044502370287796238),(494,65289669010057027776749704),(498,57491443542417847953778846112267059206),(499,13023964324822814253135),(500,129361814882669232803545114),(501,124258908258418),(502,75264118786712700272099528),(504,1139534415279685789),(506,1135035763991093344),(510,76473745587108477003858034),(512,9187514500331140137155),(516,1139547609688113266),(517,4206308054402073018419),(519,842273747041968275),(520,123155503652897),(522,4746623626894130250691623292198944),(526,70730241089731879131857010),(529,71334740861516985543000203),(531,1040449725516931207),(532,614083246406513842272831848534),(537,1035951620024877158),(538,10201341985),(543,8276094665860160089353458796740640),(545,569518312461471699435135221875),(546,123155906789409),(548,824246703410585742),(550,86871620321313),(558,11585118278274758623263),(559,8375673092609590755485),(563,968360791773462561),(565,118211795902578),(568,120410953375858),(570,118211661160562),(571,990912325082046578),(572,569518312498392242719450267763),(574,579422134970316159343226077299),(576,1117015863493845025),(579,123155906756641),(580,61057211016662830317445259),(585,37782510941182860168790047),(587,986395533261389980),(591,134704470073458),(596,29319845736439718850330655),(597,12322825909438941618190),(599,134155586650226),(600,1135030259721445407),(603,67706302975003145121497238),(605,134155586912370),(608,7969961829224621981831),(610,1049465171444301974),(614,123314123386405015691821122),(615,134154512908402),(617,240186664709775268365698596889),(618,1013429227600052344),(619,2515266406971510306941989988876316),(624,129208120270962),(626,9187514494833447780466),(627,7859263322892843270280),(640,1135033560404377661),(641,1135044009322422387),(642,5132066192176010650078611258933362),(647,1558330689396105298),(654,7158178972145177116786),(658,124808731189362),(663,15436898479),(665,1139547610090717298),(670,100953275899579284265820174),(677,7674606727122570559628),(685,87421443293329),(687,37782289436121743336136726),(690,3984965147614998290464),(694,1121514516997619865),(695,107212852961311),(696,139104933027954),(700,7674606730971398152332),(701,134704335839346),(705,136905641074802),(707,986406529451376754),(708,227),(709,118211795427475),(710,15436898419),(711,9298280537014675341427),(712,1017928977057505394),(713,1053963273782313099),(714,1121514518809747640),(715,1621361843598311496),(716,37480722275694266527842370),(722,1139539363686424690),(725,123314123386405014953541657),(727,824246153520504977),(729,1950091627691499545),(730,8486488680436113793171),(731,10551803340134145040398),(733,981897974974726225),(738,1008919576832491553),(739,9187514500331140194418),(741,1121524965713928361),(742,9298276030116244635762),(744,128108541313192),(745,9298167939323516395550),(746,1139547610761887858),(747,9187460451637516640371),(748,9298280537015010918515),(751,9335151500564874297500),(755,14497112150),(762,15503646887),(765,8338910223695779127410),(766,9187491979034468393074),(767,15705333935),(768,75263934278739563174346897),(769,824246703410520199),(770,130307833036972),(777,968374535803076641),(781,1017933924591100018),(782,4206308040108220506130),(786,24181431311140196295327758),(787,842273746773524594),(788,8043753311868605218931),(789,1139534964968824946),(790,124259646742642),(791,124259109585010),(792,8597218685024632193230),(793,986407080079966322),(797,27506087995559712257204238),(798,981902930294153331),(799,1139531116342124698),(801,124259378307186),(805,1017933926738862194),(806,123709555343393),(807,1035928528602734689),(808,76473708729631534216478835),(809,1139513522210095258),(811,1135043461982617780),(821,6863013045421294633075),(822,1932097572362117152),(824,9335174021861613166706),(826,1121520564580032626),(827,13356005718149586182223),(830,69521204589669852747317382),(832,986391134678147211),(834,134704335896755),(840,1121523865665069209),(842,103366643785875),(845,1116978477212639263),(846,5756041752418271371295),(849,14362001441),(855,14351864145614343323654),(857,14499438098204019736582),(858,14647012050793696149510),(859,213311967100962),(860,14942159955973048975366),(861,15089733908562725388294),(862,224856839192610),(863,3481969),(864,3514655),(865,3547451),(866,102816283836555),(868,3318029),(869,7674534665130150518817),(870,1035914782559707169),(872,297140974714950986839901093940),(873,118477903405421912725274630),(874,126458468417626),(875,3449113),(876,7674768860558251925640),(877,75263971167721363864731762),(878,3416349),(879,3514653),(881,3383583),(886,3547423),(887,100953275899650753730043978),(889,3187015),(891,222108060123170),(894,9731956875),(896,1753270),(897,15436529808),(902,3383611),(903,3416379),(905,3121467),(906,3350845),(907,80273610948675),(910,1139547610090455154),(911,32342344752912630836101149),(913,3547457),(914,37782879880570134554337340),(917,126454307119132),(918,711649014735487006),(919,15052993570294320398402),(920,1035908187906162790),(921,104576031409769848825667615),(923,76171477238713925323776114),(924,37782879903082083833348125),(925,3984965138268276998214),(927,3481935),(930,702641815480746012),(931,282280555275775397087943393298),(932,1116972981198831736),(935,37782879903081534077534237),(936,1441184320109928477),(937,101167352135815),(938,2213861508018545573910),(940,3514715),(943,1053922586415644778),(948,126458199785502),(949,15705358563),(951,1859759),(953,41875063390166459185540506879612076179),(954,199027308986435),(955,3383655),(957,57128644878783260614418486),(958,4612208495364770857040),(959,3416427),(960,3481963),(962,1711489362825216060),(963,846779546565165170),(966,2434136767347830231678982132613144),(967,76171477238698530483658866),(968,1135030266030686301),(969,9298276030114096889970),(971,65289410557456870878118033),(972,9150553421901131235448),(973,927841585306673206),(974,1013428126947156118),(976,927843784329928762),(979,986407080079450226),(981,1099002568590942322),(982,842274297670066290),(983,29319845736435871566487583),(984,37783211994004011390222362),(985,1099002566443196530),(989,1139547610761625714),(990,1139534962686836850),(997,138555109695602),(1003,1013426478418354370),(1006,1139547610493157490),(1007,8338874179505261527154),(1010,986406529921523826),(1011,684627416971264024),(1016,1117019166458757153),(1024,1139547609687883890),(1027,1139534962821079154),(1028,1121520564311597170),(1030,8338910223695174844530),(1033,76171514150199426742018163),(1039,15436791923),(1040,8486475169637500330190),(1043,9298167922280885215325),(1044,16644882547),(1050,126457662562382),(1054,8080642265625910141042),(1057,126458870521952),(1058,6863017558368448749683),(1060,1017931725567844466),(1061,7785363769252576936051),(1062,819735405792378934),(1063,837749804301860922),(1064,75263934278737916188688529),(1065,76171477238698530349047922),(1066,623988277582909994478114914452),(1067,927821796849270862),(1069,12765583798204147130397),(1071,623996740100554288130782445682),(1073,1008886590141939808),(1075,1017931725836279922),(1076,9298212975317508284491),(1077,23879015370781403396653070),(1078,819735405792378983),(1079,126034464707929516676702239),(1081,9298001285247925452954),(1083,1135006073687965820),(1085,123615100291544634567647238),(1090,86747179741253554395152410),(1091,67707963312575267686416417),(1095,124255217016946),(1096,1139547609687761010),(1097,990912328974811250),(1098,981904030141407378),(1103,15436791990),(1104,29319698112917294823981070),(1109,846779546564911218),(1127,9298140911124588765262),(1132,2031798),(1137,64987511238522682488291475),(1138,138550948626493),(1143,8080637785666051260531),(1147,123155772473377),(1153,126458468679770),(1154,71032509456158976296632434),(1157,5801338663746843266007961497813024),(1158,128658297241706),(1159,107214867447922),(1160,12550774955),(1167,842273747041992818),(1174,76473745587107379573063794),(1181,986407080079573106),(1197,1504255607157899334),(1200,16644882614),(1204,10551947470165694996502),(1205,123155504037921),(1206,136354878718048),(1207,8264979067335235330075),(1210,8486484160886587252763),(1212,207),(1215,1013412731167154318),(1216,126458870571104),(1222,986376289995858059),(1224,136354878406714),(1226,15436791929),(1227,16644882646),(1228,10551947470165694996494),(1229,118209782366343),(1232,123155906691105),(1234,1013406134097330321),(1235,9150125523854927757336),(1236,968374535870169230),(1238,118211527385238),(1239,29319845736440270149992480),(1243,231),(1245,136351858401432),(1246,126457663111246),(1247,1013428124329910414),(1248,968361891486449817),(1251,963850593868234838),(1253,235),(1254,3514721),(1256,3579078221848289452046),(1259,3383643),(1260,2892123),(1262,37782879880570134352855066),(1263,1134987379708313724),(1270,14765744323),(1271,136355147202666),(1274,1040432131183337622),(1275,4612172457219889520669),(1276,3416445),(1278,14315123807345938333762),(1286,842270997591875723),(1287,986391133402873998),(1288,986407080079843475),(1291,842269348257251467),(1292,14430003350),(1295,986406526632845459),(1296,3383631),(1298,29319698112943135964528654),(1299,3416411),(1304,1035930179346415677),(1311,972895731307430035),(1315,8486340030308973068315),(1317,9298172442926029996188),(1318,3383659),(1320,1711436585058926652),(1321,118761685803158),(1323,102816753819802),(1324,2213875032012842336282),(1325,5756041752418271895585),(1328,8265127720761850642528),(1333,1630371791766306890),(1336,102266997989527),(1337,1008892086827352125),(1338,14698438810),(1347,8043730777923791315082),(1349,7932924198398517723281),(1353,65288746528717261354746001),(1355,138555109982332),(1357,37782879907585684803240006),(1361,720663361889640587),(1363,123709555318944),(1365,123709823721632),(1369,968361891486376071),(1372,1013405584341549195),(1375,118211594494102),(1378,1139544861848600780),(1380,873796744135131270),(1381,120410617782426),(1383,10551929440923711389721),(1387,1121520016703504534),(1388,8634067138824709456076),(1399,708171221535739103332985470998),(1400,62871522074282909435568268),(1401,12765709902292852490266),(1406,1657384043413250121),(1407,8486470663288824971407),(1408,810742502202245148),(1410,29319698112943136233275424),(1412,8486470663288824971398),(1414,29319698112917294823981078),(1415,1657384043480358991),(1420,1585320401054588960),(1428,1040432681274695830),(1431,1585320401323024416),(1433,107214665932886),(1434,972895730301067417),(1440,118761685926023),(1448,109413756493959),(1451,7932924206644854997131),(1452,1121520017039089872),(1456,123708816728209),(1457,130307229155533),(1461,58639691477383589835980938),(1463,128658296979562),(1470,1058469622188753101),(1474,1504255607157899278),(1475,986391134678106271),(1476,788217906391597191),(1483,3579064710502537543712),(1491,824256600088977543),(1492,4612231007314788188192),(1496,4361178634399294756335854894129287),(1498,972895731106177177),(1502,1135043461982617789),(1503,1040450275608019079),(1505,29319845686869884500394006),(1509,995415378779332754),(1510,828762947488833683),(1517,117112015798416),(1518,37782916796570231252451357),(1520,96217938935951),(1521,833262149740863630),(1522,1013397337601654926),(1523,1441220604195176480),(1524,990912328638898323),(1531,12322906976431257542726),(1532,12322906976431257542670),(1533,968361891486474387),(1538,968370137823658119),(1539,7932924197847889428614),(1540,968374537145409671),(1545,76170628652458287555674268),(1547,1053929182612791326),(1549,788223404419457159),(1554,990912328102027403),(1555,1058466873409249419),(1563,6752183951195412414550),(1567,941344690761965702),(1571,896308694488260742),(1574,7158165463545855164550),(1576,1008925627905581208),(1577,117570471193471488694116358),(1579,104576695564622343550132250),(1580,8486470661086043488339),(1582,37782879903088682245521440),(1583,824246703410618515),(1584,9187577528183787217046),(1587,824246703410593945),(1590,1116991675178483832),(1591,87421711687819),(1595,128103306305670),(1598,1139540463198101692),(1607,136903225057464),(1611,37782879903081534144643101),(1612,1012654900665982928595003260938),(1617,65289853522512868277403784),(1621,1040432681274720431),(1622,127004197077022),(1627,824254950418882710),(1633,8265123242997524987979),(1635,1008905284121591904),(1638,1035926881885814886),(1642,1842027227270045730),(1653,1597584),(1656,123315045737123898500644930),(1658,788217906391629969),(1659,7158160953350030549130),(1665,138553901154425),(1675,66498483964537087903039633),(1678,66196547657538609962229900),(1679,76472675473257231524511897),(1685,14497276099),(1686,62870046285209169762017416),(1689,8634098644228005576842),(1693,1053955570891857998),(1697,136354878177310),(1699,74960558977053760920043654),(1704,15436529779),(1707,128658296430698),(1711,126456052252696),(1713,138553901891708),(1718,69521167673662056447795350),(1722,1022435325195247754),(1726,74961665925842512922214550),(1733,126458199769116),(1734,136354878668890),(1738,554660007572326078031594610824),(1741,74961702814824861019668632),(1745,7158178974346951868550),(1750,11584825526706189361181),(1761,7748470262960195641433),(1763,85772108693537),(1769,954879131560116373),(1770,534854175943384603354314457224),(1774,8458388797232750554108603306311706),(1775,87971601817739),(1778,12765561280206010277919),(1779,136354878570574),(1784,1053965468711075873),(1788,104881067035472992015745050),(1798,126456052301854),(1799,1008926173902356513),(1805,1873550777474736160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdae464861110f9 0x65c188407180e2 0xdf41bd8114832f 0xe6e2968ba8822b) (w 0x23aa1cec76f0f1d 0x2d6420484391536 0xdfc1bd837909d6 0xe8e03884250006)) (q (w 0x132c296840911d5 0x11042088b05022a 0x15b400183a311aa 0xb04468837b06f2) (w 0x226446f8035084a 0x134a08ac07106ba 0xde446a84410822 0x21f21d1c7ed06f6))) (q (q (w 0x1c408a85fb0ede 0x21f208ac35d1132 0x21f208ac1150c16 0x454473865b06ae) (w 0x17bc3dd88ea822b 0xdec46f877514d6 0xc5ac435786fe 0x196c33388e7119a)) (q (w 0x235421c836911b6 0x1d5c39f895b0856 0x23441bd83790662 0x109408a88b100e2) (w 0x8543e4437f86d6 0xd7444c812b03e2 0x23321dac37f105e 0x23321e1c3b50cce)))) (q (q (q (w 0x144c33381671352 0x23544ad873d144e 0xdf41bd83790786 0x1c4468835d1132) (w 0xf0e1bf882f06d6 0xe8c105811703d1 0x59c40789a9119a 0x1cf4513851310b6)) (q (w 0xdec1bc88d512b6 0x234408a88b106fa 0xdfc417836b00e2 0xd420f4c35d1132) (w 0x1c4468816702da 0xdfc41781151162 0xdb41ab435183d2 0x85430381ef0642))) (q (q (w 0x197421c88e70f92 0x1d5c39f87810856 0xed446683510a26 0x20bc1e188db03d2) (w 0xddc1bd837906fe 0x1c4468811506fa 0xa5455c41e986d6 0x7b462f81270e2e)) (q (w 0x5b44078167041e 0xcc4417837d0a26 0x1f4218873d144e 0xdec1bc836b03d2) (w 0x454458807111a2 0xa0a0f7c35d1132 0x1344738cb71122 0x197410581171a3e))))) (q (q (q (q (w 0xd7444c88cd0746 0x20bc0b3850d0a4e 0x144c0b6880f0662 0x235419a88eb06fa) (w 0x234408a88b103de 0x10c439e8a2700e2 0xde41b581e900fa 0x1024473420b86f6)) (q (w 0x10445cb84cb09be 0x23ac10583270fda 0x203c0f788d5066a 0x149c0b3816d105e) (w 0x289c28685130662 0x7a403e84310e7a 0x234408a88b106d6 0xdf41bd837900e2))) (q (q (w 0x4561a58dac80e3 0xda4038866111b5 0x8a4129824a80e3 0x7a614f804c82db) (w 0x77a0f7c56915b1 0x32620bac07f02ea 0x5ea105c0710206 0x85c5ac422988be)) (q (w 0xa56334801e8507 0x132129c2530011 0x94e3d68253073a 0x7f40ab81010ea9) (w 0x129c3f3822d186e 0xfac406856d070a 0x59c1c7872d10be 0x6040c4818d030a)))) (q (q (q (w 0xd6c1af82530582 0x55e3c38363068e 0x76234801d0a41 0x9ca129c46902f9) (w 0xa7e23a84c9075a 0xc9e0fb82bd0899 0x11b40794331890e 0x8345fd8a8a81e7)) (q (w 0x20c40fe87ee866b 0xd4600a80ac8697 0x235c498830b14e5 0x172c3ee430b868e) (w 0x190c49643578a0a 0xd8e0fe884686bb 0x6ca1b4c2091261 0xdae238890516fa))) (q (q (w 0x189c0c284e11a65 0x46c45581430bf6 0xdb61b083408237 0xdde3a184ab0aed) (w 0x57a1bcc071074d 0x13b410c83b704d2 0x31c1ba421981de 0x902063c7230d86)) (q (w 0x83467a42418226 0x42e304810a84d3 0xdee38e87bd0651 0x16142c085530fad) (w 0xdfe3b984c286fb 0x1ad21cec47511c5 0x1c435c43a380e2 0xed603886ba874f)))))) (q (q (q (q (q (w 0x27f21e1c07109ad 0x1c439743d380e2 0xe2e038838a87b3 0x1aca1f7c0710d5d) (w 0x1c436843f780e2 0xffe038887a87f7 0x33c213ac07104e9 0x1c4629440580e2)) (q (w 0x104e03885988823 0x1e3220bc0710b55 0x1c4266441f80e2 0x10c6038843e8857) (w 0x5aa04ec0710139 0x1c4074416b80e2 0x3a60ab891e80e3 0x51a0abc32b0421))) (q (q (w 0x56c5e5414785de 0xc60188bb082b7 0x2bba000c00102ad 0x55e2ba876d0dda) (w 0x10de6a88091113d 0x211a21fc6670421 0x1482223c9310402 0x219c048444b88e2)) (q (w 0x15fc10b87e08123 0x200c276821304f6 0x211c0fa88ed06c6 0x211c25883990726) (w 0x8040138930889f 0x200c0cf88470426 0x1f84476844f06c6 0x84e30782c6804f)))) (q (q (q (w 0xd8e3b58525084d 0x1db41ec87230219 0x2e5c58c8529074a 0x24c42658209135e) (w 0x21d44a081b90516 0x21a44a5865b12ae 0x15ec1c984031246 0xbac401845b08e2)) (q (w 0x255c272831b0db6 0xc0c307894b0cb6 0x23b4604825706c6 0x84c3088901118e) (w 0xa2c09682128517 0xa1402642138c16 0xa2e07482c105fe 0xe040c6825b0235))) (q (q (w 0x9fc148876b0286 0xc4c18b879310ee 0x200c074828b0636 0x75c47681fd008e) (w 0x17fc026411b8582 0x96e4e588c70f1e 0x1dac43481d907d5 0x1b944918a270c16)) (q (w 0x59c4ef81dd0d02 0x404142891f081e 0xb043d682ff1956 0x21a40ec427f809a) (w 0x95c20e8b091246 0x275c31389f51226 0x1d5438c8101020e 0x247c1a3816706ea))))) (q (q (q (q (w 0x200c13c89cb067a 0xc5418d831910ee 0x109413f830704b6 0xd402682c10656) (w 0x17ec34184c6820f 0x277c69981af0f66 0x189c1888193031e 0x96c4e58107108e)) (q (w 0x64c43941af8656 0x49c1e389df06be 0x6ba0ecc2c10242 0xc6443b81d9032e) (w 0x211c195825b062a 0x64c3624197820e 0x65c14087ad13be 0x41e1608107108e))) (q (q (w 0xa043d68a0d13bd 0x46c42381f50582 0x25fc1b44197820e 0x17408b88731006) (w 0xd141888a5719ee 0x46c42382c111da 0x24c202ec197020e 0xa4093880317ca)) (q (w 0x20944ef8203040e 0x1740c08193031e 0x176083811b108e 0x41e0c9817f11c9) (w 0xa9c17d86611019 0x183c4a582c70256 0x654030800d0ede 0x1f8208dc09703e2)))) (q (q (q (w 0x79438f8931134a 0x184408d890103ea 0x248c463860b12a2 0x5fc4128193032a) (w 0x48408582728237 0x6061f786b68217 0x7a0c7c2011059 0x7cc0b241938cca)) (q (w 0x11041494165863e 0x6be2f88564832f 0x286469584ed025d 0x1cc41d9886c83b3) (w 0x26dc3988661136e 0x26dc330873083cb 0x277c1a6802e83e7 0x132c29988631632))) (q (q (w 0x23a41f680ad05ee 0x8445998c370bce 0x243c1f586670cb6 0x182c42b875f03e6) (w 0xe141c682330c22 0x213c4db8731045e 0x23a20f2c04d03ca 0x199c32d89c707da)) (q (w 0x7ce3988385071a 0x125a068c0d114e9 0x792103c9ed0a9e 0x44460481e5802a) (w 0x1c5411a83588223 0x14b4295841700e2 0x1bcc1e9422f820a 0x10bc21683ab07c2))))))) (q (q (q (q (q (q (w 0x8bc2ba87611442 0x784082813b06ea 0x1c8c37681751332 0x11044e884dd09b2) (w 0x165c2098b0e845f 0x15d41c5852d0ef2 0x1db43ca8bf9056e 0x137426c822f0e86)) (q (w 0x27641f2422f8882 0x33437342358aea 0x82c0ee40cd81ce 0xfdc36940e782ea) (w 0x5d44cc89690102 0x47401b82e28417 0xb9416d84ce84af 0x9e604787f684b7))) (q (q (w 0x9fe6ea8ca30985 0xf6278811d0079 0x67a132c3f304c9 0xa0649d84710712) (w 0xa1611982310f25 0x2e605c841b0161 0x132145c1f503e1 0x4a4145809b8136)) (q (w 0xa2e3b585cc8253 0x113400586d90365 0xe601c8af08523 0x5f400483b107b9) (w 0x26005807700ea 0x26842bf839704f5 0x4a400581f50d96 0xec01580b2856f)))) (q (q (q (w 0x121c226857f04f6 0x4a400581f5056e 0x7d42c284868077 0x71c01e42b78252) (w 0xf6005857f04f6 0x58c0ae80f90011 0xf44d0803704ae 0x7d401d82b7023a)) (q (w 0xdc13f40098252 0x240fb8019023a 0x26094800703ea 0x22ea01dc6cd1251) (w 0xdc36c403d831e 0x13b40cf84451342 0x24094800b03ea 0x121c148800882c7))) (q (q (w 0x4a40b181f703ea 0x13a40d980770072 0x58c24381f7089a 0x4a400581f50012) (w 0x13b413d85808013 0x7d422689a10032 0x241ea81290016 0x85c27184c68073)) (q (w 0x8401c8037090e 0x24094800b004a 0x965df88288043 0x11ac012812d0105) (w 0xc8410b84e31682 0x2c0fa81f7089a 0x1302012c0090252 0x16042a2827b02b6))))) (q (q (q (q (w 0x2c00380f90fae 0x13b408e815d0012 0x9fc01081f5004a 0x7d4012811d09da) (w 0x5f2003c021000e 0x3e401583970172 0x121c010811d02ba 0x7d44d0800b088a)) (q (w 0x7a004c129000e 0x26dc01d40218cbe 0x9627982370cb6 0x4a400384870012) (w 0x11cc0c3851e800f 0x2461280fe8013 0x1222004c445000e 0x3fc0fa804d00ae))) (q (q (w 0x121c0208445000e 0x2405681e71342 0x111400380ff0316 0x79c0cf87968057) (w 0xac00a811301de 0x111424380090a9a 0x23401340099342 0x9e2228473030e)) (q (w 0xae0be80410161 0x18c02f83f301f2 0x111c07f854f00d6 0x121c00381f5004e) (w 0x241c189a1088a 0xfcc68e802a804f 0x121c0fa806b00be 0xae1c189a1088a)))) (q (q (q (w 0x15340f38041015d 0x73c16e8854806f 0x3bc23988e3006e 0x1c0fa802b01fe) (w 0xe0c4d08445090e 0x61c07f402b8d26 0x24013802b0316 0x3b2004c007088a)) (q (w 0x7f400b808f09da 0x1602013c0070e5a 0x242a281f509da 0x3ec24d85928057) (w 0xac226806b039a 0x1514013818b184e 0x502013c00903ea 0xae0fb80190022))) (q (q (w 0x9c015869d0e59 0x130a013c009000e 0x11cc0fb84ed0226 0xac2a28be88057) (w 0x26004802708e6 0x371a013c5450a41 0x16042c2853f042e 0x371a015c0ab03ea)) (q (w 0xac27180b5052e 0x7b408c80270156 0x1142ad402783ea 0x80c00b808f0057) (w 0x9c0ca81830e8a 0x9e0fa8a1f000e 0x11c400381910325 0x1140f64037804e)))))) (q (q (q (q (q (w 0x287c00387450406 0x26346e3403983ea 0xb840fa80391382 0x7d40138385006e) (w 0x5c01581a2804f 0x287c00388630412 0xae004802703ea 0x2401581f51bbd)) (q (w 0x21452d88628057 0xe4447b811903d6 0x7d450f80070056 0x2982015c009004e) (w 0xac0ca818314b6 0x7d40048a1f004e 0x4642ad4009800e 0x4cc013c39111ee))) (q (q (w 0x2fec5f0804c8057 0xde01381f503e2 0xac01b81190869 0x286455f817c8057) (w 0x5c0fa8bfa806f 0xe60fa8ddf000e 0x9ea013c0270056 0xdf42c080030c7a)) (q (w 0x16c543402b8366 0x46406789bf03da 0x240fa80391b8e 0x8f41914039804e) (w 0x11b40af803f1516 0x85c5da849b09ce 0x294c0fa8601000e 0x13b42c2811909da)))) (q (q (q (w 0x19643ef404583ea 0x4ac3cc84b90466 0x15e27580070246 0x15c031c9a50099) (w 0x9dc58040578c9a 0x8f411d82390406 0x48c51f4083800e 0x23c69582170106)) (q (w 0x196c4db87308107 0x20c0d984d5002a 0x1c022805708a6 0x1602022c039004e) (w 0x6cc22a860f0546 0x13400881f508a6 0x15e0138039008a 0x16140d9806f016d))) (q (q (w 0x1be0fa80850022 0x114037845100ad 0xaf2013c0270072 0x184c0c940398022) (w 0x9c01c8045808e 0x15e01380448073 0x6cc19082550851 0x1c0fa84a7042e)) (q (w 0x13b4695406f88a6 0x762037c06f0696 0x127c42a4083802a 0x8cc26780f501aa) (w 0x11ac26182d71592 0x20c10b81b30382 0x2400381f50006 0xe402b806f08a6))))) (q (q (q (q (w 0x1bc0c94083804e 0xe402b8083004e 0xedc10c8c3e8073 0x13b400381f50226) (w 0x1994001858080af 0x1134276800903ea 0x1efa037c0270072 0x1f1c5fb873d10de)) (q (w 0xee422d86070fb6 0x26b426384c30742 0x13b4037801f023e 0xe422687d10f9a) (w 0x10e40138009000e 0x1be3038df08073 0x20e1b38365001d 0xf2400389b70771))) (q (q (w 0x121c2798480811b 0x2b627984088157 0x121c32f8665046e 0x9601284868173) (w 0x12fa06ac0270072 0x13207ac66508d6 0x1bc13040fb854e 0x18428982a707c6)) (q (w 0xfc0a281cd02ce 0x121c0fa80870162 0x2684222806b0b8a 0x174c3928cac80df) (w 0xaac15781808233 0x1bb436181c308ba 0x2494026806f0eb6 0x464100817710c2)))) (q (q (q (w 0x51c05c8447069a 0x17140048e0f02b6 0x1242438b35003e 0x40401e800701fe) (w 0x35425f845b098e 0x3d404680270072 0x23406a8b35003e 0xf60138039090e)) (q (w 0x35401e8113098d 0x9c01c8487011a 0x43c09e403992f2 0x11d4261403d81fe) (w 0x121c1a5832680df 0x2ea05cc027011b 0x35626383b9079e 0x2ea07ac0270fe1))) (q (q (w 0x466035810f828a 0xc07a84ed0afd 0x7d44bc80b91052 0xa5205cc0390012) (w 0x1042e8868f0636 0x121c0fa829b007e 0x3d601d89a1088a 0x3d407f811300dd)) (q (w 0x121c27980070006 0xb7a037c1f5040a 0xd4422285d703f2 0x7d4102848709e6) (w 0x47c0c940f580de 0x104057811d8886 0x1bc07a80330726 0x13cc4d08445000e)))))))) (q (q (q (q (q (q (q (w 0xce0fa8205090e 0x11e2037c0070239 0x3bc2c58b090f2e 0x1114003806f0226) (w 0x1be24384f31342 0x130c0be80dd1a2d 0x3d608980ef0b16 0x1c03785d7007a)) (q (w 0x13cc1a889a1088a 0x7d41028033090e 0x2401380390172 0x11140fa803c80df) (w 0xa7c07a403d9342 0x69c05b411d8226 0x4a6035814d0247 0x4a406a81f50231))) (q (q (w 0x47407f803d00d6 0x24003803300de 0x13cc1a889a1088a 0x7d401c8205090e) (w 0x64a019c0b9004e 0x2dc053803d93ea 0x1c0fa84c301be 0x44c00680330072)) (q (w 0x56405d400d804e 0x2ac00f406f83ea 0x34037804d1652 0x5f403b89790006) (w 0xe4013800904f6 0xcc2c58113002a 0x1be2788796801b 0x8602682c30041)))) (q (q (q (w 0x8dc010803d0099 0x73427684f301b6 0x5f4006807701ea 0x5401381f500de) (w 0x3bc019858b0226 0x1e7462383b6801b 0x344d084ed0432 0x44c013800703ea)) (q (w 0x36013811308ce 0xc071869b07a1 0x240fa82050afe 0x179c4bc8039004e) (w 0x19aa010c033094e 0x2cd418d868f009e 0x199400f803d823e 0xc0068659046e))) (q (q (w 0x9c010800912f2 0x7d409181cc809f 0x3fc03580090072 0x26842228007001a) (w 0x1be02780270042 0x1ac01c81f5021d 0x2684003800d01fe 0x9c010844500de)) (q (w 0xa6421180b6814f 0xebc0be8579001e 0xe40fa80a7098e 0x1ac01984a70bce) (w 0x2684003800d01fe 0x1bc07c80f7009e 0xce0138021088a 0x13c0198123110d))))) (q (q (q (q (w 0x11144d080ff00d6 0x2400381f50042 0x260068039004e 0x1c00686fd01fd) (w 0x9c00484ed1342 0x268407f806b016e 0x3400484ed088a 0xe4013800703ea)) (q (w 0x34b2004c027011a 0x3fc02087e500be 0x161c565824103ce 0x7d40c684710896) (w 0x26842228487000e 0xe72006c00906a2 0x3fc28e818501de 0x11142438009000e))) (q (q (w 0x1224026402186a2 0x244d080210312 0xd6c0e54027888a 0xefc010403381ee) (w 0xfc05840398012 0x2241d6817c809f 0x72c039800301f2 0x13c007835f03a2)) (q (w 0xcc01c802700be 0x34010818900d6 0x1114243800903ea 0xd0a006c3511342) (w 0x62413e82cf0592 0x1d41af82ed01fe 0x1c0fa8245047e 0x268422284870012)))) (q (q (q (w 0x47c5494021801a 0x344d080250326 0x11140c48033001e 0x840fa8009090e) (w 0x4c01f80bc801b 0x44c0778033039a 0x7d400680ff030a 0x11142438009000e)) (q (w 0x3601083511342 0x5f400982bb01e5 0x44c0778797007e 0x3fc0cf80af030a) (w 0x84006806b00ee 0x121c22289a106a2 0x36004800703ea 0x862768d2b013d))) (q (q (w 0x2bc012cd2b0479 0x1c0fa80770042 0x92010c00d09da 0x7d41ad802105da) (w 0x342768009000e 0x962b788308043 0x8f408982bb06fd 0x7d40108025054a)) (q (w 0x342768009000e 0x3c4020827a8043 0x37c069857f02ba 0x162c261821701ba) (w 0xa9400481f50226 0x9e27684a70bce 0xc8463686590f25 0x1cb411982310d3a)))))) (q (q (q (q (q (w 0x179c15280270476 0x13b400381f5094e 0x8e2010c021001a 0x129c01085e7004e) (w 0x8600684ed000e 0x6400b80570b09 0x1c0fa84ed0042 0xaa003c08d001a)) (q (w 0x161455380450602 0x240fa833109da 0x2a40038011001a 0x7ec42740078012) (w 0x2acc5fd8c6f109a 0x260548335041a 0xfa2006c5f90ba9 0xd7c0bd40218202))) (q (q (w 0xbc58c40278452 0xbe4b789148057 0x225c405874f1151 0x1d841bb4033913a) (w 0xea01cc6e30dda 0x12cc512403b8cce 0x440f9403f895a 0x1160da804c8083)) (q (w 0x13e45d8c571181 0x136c3aa8cd507b1 0x2c34294852b0cf6 0xb6202bc1771786) (w 0x1af44ad83490e7e 0xf641d080c3017e 0x137c26d84c70416 0x197c26586730cf6)))) (q (q (q (w 0x14ac29480570202 0x132202bc4410f5e 0x1d841d089d701c2 0x15e02b8b19172e) (w 0x1be21d85390ae9 0xc3435e84170861 0x1ce4d3806f80de 0x62c290826504a5)) (q (w 0x8c4119821c80eb 0x11c42a784770b26 0x22610387ca80ef 0x224a046c4ed1275) (w 0x9c4153409f84da 0x2ae15287d8814f 0x23743ec821b0195 0xa242f98616815f))) (q (q (w 0x25604a83748173 0x363205dc9b71051 0x2aac6cd40bd82ee 0xa9415e821b042e) (w 0x2f409b40bf8ab2 0x112c4cb40bd936e 0x59c4ab88230a9e 0x18fc52340cb82d2)) (q (w 0x265432d84711296 0x2f409b80cb02ce 0x2f605d89b703ae 0x90c065c12d0c9d) (w 0x134305804a81a7 0x26dc4b0899703ae 0x1fea06ac1370176 0x4fa055c9290156))))) (q (q (q (q (w 0x40426580c1061e 0x132425f87470156 0xef4220843d0dae 0x1b9c22d84850742) (w 0xdbc31d886b0c4a 0x237449984a703be 0x370c58c40c187c6 0x207415e89290196)) (q (w 0x116c1f582a9022a 0x1c3c51387610e66 0x32e46e86e50dc6 0x15e1f184a700ad) (w 0x1a439981ad0499 0x100c36386df0eb2 0x6cc3a583a307d2 0x39c081881d04d6))) (q (q (w 0x2ac05f82170afa 0x77408080571252 0x30403f80810196 0x219446e891b0fb2) (w 0x196c6f389ef1266 0x1dac3158003094e 0x4dc06a89b71396 0x26dc4cb80bb017a)) (q (w 0x15e4bc89b712c2 0x2ae12683b50e95 0x26dc06a80571a05 0x75c025804c80af) (w 0x4b41408d7c8097 0x153c03b80af0d56 0x454197881d068e 0x874154862b08e2)))) (q (q (q (w 0x2c6449440778ed6 0xdc265819d16c2 0x404121893b1612 0x1c4436089cd03ba) (w 0x12c32d87d900ee 0x379c4e5876b0c56 0x265c23881d70112 0x164c118403792f2)) (q (w 0xdc54b407787d6 0x2f405d89b7026e 0xde4db896100ae 0x2f9c02bc0c30c39) (w 0x1b8c387871908ba 0xe6c4c040af8dca 0xaf440e40bd869a 0xf8c2f889f70fb2))) (q (q (w 0x2fe32d891b11ba 0x2f405f89791bcd 0x27bc025865b1236 0x272c01b89b7026e) (w 0x25844db89970176 0x14bc026404b936e 0xfe442740bd8e6e 0x90c2c385b5025a)) (q (w 0x15241fc828a817f 0x262060c8230e92 0x196c523892912f2 0x112c09680c101a6) (w 0x11c413382430b0e 0x26dc0b4899702ce 0x75c02580bb0d26 0x1ca04cc037026e))))))) (q (q (q (q (q (q (w 0x1c3c3b0832f059a 0x7743aa86e50dc6 0x1ce438893d069a 0x1cc08080bd1611) (w 0x11c41778693084a 0x1cc4bc88fe80e7 0x18d43c2836a80e7 0xaa410e84cf0ed6)) (q (w 0x11c438789f9065e 0x30e2128d6c8183 0x2d4061809f11fd 0x77418381011276) (w 0x30438d86e517ce 0x75c0448073125e 0x193a039c471069a 0x9e204fc471017a))) (q (q (w 0x7741878101011a 0x30438d86e517ce 0x1a4c32d809f1252 0x1cc1a681d70112) (w 0x26dc09b8099132e 0x258402580370176 0x2740ef4037936e 0x11c455f82508097)) (q (w 0x1c4db899680e7 0x1c4cb4037806e 0x119415880cc8113 0x1c41f780e70d7a) (w 0x8d4295816b07b2 0x8bc26c807f0102 0xc056408d89ba 0x27618a80a08133)))) (q (q (q (w 0x22fa04fc12504e5 0xeec1dc40a18cc2 0x2b603884c7083e 0x6c405ac9cd0041) (w 0xd342968441165e 0x1ccc0808c588177 0x2f637189d712d2 0xeec1dc83c10c51)) (q (w 0x2c64265808d083e 0x14a429580bd0ec2 0x219422083e30f5e 0x19bc3308d571266) (w 0x1eba046c177094e 0x1104060c3e30a5a 0x19846ab808d1296 0x35c41a80370142))) (q (q (w 0x207c4db89cb009a 0x198448d408d936e 0x782046c9b7011a 0x28843b686ed0a7a) (w 0x6f420440c38ec2 0x124c6b1400d801a 0x93c25c83028197 0x102417c85330632)) (q (w 0x15d42d383e6819b 0x334463852d035e 0x199c02682110006 0x22fc45a87a11182) (w 0x1bba069c76b1012 0x54c374845b0e7e 0x40405640d592d2 0x1d8458c84cb01aa))))) (q (q (q (q (w 0x21d44a084a7017a 0x14ac03f80810426 0x11043d786250a52 0x2ec0bb895110d2) (w 0x1dac404866f019a 0x13400180d302ee 0x25a402b845c815b 0x1c8c37686c317ce)) (q (w 0x233c1a68a510f6e 0x15e47d88f51202 0x15c05dc0cd0099 0x20241778003015a) (w 0x102202bc0d30ed6 0x12a429380cb06ba 0x1dac06980570422 0x23401b89b71396))) (q (q (w 0x2f9c16a83fa80af 0x1afc38c8697078a 0x1b9437486e313f2 0x2b61a681e10186) (w 0x31c3bb85db0b59 0x89439d87950f16 0x1bec2e183a515fa 0x5cc20883a707a6)) (q (w 0xf1420f40bd82de 0x2b4061878b020a 0xf2c19d84cb1442 0x2b625380810752) (w 0x1d8408f806f0fe9 0x7743aa86e3110a 0x1be1a6891710ba 0xc6c1dd8b510771)))) (q (q (q (w 0x1c426387f5083e 0x273403f8b190996 0x40444283e903be 0x14dc05680bd00de) (w 0xd3420a85f10a72 0x129c00180cd1246 0x13445c82ef0cde 0x217448b85bb11e2)) (q (w 0x1dac404891d1236 0x15c48180371396 0x117202bc9b7011a 0x52c372870f0816) (w 0x1be17789690abe 0x20439980c50155 0xfa44cc81750eb2 0x14c40378101015e))) (q (q (w 0x334498834d13ba 0x129c492886105de 0x330c48a88f30006 0x210c026843f1012) (w 0xbc4e5876b1256 0xdc02b88bb1252 0x15e0f1802f936e 0xd34296825d1c35)) (q (w 0xc00689bd058e 0x1b54064890f113e 0xbc4db803700ae 0xb1c3cd80c080e3) (w 0x14400d8b6f137a 0x227c064876b0006 0xdc03880570daa 0xbc051802f136e)))))) (q (q (q (q (q (w 0x291c025401b936e 0x75c4998865103a 0xbc29d881c805f 0x149c2a7802e8097) (w 0x30c277807480af 0x15c2208b2f005e 0x105c38c810c805f 0x291c2db88a10dc6)) (q (w 0x6fc03a8403103a 0x15c432893303ae 0x188416c822a80e3 0x41409d8139068e) (w 0xf6c0e983530e7e 0xf7c02c840d170a 0x5bc52385230786 0x142c0eb816702d2))) (q (q (w 0x12422086611266 0xab435e40598916 0x101c38783d90786 0x1640ef86250dca) (w 0x30c31a8b190916 0xe4c1dd84ef158a 0x374c02b802f00e2 0xb2c234856d0ff6)) (q (w 0x142c34981510526 0x355c22088651266 0x198406b87310c16 0x2cbc27780c2805f) (w 0x15e220852703ce 0x1fec31b830d0129 0x13bc202803d0d7a 0x317402cc0750776)))) (q (q (q (w 0xd342f8804b00ae 0x2194499802f1296 0x35c398860b1aae 0x55a017c5b50cc2) (w 0x2cbc5188a47016a 0x12e22085270a9e 0x194041824f054d 0x62c035852303a6)) (q (w 0x19618c884480af 0x11a46e980570441 0x3c2c9856d00da 0x182c0a8804b0596) (w 0x19433080d70e62 0x20742938058801f 0xd342f8873918ba 0x1f43ec800f1296))) (q (q (w 0x1cc43058d57005e 0x28401b81d701ae 0x2194499801b0b6a 0x1344db84410cc2) (w 0x26dc41a89b7103e 0x3c33088dc801f 0x14bc299400f936e 0x20841e78d94805f)) (q (w 0xb4c111817d0c66 0x2fc565812d023e 0x11c4272809f0486 0x132c3d3807680af) (w 0x11c45e18b0d0a4e 0x40436d8d6c80b3 0x59c305876b00b2 0x65c03e87c700ae))))) (q (q (q (q (w 0x199c1088471013e 0xdc0eb88bf0f42 0x874538859480af 0x15a40f3860b0ed6) (w 0x139429082431596 0x162035c471005e 0x11c458481010882 0x35b202cc76b02ce)) (q (w 0x1643d3812d0d06 0x1ac305876b0f56 0x3c01b8471013e 0x78202cc01b136e) (w 0x314201cc03f0072 0xbe421084190a96 0x1a943b58409158a 0x15c40a8860b0096))) (q (q (w 0x18d40b387b0807f 0xfac25d85210552 0xde421581548097 0x2040b781db07fe) (w 0xb34197406d80fe 0x10ac37286bd0e1e 0x1c658681dd0eaa 0x404256866d07d1)) (q (w 0x12c22d806d00e2 0x317429385370a72 0x182c3b589450be2 0x1f6401f8d63069a) (w 0x24cc432803900fa 0x16410886670882 0x3c4db81d700ae 0x238201cc0370036)))) (q (q (q (w 0x182c293834d18ba 0x22cc4f6820713be 0xe40058011002a 0xe6026801b03ae) (w 0x15c40ea86310d0d 0x1ac026403f88e2 0xcba02bc8cb02ce 0xaa429386990e26)) (q (w 0x1eac1f5804b0c6a 0x2404238876b1a76 0x15c4e588cb007e 0xdc01f8901069a) (w 0x23e421f88b51196 0x6c4db800f0072 0x3c4db8842801f 0xbec04380a68073))) (q (q (w 0x1f4c063812d1592 0x2543db83071ada 0x1eac10e86350d2e 0xbbc305876b07ea) (w 0x24c41a68471124a 0x13445d88d7007e 0x26dc494843f136e 0x6c01b800f0072)) (q (w 0x26dc2c68436801f 0x227a01cc00f0036 0x151428f4057805a 0x5dc0b488d31022) (w 0x1661c1838502ce 0x132035c76b086d 0xa84026406d812e 0x1d65d3804c80e3))))))))) (q (q (q (q (q (q (q (q (w 0x132018c0310099 0x2dac026407797c6 0x1fe630804c80fb 0x132041cb570099) (w 0x12dc0264087942e 0x256088804c811b 0x13204bc6810099 0xd5402640a185d2)) (q (w 0x2ae602804c814f 0x132056c32d0099 0x96402640938126 0x2d612f804c815f) (w 0x132013c0270099 0xc2c02640bd9836 0x306134804c817f 0x132061c11b0099))) (q (q (w 0x2e2402640c58426 0x196032804c818f 0x132017c02f0099 0x440f2404d81ae) (w 0x1c35140c98016 0x160402180468197 0xa021c1f507e2 0x7da006c00d007e)) (q (w 0x13fc0dd844d16c2 0x13fc1a540478086 0xc82021c0470086 0x140c16f40478436) (w 0x33627582050b02 0xe1c1c180c90bd9 0x34e4db81468193 0x350a060c1830181)))) (q (q (q (w 0x34c3e240d5806e 0x36e003881e81af 0x25ac4318c6f1031 0x22545e5840881bb) (w 0x1e618d807881c3 0x25e406980391055 0x6c4db80568073 0x6e4bc80d31056)) (q (w 0x3c33089b7107d 0x3a01cc03912f2 0x3e01c801b12f2 0x38e00789b71a85) (w 0x1da405d87ab0005 0x15c44db858902a2 0x35d4022876a81cf 0x112c2c9804b02ce))) (q (q (w 0x1da2022c34d08e2 0x149c2e98045136e 0x211c60b834d18ba 0x20e442080e301ce) (w 0x272c007882d1066 0x3e01c801b12f2 0x22bc06b80090065 0x26007897901a6)) (q (w 0x1c7c39583350fb1 0x644049401b9236 0x22fa019c12b0b6a 0x20d43308d570036) (w 0x272c584884b0066 0x3c095804d12f2 0x156a00dc9b703c6 0x6c0454039822e))))) (q (q (q (q (w 0x17d401984428037 0x25e4026812b0cd6 0x22c06988a3015e 0x14200dc00f0036) (w 0xc44d800d0ed6 0x26dc4bc80d3005a 0x6c46c89cb0012 0xca414780768013)) (q (w 0xae4018800d9376 0x2ac4e5899b00fa 0x42c09a80050136 0xc64db84a71666) (w 0x272c0a8876b0175 0x272c1b1899a8067 0x11c46b68b090db6 0x116c2878082808b))) (q (q (w 0x4ac2538b09186e 0x272c0b3804e8097 0x1d844eb804b0156 0x231c45c852d165e) (w 0x13e0858979116a 0x27340258b2f11e1 0x59c3c883e90eb2 0x30dc04181ff020e)) (q (w 0x12e09584a712f2 0xaa41a6830714b1 0x266c062807d02ce 0x13c02580050156) (w 0x42c02280030066 0x129c599812b12f2 0x3c00d80090062 0xc63808009936e)))) (q (q (q (w 0x12e4db8009132d 0xbe42a785170119 0x15c403f831b0632 0xd5c1eb82f8809f) (w 0x384027811705ee 0xbc3b584af01be 0x13e4e5857102a2 0x2f746c580c10fb1)) (q (w 0x22fc47c85f10882 0x25e4333890d1ac6 0xc4025804f0422 0x272c007801b0012) (w 0xd342968c5c80a3 0x358c48188bf11f2 0x272c0288667121a 0x12c027821112f2))) (q (q (w 0x3c00d80090062 0x10fc4944009936e 0xcd43e940318012 0xfd466189f71032) (w 0xcc49889cb1256 0x112019c003122a 0x25b401880330256 0x228c00789791176)) (q (w 0x26dc00d80d30012 0xf240b0858e8013 0x131426384690772 0x6aa007c4eb15ae) (w 0xeec1ec806901d6 0x17042e886210172 0x1af4347832f0d92 0x1c3c3bf86bf0dee)))))) (q (q (q (q (q (w 0x1ba4183830d0dba 0x207457787550dca 0x13ac15e8a471462 0x219445f883f0802) (w 0x1f6400489791266 0x1cc44a280490037 0x3c08089cb0cc2 0x194508803d011e)) (q (w 0x20a46a8804d09d6 0x37e2007c00912f2 0x149c2ac8de51462 0x11e41e4858f16b2) (w 0x110c263845b08da 0x13ac4bc8ad7098a 0x25d448d88bf0012 0x272c00d89448063))) (q (q (w 0x47c398808f0092 0x20fc0188101024a 0x194026800f0cc2 0x3e41480091aa2) (w 0x20c402c8acf0fdd 0x86c076832109fe 0x6c0a0890a8037 0x6e45f88dd0422)) (q (w 0x1cc2007c00f103d 0x29c0938121032a 0x5a018c7d900c6 0xce10783091bbe) (w 0x229c40f812b0865 0x3c00480d30cc2 0xf60698056801f 0x87431882f70639)))) (q (q (q (w 0x13ac02284710bfa 0x35421f80458b12 0x25e4007803d01a2 0x1d4c098403d8012) (w 0x4541f483070552 0x28c438787190ea2 0x1b8c3608a471b16 0x6c02381410dca)) (q (w 0xdc06988a7117e 0x162430d87d9107e 0x229c41f8037008a 0x3444bc80d3007a) (w 0xa0a00dc009001e 0x227c01ec5c70006 0x20ac01b80478f8a 0x25e400480d31136))) (q (q (w 0x1ba024c01b001e 0x1ccc1f187590042 0x1f443ea87db02ee 0x1f1c3e6834d0f7e) (w 0x2d643f0882108b6 0xc200803d0176 0x1dac404897909d6 0x6c00780091396)) (q (w 0x169449640218092 0x354010843e8093 0x1dac02480008097 0x22fc01b80211396) (w 0x2400d804b107e 0x96c0064001801e 0x35b457f8073107a 0x11c40958b33019e))))) (q (q (q (q (w 0x25e406984a7005a 0x240078001132e 0x8443338030801b 0x10200dc979008a) (w 0x186c4bc801b0016 0x344e5806b0b12 0x36000800f0012 0x351c00dc127018d)) (q (w 0x8610783091bbe 0x2ccc6a381a50155 0x98c1bd4031894e 0x177c342830505fe) (w 0x26fc17880c3100e 0x1403680831612 0x272c3b589ef0062 0x42c59980630042))) (q (q (w 0x264425380030256 0x25e44b08de7132e 0x34000800f0012 0x34c44d80468043) (w 0x3400789790012 0x21240ad40318042 0xbc2d283fd0092 0x3ea017c9cb0ed6)) (q (w 0x18452580b10046 0x29c10a803900aa 0x10fc398402380da 0xc246ef801b180e) (w 0x2ac6034041841e 0x362c0338d62808b 0x1f1c0228903121a 0x1c6c38689d713f2)))) (q (q (q (w 0xc1c05383750e32 0xbc472807d034a 0x25e4000800d0082 0x8400780311396) (w 0xf43e340458012 0x25e445f86670422 0x4ac33e8b58808f 0x23e2024c4eb0006)) (q (w 0x358c025c66705e2 0x8c0248211121a 0x25e40178047000a 0xc44e580010082) (w 0x24007800d0042 0x358c031804a8047 0x27c0908211121a 0xbc0238023008a))) (q (q (w 0x3400089790082 0x8400780311396 0x540f940018012 0x4006c00b0022) (w 0x2d62000c00912f2 0x2627584711042 0x1602000c9b70001 0x3e10a817904de)) (q (w 0x13d427d826f052d 0x224000400f801e 0xec0654021936e 0x2142017c0010047) (w 0x13fc19f82470946 0x7d4017832103ee 0x34c000801f0042 0x323c553817c805f))))))) (q (q (q (q (q (q (w 0x92427f831b17b6 0x25e44d08019089a 0x400f802103ea 0x26dc017401981a6) (w 0x16c62640198032 0xc6c6338449179a 0x16bc10480dc805f 0xbc0d183910352)) (q (w 0x1f2018c1f50c06 0x317c143817f0636 0x7d401888f712d6 0x32a018c0d3003e) (w 0x2ca01dc0010cc6 0x1a2c63b84f5042e 0x85c05b40418d12 0x2a8c02a80410b06))) (q (q (w 0xbc5e68c4d010a 0x1a0c428402f8c06 0xbdc26740418b06 0xbc020806301b2) (w 0x7c00780070076 0x8400c803101a6 0x3e4db800103ea 0xc40698033003d)) (q (w 0x7c00781f50036 0x84000801901a6 0xc400780791b8e 0x7c0fa80210032) (w 0x322007c0d30002 0xbcc3be88e10bde 0x23b446984390a4e 0x16142c086350b82)))) (q (q (q (w 0xcfc348804301da 0x5c01b805909fe 0xd4441880250696 0x34c000801f03ea) (w 0x25e400888cb1166 0x2e007800b002a 0x26dc104800d11ad 0x2c67580390fde)) (q (w 0x4069801f12f2 0x193c4314001801e 0x3619580008017 0x2007c2b50001) (w 0x66c00040118a3a 0x5e0cc8000802b 0x200cc18d0001 0xcf4000401b8672))) (q (q (w 0x861a08000803f 0x2012c3450001 0x2444000402f8582 0xce1df80008063) (w 0x201bc2c50001 0xccc0004039857e 0x1061b080008077 0x2021c35f0001)) (q (w 0x16440004045866e 0x1263bd8000808f 0x2025c6710001 0x3413a404d8cea) (w 0x13e1138000801b 0x2028c7b30001 0x194c00040558f0e 0x16634a800080af))))) (q (q (q (q (w 0x202dc8530001 0x21c000406190be 0x1961c7800080c7 0x2033c8ab0001) (w 0x14c0004069923e 0x1ae0a1800080a7 0x201ac0350001 0x284000406d812e)) (q (w 0x1ce084800080df 0x203bc1b70001 0xa40004079904e 0x1ee03d80008053) (w 0x203ec5fb0001 0x2e1c000407f815a 0x2160a780008107 0x2043c0a90001))) (q (q (w 0x368c0004089816a 0x2360b680008117 0x2013c0270001 0x283c000408f81d2) (w 0x25e05f80008127 0x204dc36d0001 0x17400040a1851a 0x87400d82228003)) (q (w 0x1dac0198979113e 0xa1202ecd511396 0x11c4048864b0e6e 0x227c01f8960814f) (w 0x164a01fc9791aa2 0x11c405386570c5a 0x592053c64b0f56 0x71431980a5079e)))) (q (q (q (w 0x7bc0de817d0086 0x2b2c002812f0392 0x8411182430896 0x1404015400588e2) (w 0x19a44de82c716de 0x1e9c26586830146 0x1400c80150022 0x1eac32580a7073e)) (q (w 0x1dac0168091043a 0x25e402e8d511396 0x227a002c89f007e 0x265a002c005000e) (w 0x1dac414802f043a 0x1ca015c9cb000a 0x207a016c31904c6 0x186c125803f813a))) (q (q (w 0x1dac018808d010a 0x14015802d1396 0x19844cd87308087 0x940368017103e) (w 0x252a02ec0050086 0x8404d8347192e 0xacc05e87d88043 0x207401080150116)) (q (w 0x13c33088351aae 0xb402989cb00ba 0x14015804312f2 0x17615980bc8043) (w 0x3ea010c0211085 0xa611d82b30052 0x154404806d06e2 0x84017804b0c36)))))) (q (q (q (q (q (w 0xac016804300a6 0x8c00289cb0ed6 0x2e0058748800b 0x26bc3b685b30091) (w 0x1b546af8b1907c6 0xd1c26589bd16de 0xc4008891053a 0xdc22d80e10132)) (q (w 0x1dac6a8871d0a66 0x258470689791396 0x5c40064003800a 0x2fe457985e10102) (w 0x28844eb8a4d02ea 0x15d43b687610dda 0x11042f883e30a5a 0x26f45b782c70daa))) (q (q (w 0xc4bc8e0d1396 0x8040444003800a 0x2ef2001c0a30006 0x214033808f00fe) (w 0x18bc4cd809f0016 0xbc03e8051084a 0x272c3b58829006a 0x1ca005c003000a)) (q (w 0xc40f4824b062a 0x234042400d805a 0x10402c40218062 0x17422140138026) (w 0x10400f80770fb2 0x4c0108661199a 0x4e40f802d02a2 0x19dc4eb861f0a19)))) (q (q (q (w 0x317459783730ec2 0x246c4a583e30a5a 0x4c33088351aae 0x2c4e58979000a) (w 0x4e06d88430006 0xd1c3c88ddd1c35 0x1a402a808f02ce 0x11c04f845b0042)) (q (w 0x272c3b5871d00fa 0xd4212802f000a 0x8e001800b0026 0x25c03480790e49) (w 0x266c22d80310476 0x11c6638001013e 0x24ac026871d00fa 0x8c48a89cb0ed6))) (q (q (w 0x1094017802d000a 0xc0058013006a 0x1d403280268003 0x1c243844500fa) (w 0xb4009802f0002 0x600280030016 0x4001c087132d 0x1e043889e800b)) (q (w 0x33dc049400b8002 0x22a006c033001a 0x34041807700c6 0x207c03e400d80de) (w 0x272c04380138ed6 0x2c0008005001a 0x1601d86508003 0xec005cbbd095d))))) (q (q (q (q (w 0x2e005801e8047 0x7e238859507d9 0x2082013c4eb0f4d 0x6e2015c63d08f2) (w 0x18f4410802b0932 0xf34314402b89d6 0xb9c5ac83950bb2 0x682015c4eb0056)) (q (w 0x7c07283250292 0x17f42388243043a 0x25e444f800909d6 0x44b08d510b12) (w 0x26004889e803f 0xfac0088027113d 0x16244bc80090a2e 0x5400089611aa2))) (q (q (w 0xf43814009803e 0x35440048979113e 0x1e003800112c2 0xba004c2f51025) (w 0x265a002c00f000a 0x15c1258263012a 0xc44e58007000a 0x18bc01140058066)) (q (w 0x1c414802f00d6 0x1600289cb0ed6 0x1c002882900d1 0x92c01f80a0800b) (w 0x1c01680310042 0x74262858e801f 0x2407d401189d6 0x44477847d00be)))) (q (q (q (w 0xe403b804f00f6 0x26034802d004a 0x4603d804f0049 0x207a00ec81300e5) (w 0x24008801f8056 0x14016800f00d2 0x272c4bc80070002 0xc14168834e800b)) (q (w 0x1d4283400985fa 0x266c1c9839916c6 0x5c63e80850c0a 0x6c01889cb000e) (w 0x460008005008a 0x20a403e80710129 0x272c3b580070022 0x46002801b0066))) (q (q (w 0x20a402d888f00c1 0x272c3b580070022 0x22008c0050066 0x265c4cd822d0472) (w 0x154047888f00fe 0x143b58829005e 0x264e580070022 0x20a4017862f0015)) (q (w 0x272c3b580070012 0x2e00780098022 0xb403d815101f9 0x5c00a8730801f) (w 0x444bc802a8023 0x3c40f86611336 0x2400280070002 0xf410f8c12801f)))))))) (q (q (q (w 0x1b403e84eb0ada 0x223c4bc83710052 0x13438e862f011e 0x272c3b5800f00aa) (w 0x1c0048001000a 0x33440f400f8016 0x5404580bd043e 0xc6c002800b0032)) (q (w 0x13c03d801d05ea 0x4004802f005a 0x1ec00f800f000e 0x3c017804f12f2) (w 0x1c004802d0002 0x4a001c0030003 0x21c001800d1396 0x64db80070002))) (q (w 0x11c44d4003870a 0x162400186610cd2 0x44db88dd0002 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h56 h59 h95 h119 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u120 := (R u56 Z2859 56)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3938,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u32 Z787 32),Z1903,(R Z2800 u120 120)⟩,⟨⟨Z318,(R Z4022 u23 23),Z318,Z318⟩,Z1059,Z2117,Z3112⟩,⟨⟨Z512,Z4113,Z512,Z512⟩,(R Z1391 u123 123),Z2269,Z3524⟩,⟨Z647,(R u98 (R u65 Z1689 65) 98),(R (R Z2484 u111 111) u128 128),Z3806⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3958,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z826 u96 96),(R u98 Z1950 98),(R u59 Z2927 59)⟩,⟨⟨Z347,Z4040,Z347,Z347⟩,(R u119 Z1168 119),(R u98 Z2158 98),Z3222⟩,⟨⟨Z550,Z4131,Z550,Z550⟩,(R Z1441 u96 96),(R (R Z2325 u111 111) u125 125),Z3618⟩,⟨Z667,Z1746,(R u98 (R u82 Z2586 82) 98),Z3854⟩⟩,⟨⟨⟨Z185,Z3976,Z185,Z185⟩,(R u82 Z907 82),(R u56 Z2019 56),Z2992⟩,⟨⟨(R u1 Z415 1),Z4060,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1274,(R Z2218 u111 111),Z3337⟩,⟨⟨Z590,Z4151,Z590,Z590⟩,(R (R Z1497 u95 95) u125 125),Z2357,Z3686⟩,⟨Z709,(R u34 Z1803 34),Z2647,(R Z3899 u8 8)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3999,(R u65 Z237 65),(R u65 Z237 65)⟩,Z967,Z2076,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z455,Z4094,Z455,Z455⟩,(R u82 Z1325 82),Z2247,Z3458⟩,⟨Z615,Z1535,Z2377,Z3758⟩,⟨(R (R Z749 u31 31) u47 47),Z1854,(R (R Z2724 u55 55) u61 61),(R Z3917 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3943 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z796 32),(R u34 Z1917 34),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨Z330,(R Z4026 u23 23),Z330,Z330⟩,Z1069,(R u34 Z2126 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z525,Z4117,Z525,Z525⟩,(R u32 Z1400 32),Z2275,Z3568⟩,⟨Z652,(R u34 Z1720 34),Z2488,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3963 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R u1 Z838 1) 18),Z1971,Z2958⟩,⟨⟨Z380,Z4045,Z380,Z380⟩,Z1235,(R u59 Z2173 59),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z556,Z4135,Z556,Z556⟩,(R Z1446 u96 96),Z2330,Z3633⟩,⟨Z671,Z1765,(R u59 Z2602 59),Z3866⟩⟩,⟨⟨⟨Z194,(R Z3981 u23 23),Z194,Z194⟩,(R u82 Z914 82),Z2039,Z2998⟩,⟨⟨(R u1 Z424 1),Z4079,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1285,(R (R Z2222 u111 111) u123 123),Z3378⟩,⟨⟨Z597,Z4156,Z597,Z597⟩,(R u32 Z1501 32),Z2362,Z3704⟩,⟨Z716,(R u98 Z1826 98),Z2681,(R Z3904 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u22 22),Z4007,(R (R (R Z270 u2 2) u8 8) u22 22),(R (R (R Z270 u2 2) u8 8) u22 22)⟩,(R u82 Z1010 82),Z2091,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z471,Z4100,Z471,Z471⟩,(R u82 Z1332 82),Z2254,Z3464⟩,⟨Z621,(R Z1547 u96 96),Z2381,Z3762⟩,⟨(R Z771 u95 95),Z1872,(R u119 Z2730 119),(R Z3922 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3948,(R u65 Z30 65),(R u65 Z30 65)⟩,Z808,(R u98 Z1936 98),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z334,(R Z4031 u23 23),Z334,Z334⟩,(R u82 Z1107 82),(R u34 Z2134 34),(R Z3123 u128 128)⟩,⟨⟨Z541,Z4122,Z541,Z541⟩,(R Z1418 u20 20),(R (R Z2300 u47 47) u61 61),Z3595⟩,⟨Z657,(R u98 Z1732 98),Z2538,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3968,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R u65 Z864 65) 82),(R (R Z1984 u47 47) u55 55),(R Z2962 u123 123)⟩,⟨⟨(R Z400 u88 88),Z4051,(R Z400 u88 88),(R Z400 u88 88)⟩,Z1254,(R u59 Z2186 59),Z3318⟩,⟨⟨Z560,Z4140,Z560,Z560⟩,(R (R Z1471 u31 31) u61 61),Z2335,Z3642⟩,⟨Z695,Z1781,Z2623,Z3875⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3991,(R u1 Z211 1),(R u1 Z211 1)⟩,Z949,Z2046,Z3013⟩,⟨⟨(R u65 Z437 65),Z4083,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1299 18),Z2229,Z3417⟩,⟨⟨Z604,Z4161,Z604,Z604⟩,Z1510,Z2367,Z3726⟩,⟨Z721,(R u98 Z1836 98),(R Z2696 u120 120),(R Z3908 u8 8)⟩⟩,⟨⟨⟨Z281,Z4013,Z281,Z281⟩,Z1023,Z2102,(R u59 Z3073 59)⟩,⟨⟨Z488,Z4104,Z488,Z488⟩,(R u59 Z1345 59),Z2258,Z3489⟩,⟨Z631,(R Z1552 u96 96),(R (R Z2456 u47 47) u64 64),Z3767⟩,⟨(R (R Z775 u95 95) u111 111),Z1886,(R u56 Z2755 56),Z3928⟩⟩⟩,⟨⟨⟨⟨Z88,Z3952,Z88,Z88⟩,Z816,(R u98 Z1943 98),Z2912⟩,⟨⟨Z341,Z4036,Z341,Z341⟩,(R u82 Z1120 82),(R u98 Z2151 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z545,Z4126,Z545,Z545⟩,Z1429,Z2311,Z3614⟩,⟨Z663,(R u98 Z1739 98),(R u34 (R u18 Z2560 18) 34),Z3842⟩⟩,⟨⟨⟨Z173,Z3972,Z173,Z173⟩,(R u82 Z901 82),Z2011,Z2977⟩,⟨⟨(R Z404 u88 88),Z4055,(R Z404 u88 88),(R Z404 u88 88)⟩,Z1265,Z2200,Z3325⟩,⟨⟨Z569,Z4147,Z569,Z569⟩,Z1490,Z2343,Z3670⟩,⟨Z702,Z1795,(R u119 Z2633 119),Z3881⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3995,(R u65 Z227 65),(R u65 Z227 65)⟩,Z961,(R Z2060 u120 120),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R u65 Z447 65),Z4090,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1311,Z2236,Z3439⟩,⟨Z611,(R Z1525 u22 22),Z2371,Z3739⟩,⟨Z726,(R u98 Z1840 98),Z2710,(R Z3912 u8 8)⟩⟩,⟨⟨⟨Z293,(R Z4017 u23 23),Z293,Z293⟩,Z1051,Z2111,(R u59 Z3080 59)⟩,⟨⟨Z498,Z4108,Z498,Z498⟩,Z1375,Z2265,Z3496⟩,⟨Z637,(R u34 (R u1 Z1663 1) 34),Z2474,Z3794⟩,⟨(R u32 Z780 32),Z1898,Z2787,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3939,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u32 Z789 32),Z1905,(R Z2801 u120 120)⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4023 u23 23),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,Z1063,(R u34 Z2119 34),Z3113⟩,⟨⟨Z513,Z4114,Z513,Z513⟩,(R (R Z1392 u95 95) u123 123),Z2270,Z3525⟩,⟨Z648,(R u98 (R u65 Z1692 65) 98),(R (R Z2485 u111 111) u128 128),Z3808⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3959,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z829 u96 96),Z1955,(R Z2937 u61 61)⟩,⟨⟨Z350,Z4041,Z350,Z350⟩,(R u119 Z1171 119),(R u98 Z2160 98),Z3223⟩,⟨⟨Z551,Z4132,Z551,Z551⟩,(R Z1442 u96 96),(R (R Z2326 u111 111) u125 125),Z3619⟩,⟨Z668,Z1751,(R u98 (R u82 Z2587 82) 98),Z3856⟩⟩,⟨⟨⟨Z187,Z3978,Z187,Z187⟩,(R u82 Z909 82),(R u56 Z2025 56),Z2994⟩,⟨⟨(R u1 Z420 1),Z4062,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1277,(R (R Z2219 u111 111) u123 123),Z3339⟩,⟨⟨Z592,Z4152,Z592,Z592⟩,(R Z1498 u125 125),Z2358,Z3688⟩,⟨Z711,(R u34 Z1810 34),(R u56 Z2653 56),(R (R Z3900 u8 8) u23 23)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4000,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z998 82),Z2077,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z459,Z4097,Z459,Z459⟩,(R u82 Z1328 82),Z2250,Z3460⟩,⟨Z616,Z1536,Z2378,Z3759⟩,⟨(R (R Z750 u31 31) u47 47),Z1866,(R (R Z2726 u55 55) u61 61),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3944,(R u65 Z27 65),(R u65 Z27 65)⟩,Z804,(R u34 Z1918 34),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨Z331,(R Z4027 u23 23),Z331,Z331⟩,Z1070,(R u34 Z2128 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z530,Z4118,Z530,Z530⟩,(R u32 Z1401 32),Z2276,Z3582⟩,⟨Z653,(R u34 (R Z1729 u2 2) 34),Z2512,Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3964,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R u1 Z840 1) 18),(R (R Z1979 u47 47) u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z383,Z4047,Z383,Z383⟩,Z1236,(R u59 Z2178 59),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z557,Z4136,Z557,Z557⟩,Z1447,Z2331,Z3635⟩,⟨Z692,Z1770,(R u59 Z2608 59),Z3868⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3982 u23 23),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 (R Z916 u66 66) 82),Z2041,Z3001⟩,⟨⟨(R u1 Z426 1),Z4080,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1286,Z2223,Z3380⟩,⟨⟨Z599,Z4157,Z599,Z599⟩,(R u32 Z1503 32),Z2363,Z3706⟩,⟨Z718,(R u98 Z1827 98),Z2682,(R Z3905 u8 8)⟩⟩,⟨⟨⟨Z275,Z4008,Z275,Z275⟩,(R u82 Z1011 82),Z2093,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z472,Z4101,Z472,Z472⟩,(R u82 Z1334 82),Z2255,Z3465⟩,⟨Z622,(R Z1548 u96 96),Z2435,Z3763⟩,⟨(R Z772 u111 111),Z1875,(R u119 Z2739 119),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3949,(R u65 Z31 65),(R u65 Z31 65)⟩,Z810,(R u98 Z1937 98),(R (R u119 Z2855 119) u120 120)⟩,⟨⟨Z335,(R Z4032 u23 23),Z335,Z335⟩,(R u82 Z1108 82),(R u34 Z2137 34),Z3177⟩,⟨⟨Z542,Z4123,Z542,Z542⟩,Z1423,(R (R Z2302 u47 47) u61 61),Z3596⟩,⟨Z658,(R u98 Z1735 98),Z2539,Z3831⟩⟩,⟨⟨⟨Z139,Z3969,Z139,Z139⟩,(R u82 (R u65 Z866 65) 82),(R u119 Z1990 119),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z401,Z4052,Z401,Z401⟩,Z1259,(R u59 Z2190 59),Z3319⟩,⟨⟨Z564,Z4141,Z564,Z564⟩,Z1478,Z2337,Z3644⟩,⟨Z697,Z1789,(R u119 Z2626 119),Z3877⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3992,(R u1 Z212 1),(R u1 Z212 1)⟩,Z951,Z2052,Z3015⟩,⟨⟨(R u65 Z441 65),Z4084,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1302 18),Z2230,Z3424⟩,⟨⟨Z606,Z4165,Z606,Z606⟩,(R u32 Z1512 32),Z2368,Z3733⟩,⟨Z722,(R u98 Z1837 98),(R Z2699 u120 120),(R Z3909 u8 8)⟩⟩,⟨⟨⟨Z282,Z4014,Z282,Z282⟩,Z1043,Z2103,(R u59 Z3074 59)⟩,⟨⟨Z489,Z4105,Z489,Z489⟩,(R u59 Z1351 59),Z2259,Z3491⟩,⟨Z632,(R u32 (R u24 Z1620 24) 32),(R (R Z2458 u47 47) u64 64),Z3773⟩,⟨(R (R Z776 u95 95) u111 111),Z1887,(R u56 Z2756 56),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3954,(R u1 Z99 1),(R u1 Z99 1)⟩,Z818,(R u98 Z1944 98),(R u59 Z2914 59)⟩,⟨⟨Z343,Z4037,Z343,Z343⟩,(R u82 Z1121 82),(R u98 Z2152 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z546,Z4127,Z546,Z546⟩,Z1430,Z2320,Z3615⟩,⟨Z664,(R u98 Z1740 98),(R u34 (R u18 Z2561 18) 34),Z3847⟩⟩,⟨⟨⟨Z174,Z3973,Z174,Z174⟩,(R u82 Z902 82),Z2013,Z2978⟩,⟨⟨(R Z405 u88 88),Z4056,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1267,Z2205,Z3327⟩,⟨⟨Z575,Z4148,Z575,Z575⟩,(R Z1494 u95 95),Z2345,Z3680⟩,⟨Z704,Z1799,Z2636,(R Z3895 u8 8)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3996,(R u65 Z231 65),(R u65 Z231 65)⟩,Z963,Z2064,(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨(R u65 Z449 65),Z4091,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1316 82),Z2240,Z3451⟩,⟨Z612,Z1532,Z2374,Z3741⟩,⟨Z735,(R u98 Z1841 98),Z2719,(R Z3913 u8 8)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4018 u23 23),(R Z295 u66 66),(R Z295 u66 66)⟩,Z1052,Z2112,(R u59 Z3081 59)⟩,⟨⟨(R Z509 u66 66),Z4109,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1381,Z2266,Z3505⟩,⟨Z638,(R u34 (R u1 Z1666 1) 34),Z2476,Z3800⟩,⟨Z781,Z1899,Z2788,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3940,(R u65 Z24 65),(R u65 Z24 65)⟩,Z790,(R u34 Z1906 34),(R Z2802 u120 120)⟩,⟨⟨Z328,(R Z4024 u23 23),Z328,Z328⟩,Z1064,(R u34 Z2122 34),Z3117⟩,⟨⟨Z517,Z4115,Z517,Z517⟩,(R (R Z1393 u95 95) u123 123),Z2271,Z3553⟩,⟨Z650,(R u98 (R u65 Z1694 65) 98),(R (R Z2486 u111 111) u128 128),Z3809⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3960,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 (R u1 Z833 1) 18),Z1958,Z2946⟩,⟨⟨Z351,Z4043,Z351,Z351⟩,(R u119 Z1174 119),(R u98 Z2161 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z554,Z4133,Z554,Z554⟩,(R Z1443 u96 96),(R (R Z2328 u111 111) u125 125),Z3620⟩,⟨Z669,Z1752,Z2594,Z3860⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3979,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z910 82),(R u56 Z2028 56),Z2995⟩,⟨⟨(R u1 Z421 1),Z4063,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1280,(R Z2220 u123 123),Z3341⟩,⟨⟨Z593,Z4153,Z593,Z593⟩,(R (R Z1499 u95 95) u125 125),Z2359,Z3694⟩,⟨Z713,(R u34 Z1813 34),(R u56 Z2664 56),(R Z3901 u8 8)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4005,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z999 82),Z2083,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z460,Z4098,Z460,Z460⟩,(R u82 Z1329 82),Z2252,Z3462⟩,⟨Z617,Z1545,Z2379,Z3760⟩,⟨Z751,Z1867,(R u119 Z2727 119),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3945,(R u65 Z28 65),(R u65 Z28 65)⟩,Z805,(R u34 Z1922 34),(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨Z332,(R Z4028 u23 23),Z332,Z332⟩,Z1072,(R u34 Z2131 34),(R Z3121 u123 123)⟩,⟨⟨Z536,Z4119,Z536,Z536⟩,(R u32 Z1406 32),(R (R Z2297 u47 47) u61 61),Z3589⟩,⟨Z654,(R u98 Z1730 98),Z2525,Z3827⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3965,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 (R u65 Z859 65) 82),(R (R Z1982 u47 47) u55 55),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z386,Z4048,Z386,Z386⟩,Z1242,(R u59 Z2180 59),(R Z3229 u128 128)⟩,⟨⟨Z558,Z4138,Z558,Z558⟩,(R (R Z1469 u31 31) u61 61),Z2332,Z3639⟩,⟨Z693,Z1777,(R Z2617 u55 55),Z3873⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3984,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z938 u20 20) u23 23),Z2042,Z3003⟩,⟨⟨Z429,Z4081,Z429,Z429⟩,(R u18 Z1290 18),Z2224,Z3382⟩,⟨⟨Z600,Z4159,Z600,Z600⟩,(R u32 Z1504 32),Z2364,Z3716⟩,⟨Z719,(R u98 Z1828 98),Z2693,(R Z3906 u8 8)⟩⟩,⟨⟨⟨Z276,Z4011,Z276,Z276⟩,(R u82 Z1012 82),Z2094,(R u59 Z3042 59)⟩,⟨⟨(R Z484 u2 2),Z4102,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1337,Z2256,Z3467⟩,⟨Z628,(R Z1549 u96 96),Z2446,Z3764⟩,⟨(R (R Z773 u95 95) u111 111),Z1880,(R Z2751 u125 125),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,Z812,(R u98 Z1938 98),(R u56 Z2871 56)⟩,⟨⟨Z336,(R Z4033 u23 23),Z336,Z336⟩,(R u82 Z1109 82),(R u98 Z2145 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z543,Z4124,Z543,Z543⟩,Z1424,Z2307,Z3604⟩,⟨Z659,(R u98 Z1736 98),(R u34 (R u18 Z2551 18) 34),Z3832⟩⟩,⟨⟨⟨Z141,Z3970,Z141,Z141⟩,(R u18 Z887 18),(R u119 Z1996 119),Z2965⟩,⟨⟨(R Z402 u88 88),Z4053,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1262,(R Z2192 u47 47),Z3321⟩,⟨⟨Z565,Z4142,Z565,Z565⟩,Z1479,Z2339,Z3651⟩,⟨Z700,Z1790,Z2630,Z3878⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3993,(R u65 Z225 65),(R u65 Z225 65)⟩,Z952,Z2055,Z3016⟩,⟨⟨(R u65 Z443 65),Z4085,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1303 18),Z2232,Z3427⟩,⟨⟨Z607,Z4166,Z607,Z607⟩,(R u32 Z1513 32),Z2369,Z3735⟩,⟨Z723,(R u98 Z1838 98),Z2700,(R Z3910 u8 8)⟩⟩,⟨⟨⟨Z287,Z4015,Z287,Z287⟩,(R (R Z1044 u22 22) u23 23),Z2106,(R u59 Z3075 59)⟩,⟨⟨Z492,Z4106,Z492,Z492⟩,Z1369,Z2261,Z3493⟩,⟨Z633,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2459 u47 47) u64 64),Z3774⟩,⟨Z777,Z1892,(R u56 Z2767 56),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3955,(R u1 Z101 1),(R u1 Z101 1)⟩,Z821,(R u98 Z1948 98),(R u59 Z2915 59)⟩,⟨⟨Z344,Z4038,Z344,Z344⟩,(R Z1126 u88 88),(R u98 Z2154 98),Z3220⟩,⟨⟨Z547,Z4128,Z547,Z547⟩,Z1436,(R (R Z2323 u111 111) u125 125),Z3616⟩,⟨Z665,(R u98 Z1742 98),(R u98 (R u82 Z2577 82) 98),Z3848⟩⟩,⟨⟨⟨Z176,Z3974,Z176,Z176⟩,(R u82 Z903 82),(R u56 Z2014 56),Z2989⟩,⟨⟨Z406,Z4058,Z406,Z406⟩,Z1268,Z2211,Z3328⟩,⟨⟨Z587,Z4149,Z587,Z587⟩,(R (R Z1495 u95 95) u125 125),Z2354,Z3682⟩,⟨Z706,(R u34 Z1800 34),(R u119 Z2639 119),(R Z3896 u8 8)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3997,(R u65 Z232 65),(R u65 Z232 65)⟩,Z964,Z2065,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨(R u65 Z450 65),Z4092,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1319 82),Z2241,Z3452⟩,⟨Z613,Z1533,Z2375,Z3745⟩,⟨(R (R Z747 u31 31) u47 47),Z1850,(R (R Z2721 u55 55) u61 61),(R Z3915 u8 8)⟩⟩,⟨⟨⟨Z300,(R Z4020 u23 23),Z300,Z300⟩,Z1057,Z2114,(R Z3097 u64 64)⟩,⟨⟨(R Z510 u66 66),Z4111,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1389 u95 95) u123 123),Z2267,Z3517⟩,⟨Z645,(R u34 (R u1 Z1668 1) 34),(R (R Z2482 u111 111) u128 128),Z3801⟩,⟨(R u32 Z783 32),Z1900,Z2789,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3942,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z793 32),(R u34 Z1910 34),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨Z329,(R Z4025 u23 23),Z329,Z329⟩,Z1065,(R u34 Z2125 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z519,Z4116,Z519,Z519⟩,Z1394,Z2273,Z3555⟩,⟨Z651,(R u98 (R u65 Z1695 65) 98),(R Z2487 u128 128),Z3813⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3962,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R u1 Z836 1) 18),Z1959,Z2948⟩,⟨⟨Z352,Z4044,Z352,Z352⟩,(R (R Z1176 u88 88) u95 95),Z2170,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z555,Z4134,Z555,Z555⟩,(R Z1445 u96 96),Z2329,Z3632⟩,⟨Z670,Z1764,(R u59 Z2596 59),Z3861⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3980,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z912 82),(R Z2033 u8 8),Z2997⟩,⟨⟨(R u1 Z423 1),Z4064,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1282,(R (R Z2221 u111 111) u123 123),Z3375⟩,⟨⟨Z594,Z4155,Z594,Z594⟩,Z1500,Z2361,Z3697⟩,⟨Z715,Z1824,(R Z2671 u20 20),(R Z3902 u8 8)⟩⟩,⟨⟨⟨Z244,Z4006,Z244,Z244⟩,(R u82 Z1000 82),Z2088,(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z462,Z4099,Z462,Z462⟩,(R u82 Z1331 82),Z2253,Z3463⟩,⟨Z618,Z1546,Z2380,Z3761⟩,⟨Z752,Z1868,(R u119 Z2729 119),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3947,(R u65 Z29 65),(R u65 Z29 65)⟩,Z807,(R u98 Z1932 98),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z333,(R Z4029 u23 23),Z333,Z333⟩,Z1074,(R u34 Z2132 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z539,Z4121,Z539,Z539⟩,(R u32 Z1413 32),(R (R Z2299 u47 47) u61 61),Z3591⟩,⟨Z656,(R u98 Z1731 98),Z2537,Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3967,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R u65 Z862 65) 82),(R (R Z1983 u47 47) u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z392,Z4049,Z392,Z392⟩,Z1247,(R u59 Z2184 59),Z3317⟩,⟨⟨Z559,Z4139,Z559,Z559⟩,(R (R Z1470 u31 31) u61 61),Z2333,Z3641⟩,⟨Z694,Z1780,(R u119 Z2621 119),Z3874⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3986,(R u1 Z207 1),(R u1 Z207 1)⟩,Z948,Z2044,Z3004⟩,⟨⟨(R u65 Z434 65),Z4082,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1297 18),Z2228,Z3405⟩,⟨⟨Z601,Z4160,Z601,Z601⟩,Z1506,Z2365,Z3719⟩,⟨Z720,(R u98 Z1829 98),(R Z2694 u120 120),(R Z3907 u8 8)⟩⟩,⟨⟨⟨Z277,Z4012,Z277,Z277⟩,(R Z1021 u88 88),Z2096,Z3071⟩,⟨⟨Z486,Z4103,Z486,Z486⟩,Z1341,Z2257,Z3488⟩,⟨Z630,(R Z1550 u96 96),Z2448,Z3765⟩,⟨(R (R Z774 u95 95) u111 111),Z1882,Z2753,Z3927⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3951,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z814,(R u98 Z1942 98),(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨Z340,Z4034,Z340,Z340⟩,(R u82 Z1119 82),(R u98 Z2148 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z544,Z4125,Z544,Z544⟩,Z1428,Z2309,Z3613⟩,⟨Z660,(R u98 Z1737 98),(R u34 (R u18 Z2557 18) 34),Z3841⟩⟩,⟨⟨⟨Z172,Z3971,Z172,Z172⟩,(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R Z2006 u111 111),Z2972⟩,⟨⟨(R Z403 u88 88),Z4054,(R Z403 u88 88),(R Z403 u88 88)⟩,Z1264,Z2198,Z3323⟩,⟨⟨Z568,Z4144,Z568,Z568⟩,Z1481,Z2341,Z3653⟩,⟨Z701,Z1792,(R u119 Z2632 119),Z3879⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3994,(R u65 Z226 65),(R u65 Z226 65)⟩,Z960,(R Z2058 u120 120),Z3017⟩,⟨⟨(R u65 Z446 65),Z4086,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1306 18),Z2235,Z3434⟩,⟨⟨Z610,Z4167,Z610,Z610⟩,(R u32 Z1516 32),Z2370,Z3738⟩,⟨Z724,(R u98 Z1839 98),Z2706,(R Z3911 u8 8)⟩⟩,⟨⟨⟨Z288,Z4016,Z288,Z288⟩,(R (R Z1046 u22 22) u23 23),Z2109,(R u59 Z3079 59)⟩,⟨⟨Z497,Z4107,Z497,Z497⟩,Z1370,Z2262,Z3495⟩,⟨Z634,Z1659,(R (R Z2460 u47 47) u64 64),Z3784⟩,⟨Z778,Z1893,(R Z2778 u22 22),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3956,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z824 u96 96),(R u98 Z1949 98),(R u59 Z2926 59)⟩,⟨⟨Z346,Z4039,Z346,Z346⟩,Z1167,(R u98 Z2157 98),Z3221⟩,⟨⟨Z548,Z4130,Z548,Z548⟩,Z1440,(R Z2324 u111 111),Z3617⟩,⟨Z666,(R u98 (R Z1745 u66 66) 98),(R u98 (R u82 Z2583 82) 98),Z3849⟩⟩,⟨⟨⟨Z184,Z3975,Z184,Z184⟩,(R u82 Z906 82),Z2016,Z2990⟩,⟨⟨(R u1 Z408 1),Z4059,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1273,(R (R Z2217 u111 111) u123 123),Z3335⟩,⟨⟨Z588,Z4150,Z588,Z588⟩,(R (R Z1496 u95 95) u125 125),Z2356,Z3684⟩,⟨Z707,(R u34 Z1801 34),(R Z2644 u123 123),(R Z3897 u8 8)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3998,(R u65 Z233 65),(R u65 Z233 65)⟩,Z966,Z2070,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R u65 Z452 65),Z4093,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1323 82),Z2242,Z3456⟩,⟨Z614,Z1534,Z2376,Z3756⟩,⟨(R (R Z748 u31 31) u47 47),Z1852,(R (R Z2722 u55 55) u61 61),(R Z3916 u8 8)⟩⟩,⟨⟨⟨Z315,(R Z4021 u23 23),Z315,Z315⟩,Z1058,Z2115,Z3111⟩,⟨⟨(R Z511 u66 66),Z4112,(R Z511 u66 66),(R Z511 u66 66)⟩,(R (R Z1390 u95 95) u123 123),Z2268,Z3521⟩,⟨Z646,(R u34 (R u1 Z1669 1) 34),(R Z2483 u111 111),Z3803⟩,⟨Z784,Z1901,Z2799,Z3937⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
