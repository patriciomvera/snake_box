import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 11677769774) (lf 155655) (lf 155655)) (lf 35737416622121) (lf 120410953375891) (lf 139104664527069)) (node (node (lf 6420178585566483398790) (lf 16644751480) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12282290327) (lf 16980353237) (lf 3408183)) (node (lf 990878240020267148) (lf 139100905971869) (lf 109412288176132714901618730) (lf 3539313)) (node (lf 11879653543) (lf 129206375243915) (lf 134706483716275) (lf 131951596797976))) (node (node (node (lf 13355786375) (lf 131953610063926) (lf 13355786375) (lf 13355786375)) (lf 1466419) (lf 14430134471) (lf 974959)) (node (node (lf 12013756563) (lf 136355146301546) (lf 12013756563) (lf 12013756563)) (lf 106115288703129) (lf 106994141352965631956762658) (lf 3408193)) (node (lf 2080612369) (lf 12953559217) (lf 110016824881924623227781164) (lf 3219847)) (node (lf 90068884532266470469812234) (lf 14027432077) (lf 136905641320661) (lf 126454307012636))) (node (node (node (lf 5033287691) (lf 113262583201856) (lf 5033287691) (lf 5033287691)) (lf 8929043885775664726162) (lf 16711852185) (lf 3350935)) (node (lf 118209782145171) (lf 11585104750433446281258) (lf 108203214782563847118569510) (lf 3391835)) (node (lf 1859747) (lf 12027628456416746422278) (lf 7584211023) (lf 86871082516496)) (node (lf 12684992683) (lf 114363102478478) (lf 7986896951) (lf 10604027934))) (node (node (node (lf 43433863553039) (lf 16643981379) (lf 43433863553039) (lf 43433863553039)) (lf 31339772796951) (lf 990912328639266970) (lf 3227941)) (node (lf 50031738707979) (lf 68723839311931) (lf 108807751488355205353373736) (lf 3342697)) (node (lf 96218610196615) (lf 1646791) (lf 132507057856721) (lf 138548129792016)) (node (lf 11142328842871013425166) (lf 14027432081) (lf 8389615707) (lf 1753123)))) (node (node (node (node (lf 1138823) (lf 133052584837166) (lf 1138823) (lf 1138823)) (lf 62126769446959) (lf 1089988771796639890) (lf 139104597410012)) (node (node (lf 936828446616682632) (lf 131956025983066) (lf 936828446616682632) (lf 936828446616682632)) (lf 66524279136309) (lf 16980353181) (lf 3522871)) (node (lf 990895282651824268) (lf 1581239) (lf 129758144512170) (lf 3473779)) (node (lf 12416589993) (lf 129207314768011) (lf 134156727894194) (lf 86871887822876))) (node (node (node (lf 11208417415) (lf 105565599039546) (lf 11208417415) (lf 11208417415)) (lf 63225878470707) (lf 118211594469526) (lf 8658067577)) (node (node (lf 99516339658901) (lf 138554572243056) (lf 99516339658901) (lf 99516339658901)) (lf 136902151184537) (lf 133056343859362) (lf 3547567)) (node (lf 4362330129) (lf 581699) (lf 139104127639757) (lf 3441021)) (node (lf 129205167055019) (lf 1695823) (lf 134706483601589) (lf 136349911810076))) (node (node (node (lf 13624254603) (lf 128655746220096) (lf 13624254603) (lf 13624254603)) (lf 4094074931) (lf 16711753881) (lf 3514795)) (node (lf 10330428896601853558792) (lf 12685107379) (lf 127558852821190) (lf 3539291)) (node (lf 1482915) (lf 127008023060679) (lf 7449960495) (lf 100065222246416)) (node (lf 15906250925) (lf 62127843434513) (lf 66528440295481) (lf 133051511095326))) (node (node (node (lf 43433863536647) (lf 126457662455886) (lf 43433863536647) (lf 43433863536647)) (lf 30239992635415) (lf 1810525) (lf 3211559)) (node (lf 120407060603027) (lf 68723839311925) (lf 136904835915977) (lf 3457387)) (node (lf 127005875364007) (lf 15638077641) (lf 132506990739664) (lf 10939990040)) (node (lf 97318524510351) (lf 16174948497) (lf 8255332411) (lf 15704809578)))) (node (node (node (node (lf 1335435) (lf 105565330604086) (lf 1335435) (lf 1335435)) (lf 132503030849681) (lf 1745107) (lf 1139544861982818492)) (node (node (lf 936845489248239752) (lf 15704342629) (lf 936845489248239752) (lf 936845489248239752)) (lf 66524279136297) (lf 6376087631) (lf 3440955)) (node (lf 2080563215) (lf 1532079) (lf 1941613) (lf 3252619)) (node (lf 15637881001) (lf 1679437) (lf 68727597867123) (lf 100066027552796))) (node (node (node (lf 40134926082057) (lf 119859250413626) (lf 40134926082057) (lf 40134926082057)) (lf 133602945179827) (lf 1761481) (lf 8658034753)) (node (lf 30238650343447) (lf 1531963) (lf 893029) (lf 3342663)) (node (lf 4362280977) (lf 11953940565911115726914) (lf 139104396091565) (lf 3383707)) (node (lf 8633859947400709554314) (lf 100949364644900102929465414) (lf 1135043461982863572) (lf 95668115193886))) (node (node (node (lf 11476885643) (lf 138551351017536) (lf 11476885643) (lf 11476885643)) (lf 12416622771) (lf 52232909840411) (lf 3522841)) (node (lf 32437673631771) (lf 103916399648923) (lf 127008761233574) (lf 3309923)) (node (lf 98967590600866) (lf 118211393151111) (lf 1974385) (lf 113259361976336)) (node (lf 1433647) (lf 132505178595533) (lf 13872528070710259515448) (lf 11678277678))) (node (node (node (lf 113809185431687) (lf 136353267253326) (lf 113809185431687) (lf 113809185431687)) (lf 11437512781245968695334) (lf 14832853197) (lf 3408175)) (node (lf 120407194820755) (lf 106115557187741) (lf 1117024664621465800) (lf 3309933)) (node (lf 8486322021408760414342) (lf 1663051) (lf 1085497268139327664) (lf 105563317338136)) (node (lf 11745452199) (lf 63228026183699) (lf 2072701) (lf 16912769148)))) (node (node (node (node (lf 4764852231) (lf 119858981978166) (lf 4764852231) (lf 4764852231)) (lf 132504104607913) (lf 2007253) (lf 1056863)) (node (node (lf 10403094675) (lf 136354877866086) (lf 10403094675) (lf 10403094675)) (lf 66524816023577) (lf 1802448) (lf 3277117)) (node (lf 10551960965571011592206) (lf 1433759) (lf 59930564993069) (lf 3449251)) (node (lf 32438747504683) (lf 15906480331) (lf 68727597867093) (lf 113260167282716))) (node (node (node (lf 900812294652502150) (lf 133053390143546) (lf 900812294652502150) (lf 900812294652502150)) (lf 133602945163411) (lf 14430052505) (lf 3195139)) (node (lf 118208171548823) (lf 33539064422427) (lf 57731273252903) (lf 3457359)) (node (lf 811043) (lf 14228750536) (lf 1135037413930401964) (lf 3506559)) (node (lf 4094009387) (lf 114912858300615) (lf 8121147507) (lf 10603749406))) (node (node (node (lf 918828892453707914) (lf 827459) (lf 918828892453707914) (lf 918828892453707914)) (lf 16443220149) (lf 121510733439179) (lf 3490079)) (node (lf 50031738724379) (lf 1548349) (lf 66527500754985) (lf 3424615)) (node (lf 30239724199943) (lf 1035941177416278150) (lf 111225898279995991999184976) (lf 128652524994576)) (node (lf 61026049810471) (lf 16174948559) (lf 16712016057) (lf 12886237248))) (node (node (node (lf 96217938911367) (lf 15436791910) (lf 96217938911367) (lf 96217938911367)) (lf 12416639155) (lf 121510733455517) (lf 3522863)) (node (lf 6862900449933387776138) (lf 139101174472885) (lf 1925227) (lf 3408241)) (node (lf 3825541159) (lf 129206509478091) (lf 111830139851395719213367346) (lf 119856968712216)) (node (lf 1450033) (lf 118211795902611) (lf 114852675792889672658419804) (lf 11677491246))))) (node (node (node (node (node (lf 548875) (lf 126455514972206) (lf 548875) (lf 548875)) (lf 26941189333009) (lf 133605092909203) (lf 139104664527037)) (node (node (lf 7600842263877932630150) (lf 16913186940) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 828762948696850582) (lf 14832803997) (lf 3424567)) (node (lf 990895282651873428) (lf 139100905906333) (lf 130307900334283) (lf 3359091)) (node (lf 12416524455) (lf 129207314800843) (lf 134706483585203) (lf 133051108442136))) (node (node (node (lf 10134610055) (lf 133053121708086) (lf 10134610055) (lf 10134610055)) (lf 32439284441139) (lf 14430134423) (lf 974943)) (node (node (lf 14161240211) (lf 138554169589866) (lf 14161240211) (lf 14161240211)) (lf 136902151184565) (lf 106994141370980030466244642) (lf 3440961)) (node (lf 4362330141) (lf 12953526449) (lf 139104396091627) (lf 3375485)) (node (lf 129204361732267) (lf 15906611405) (lf 136905641320629) (lf 128653330300956))) (node (node (node (lf 5033385995) (lf 14362869824) (lf 5033385995) (lf 5033385995)) (lf 8929061900174174208146) (lf 2040009) (lf 3416479)) (node (lf 118208171532423) (lf 11585104750433446281242) (lf 108203214782563297027211302) (lf 3440987)) (node (lf 10773348927599370633250) (lf 12027736542807803314182) (lf 7584210991) (lf 9663963152)) (node (lf 11611234445) (lf 114363102445710) (lf 7986798647) (lf 126454441230366))) (node (node (node (lf 25840603750411) (lf 16912449603) (lf 25840603750411) (lf 25840603750411)) (lf 65424767508531) (lf 120960977617050) (lf 3260709)) (node (lf 102815008792731) (lf 68723570860085) (lf 136905372803303) (lf 3359083)) (node (lf 127005338443943) (lf 15638012103) (lf 132507057856689) (lf 85772107743256)) (node (lf 11142328842320922066958) (lf 132505178579089) (lf 8389615675) (lf 1753251)))) (node (node (node (node (lf 1204359) (lf 136351119769646) (lf 1204359) (lf 1204359)) (lf 62125695688721) (lf 1089990970819895442) (lf 139104597409980)) (node (node (lf 7674638247921714299016) (lf 133055537627226) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737953558553) (lf 139103053717661) (lf 3211577)) (node (lf 1302559) (lf 1581231) (lf 129758144315562) (lf 3506547)) (node (lf 11879653513) (lf 981897982156300426) (lf 134156727763122) (lf 10469269532))) (node (node (node (lf 13355901063) (lf 12482797626) (lf 13355901063) (lf 13355901063)) (lf 92484965266054652776169490) (lf 1761493) (lf 8658067569)) (node (node (lf 954862087250813074) (lf 136355683172466) (lf 954862087250813074) (lf 954862087250813074)) (lf 7084382990303170461848) (lf 133056612294818) (lf 3293509)) (node (lf 1946361873) (lf 614467) (lf 139104127639725) (lf 3473789)) (node (lf 129204361715851) (lf 52232104534031) (lf 139104933028053) (lf 138548935098396))) (node (node (node (lf 10403045515) (lf 131954281152576) (lf 10403045515) (lf 10403045515)) (lf 4094107701) (lf 1117010369560772760) (lf 3547567)) (node (lf 12416393365) (lf 12685107371) (lf 127558852821158) (lf 3318163)) (node (lf 1417385) (lf 118210990497927) (lf 7449927759) (lf 102264245534736)) (node (lf 12684992653) (lf 62127843418129) (lf 70926621122617) (lf 136350046027806))) (node (node (node (lf 43433863667727) (lf 128656685744206) (lf 43433863667727) (lf 43433863667727)) (lf 65424633258023) (lf 68725718605909) (lf 3326247)) (node (lf 102814874558603) (lf 68723839311917) (lf 136904835915945) (lf 3539307)) (node (lf 127005338427527) (lf 1908937) (lf 132506990739632) (lf 95667712540696)) (node (lf 11879702695) (lf 8855378520966094717072) (lf 8255266907) (lf 16107462768)))) (node (node (node (node (lf 1335443) (lf 12214362166) (lf 1335443) (lf 1335443)) (lf 106114751766673) (lf 14832804051) (lf 1056891)) (node (node (lf 1812127763) (lf 128658296356966) (lf 1812127763) (lf 1812127763)) (lf 66524279136281) (lf 6376087583) (lf 3473723)) (node (lf 17044242358287) (lf 1532063) (lf 68727060930667) (lf 3375481)) (node (lf 15637749897) (lf 7315497035) (lf 66528306159669) (lf 102265050841116))) (node (node (node (lf 110512261177481) (lf 126456320278586) (lf 110512261177481) (lf 110512261177481)) (lf 133603213615283) (lf 2040023) (lf 8657969217)) (node (lf 30238247673863) (lf 33539064487979) (lf 958565) (lf 3342667)) (node (lf 319523) (lf 1679561) (lf 132507057627309) (lf 3408255)) (node (lf 8633913990596238000266) (lf 100949364644900102929465358) (lf 1135043461982863540) (lf 100066161770526))) (node (node (node (lf 13624369291) (lf 13825065027) (lf 13624369291) (lf 13624369291)) (lf 12685058227) (lf 104576584825608357357961242) (lf 3408159)) (node (lf 50029859676187) (lf 12550824107) (lf 1908841) (lf 3342691)) (node (lf 1368103) (lf 127007486173319) (lf 62129856913457) (lf 14362476560)) (node (lf 26941189349415) (lf 114912858316945) (lf 13872528070710259417144) (lf 12214255651))) (node (node (node (lf 113810124972175) (lf 138552290541646) (lf 113810124972175) (lf 113810124972175)) (lf 11437512781245968695318) (lf 16980353243) (lf 3440943)) (node (lf 120407194820747) (lf 139101174472891) (lf 1080992019110232232) (lf 3342701)) (node (lf 8486322024707295297670) (lf 58829979639883) (lf 1990771) (lf 10201096216)) (node (lf 11745452175) (lf 12470404363979179180050) (lf 70926889558077) (lf 100067235512366)))) (node (node (node (node (lf 4764917767) (lf 12214640694) (lf 4764917767) (lf 4764917767)) (lf 132504104607889) (lf 1745045) (lf 1007735)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 66524279021593) (lf 1859683) (lf 3309885)) (node (lf 10671579279) (lf 864793395251757214) (lf 68727060930637) (lf 3473785)) (node (lf 58827026571307) (lf 13758980237) (lf 68727597867061) (lf 14362574876))) (node (node (node (lf 900812294652559497) (lf 136351925076026) (lf 900812294652559497) (lf 900812294652559497)) (lf 133603213598867) (lf 16711868569) (lf 3285391)) (node (lf 118207768879239) (lf 67624059232299) (lf 65427854876743) (lf 3490127)) (node (lf 1368227) (lf 1630279) (lf 1135039063399170220) (lf 3539327)) (node (lf 4094042157) (lf 113813078204559) (lf 8121147495) (lf 113260301500446))) (node (node (node (lf 1171471) (lf 15435874371) (lf 1171471) (lf 1171471)) (lf 16443154581) (lf 121510733439131) (lf 3522847)) (node (lf 32437673615379) (lf 35738222026805) (lf 57731273269289) (lf 3457383)) (node (lf 56628540203047) (lf 1035945575462789254) (lf 111225898279995991999184944) (lf 131951059927056)) (node (lf 61026049810447) (lf 14027448465) (lf 136905574121656) (lf 548899))) (node (node (node (lf 113810124955783) (lf 15705227370) (lf 113810124955783) (lf 113810124955783)) (lf 12416639127) (lf 139103053766861) (lf 3162419)) (node (lf 8043618171440365453450) (lf 106115557073053) (lf 109412288176133265261609034) (lf 3441009)) (node (lf 3825606697) (lf 113813212455051) (lf 111830139851395719213236274) (lf 10201374744)) (node (lf 35737416622125) (lf 133605361361107) (lf 114852675792889672658419772) (lf 113261375242286))))) (node (node (node (node (node (lf 548883) (lf 128654538260526) (lf 548883) (lf 548883)) (lf 62125695688745) (lf 133605361344659) (lf 139104664395965)) (node (node (lf 3288473615) (lf 126458467762266) (lf 3288473615) (lf 3288473615)) (lf 1515577) (lf 16980353229) (lf 3473719)) (node (lf 990895282651873420) (lf 7084401006900703232156) (lf 130307900137643) (lf 3391859)) (node (lf 11342766217) (lf 120410416439435) (lf 133605898215603) (lf 136349643374616))) (node (node (node (lf 11208351879) (lf 136351656640566) (lf 11208351879) (lf 11208351879)) (lf 63225878454323) (lf 14430036119) (lf 909407)) (node (node (lf 14161436819) (lf 133057014022256) (lf 14161436819) (lf 14161436819)) (lf 106115288604825) (lf 133606435250403) (lf 3473729)) (node (lf 2080579601) (lf 106115557171377) (lf 132507057873101) (lf 3391869)) (node (lf 129205167038635) (lf 14832738445) (lf 139104664576213) (lf 131951865233436))) (node (node (node (lf 9597722763) (lf 119859653066816) (lf 9597722763) (lf 9597722763)) (lf 1482805) (lf 1646745) (lf 3449251)) (node (lf 118209782210711) (lf 11585104750433446215706) (lf 128108608643271) (lf 3473755)) (node (lf 1384611) (lf 118211393167559) (lf 7449960551) (lf 10939924496)) (node (lf 15906218155) (lf 113813011087502) (lf 2039929) (lf 128653464518686))) (node (node (node (lf 43433863536651) (lf 14362984526) (lf 43433863536651) (lf 43433863536651)) (lf 31339772698647) (lf 120960977551514) (lf 3309861)) (node (lf 120407194837147) (lf 68723570860077) (lf 132506789404873) (lf 3391851)) (node (lf 127005875314855) (lf 13490512009) (lf 132507057660081) (lf 86871619387416)) (node (lf 97318524510375) (lf 16174948553) (lf 8255332459) (lf 14631067738)))) (node (node (node (node (lf 1335431) (lf 138550143057966) (lf 1335431) (lf 1335431)) (lf 62126769446929) (lf 6241820755) (lf 139104597278908)) (node (node (lf 936845489248256140) (lf 136354072559706) (lf 936845489248256140) (lf 936845489248256140)) (lf 66524816023607) (lf 139103053652125) (lf 3359035)) (node (lf 2080595991) (lf 1581215) (lf 1062978719843958954) (lf 3539315)) (node (lf 15637815465) (lf 1053955576194228362) (lf 133605831098546) (lf 10940022812))) (node (node (node (lf 13356032135) (lf 113262180548666) (lf 13356032135) (lf 13356032135)) (lf 92487031301390908245950482) (lf 16711868629) (lf 8658067521)) (node (node (lf 1237015) (lf 138554706460786) (lf 1237015) (lf 1237015)) (lf 9150418326558640242840) (lf 827491) (lf 3342661)) (node (lf 4362313753) (lf 680003) (lf 130307900154029) (lf 3539325)) (node (lf 129205167022219) (lf 61028197556239) (lf 139104933028021) (lf 10603487262))) (node (node (node (lf 11476787339) (lf 133053792796736) (lf 11476787339) (lf 11476787339)) (lf 7852204085) (lf 1794139) (lf 3383707)) (node (lf 828746454143238280) (lf 12685107355) (lf 1044962122311188646) (lf 3514795)) (node (lf 1482921) (lf 127007083520135) (lf 7449927727) (lf 105562780467216)) (node (lf 15906349229) (lf 62127843385361) (lf 13872528070710259515496) (lf 138549069316126))) (node (node (node (lf 113809185431691) (lf 131955220676686) (lf 113809185431691) (lf 113809185431691)) (lf 65424633258007) (lf 68725718605853) (lf 3162411)) (node (lf 120407060603019) (lf 68723839311901) (lf 136905372803241) (lf 3178861)) (node (lf 127005875298439) (lf 1646729) (lf 132506990543024) (lf 100065759117336)) (node (lf 97318524477583) (lf 1728595) (lf 8255266875) (lf 16241680498)))) (node (node (node (node (lf 89070240874630) (lf 113261912113206) (lf 89070240874630) (lf 89070240874630)) (lf 132504104607917) (lf 16443416787) (lf 1056887)) (node (node (lf 3422740499) (lf 131956831289446) (lf 3422740499) (lf 3422740499)) (lf 66524816023605) (lf 6375989279) (lf 3506491)) (node (lf 52228882915343) (lf 1499311) (lf 62129722712109) (lf 3408249)) (node (lf 8560118009301034123400) (lf 14027432139) (lf 68727329415221) (lf 105563585773596))) (node (node (node (lf 110512261243017) (lf 128655343566906) (lf 110512261243017) (lf 110512261243017)) (lf 133602810945683) (lf 1761433) (lf 3162371)) (node (lf 30238650327059) (lf 33539064487963) (lf 1892455) (lf 3359055)) (node (lf 352291) (lf 1745097) (lf 139104127393965) (lf 3441023)) (node (lf 1417261) (lf 100949364644900102929432590) (lf 1117027414004367540) (lf 102265185058846))) (node (node (node (lf 13624500363) (lf 1753155) (lf 13624500363) (lf 13624500363)) (lf 16443154611) (lf 104576584825608357357895706) (lf 3440927)) (node (lf 32437539397651) (lf 12550824091) (lf 66528037642343) (lf 3359079)) (node (lf 30239724216359) (lf 127008023044231) (lf 62129722695729) (lf 119856431841296)) (node (lf 61026184060967) (lf 14027448521) (lf 16712114409) (lf 12215148598))) (node (node (node (lf 113811198713999) (lf 14631485530) (lf 113811198713999) (lf 113811198713999)) (lf 11437512781245968597014) (lf 14832853149) (lf 3457327)) (node (lf 120409073901723) (lf 139100906021021) (lf 1117020816129196200) (lf 3285391)) (node (lf 1384489) (lf 99739700883462732043010058) (lf 64329148424243) (lf 113259898847256)) (node (lf 11745419407) (lf 120410953392339) (lf 68727329366077) (lf 102266258800686)))) (node (node (node (node (lf 9597689991) (lf 126456051843126) (lf 9597689991) (lf 9597689991)) (lf 7084346957107568115856) (lf 16443482325) (lf 1007727)) (node (node (lf 12013723795) (lf 131957099724906) (lf 12013723795) (lf 12013723795)) (lf 94298575369917379513745432) (lf 63229100089443) (lf 3350935)) (node (lf 87421510402190) (lf 1581121) (lf 68727060930605) (lf 3539321)) (node (lf 32438747488267) (lf 14832771277) (lf 112434676557187076642734132) (lf 119857237147676))) (node (node (node (lf 1812062219) (lf 138550948364346) (lf 1812062219) (lf 1812062219)) (lf 6863008549520194945170) (lf 2040021) (lf 3293443)) (node (lf 118209782161559) (lf 32439015923739) (lf 108203214782563847118798918) (lf 3342675)) (node (lf 1400995) (lf 56630151028807) (lf 7584211051) (lf 83572547584016)) (node (lf 7315365933) (lf 114363102478534) (lf 8121147447) (lf 14362591262))) (node (node (node (lf 25840603766799) (lf 15704342595) (lf 25840603766799) (lf 25840603766799)) (lf 1499191) (lf 120410684874907) (lf 3178789)) (node (lf 32437673615371) (lf 35738222026797) (lf 66528037642313) (lf 3506535)) (node (lf 88858040197222780681601030) (lf 7047028807) (lf 111225898279995991998988336) (lf 133050571571216)) (node (lf 11142328842871013457958) (lf 132505178595473) (lf 8389615731) (lf 1335363))) (node (node (node (lf 113811198697607) (lf 16107880560) (lf 113811198697607) (lf 113811198697607)) (lf 12282388647) (lf 121510733389981) (lf 3277107)) (node (lf 1286173) (lf 139101174472877) (lf 109412288176133265261609002) (lf 3457393)) (node (lf 7046832169) (lf 129207314784459) (lf 111830139851395168316571698) (lf 126454038577176)) (node (lf 26941189365777) (lf 120410819158163) (lf 114852675792889672658288700) (lf 14362722350))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131953073193006) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35737416622097) (lf 981902380739747986) (lf 139104127525053)) (node (node (lf 5435957263) (lf 128657491050586) (lf 5435957263) (lf 5435957263)) (lf 31339772813337) (lf 14832738461) (lf 3506487)) (node (lf 8117414155484147122316) (lf 1581243) (lf 129758144512202) (lf 3424627)) (node (lf 15637749927) (lf 129206509461643) (lf 134156727894226) (lf 138548666662936))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (lf 32439284424723) (lf 118211661586583) (lf 14093889000144529899614)) (node (node (lf 10182981059645553156114) (lf 136355548954736) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 136902151184553) (lf 128658297348258) (lf 3522881)) (node (lf 4362330137) (lf 106115490054320) (lf 132507057873069) (lf 3416479)) (node (lf 129204227498123) (lf 8707854109071898132620) (lf 139104664576181) (lf 133051376877596))) (node (node (node (lf 10403029131) (lf 126456722931776) (lf 10403029131) (lf 10403029131)) (lf 3825639475) (lf 2039961) (lf 3482023)) (node (lf 118209782145159) (lf 11585104749883086422042) (lf 128108608413863) (lf 3490139)) (node (lf 1417379) (lf 127007486189767) (lf 7449960527) (lf 95667175669776)) (node (lf 12685025453) (lf 1712209) (lf 66528440393785) (lf 131951999451166))) (node (node (node (lf 25840603750407) (lf 119860592590926) (lf 25840603750407) (lf 25840603750407)) (lf 65424767508519) (lf 120410617757850) (lf 3326245)) (node (lf 102814874558611) (lf 68723570860061) (lf 132506789404841) (lf 3441003)) (node (lf 127004935774343) (lf 1712329) (lf 132506789224625) (lf 10200834072)) (node (lf 11879702699) (lf 14027399313) (lf 8255332443) (lf 15436374118)))) (node (node (node (node (lf 1204363) (lf 102266795671606) (lf 1204363) (lf 1204363)) (lf 132504104607919) (lf 7852433491) (lf 139104060407996)) (node (node (lf 936845489248256136) (lf 138553095848026) (lf 936845489248256136) (lf 936845489248256136)) (lf 31339772715033) (lf 9298154428528259072156) (lf 3391803)) (node (lf 2080595983) (lf 1532087) (lf 129207784521898) (lf 3342709)) (node (lf 12416524425) (lf 1053962173263995018) (lf 2007157) (lf 95667980976156))) (node (node (node (lf 7305658333200028598407) (lf 14362820666) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 92487031319405306755432466) (lf 14430150809) (lf 8658034801)) (node (node (lf 30238247673875) (lf 138555109113976) (lf 30238247673875) (lf 30238247673875)) (lf 9150449853405299277976) (lf 860261) (lf 3211591)) (node (lf 4362313745) (lf 811075) (lf 139104396091597) (lf 3359103)) (node (lf 6862972516324592599178) (lf 52232104501263) (lf 139104664330421) (lf 10940039198))) (node (node (node (lf 13624270987) (lf 136352327729216) (lf 13624270987) (lf 13624270987)) (lf 7852236853) (lf 52232909905947) (lf 3227925)) (node (lf 1269787) (lf 103916399648939) (lf 127558852591782) (lf 3162467)) (node (lf 1482925) (lf 127008023109831) (lf 7449731119) (lf 9664225296)) (node (lf 15906218125) (lf 14027448525) (lf 113643749955258445950943288) (lf 11677319203))) (node (node (node (lf 87420906365063) (lf 133054732320846) (lf 87420906365063) (lf 87420906365063)) (lf 65424633159703) (lf 14832853205) (lf 3359023)) (node (lf 120409073885339) (lf 95509714830349899516968988) (lf 132506789159081) (lf 3244397)) (node (lf 6715398561535624495238) (lf 15638012041) (lf 132506722107568) (lf 102264782405656)) (node (lf 11879702671) (lf 63228026200147) (lf 8255135803) (lf 16644333688)))) (node (node (node (node (lf 1543626759) (lf 14362787894) (lf 1543626759) (lf 1543626759)) (lf 106114751733905) (lf 1810645) (lf 1056879)) (node (node (lf 3422773267) (lf 133056342933606) (lf 3422773267) (lf 3422773267)) (lf 66524279119897) (lf 1810641) (lf 3522875)) (node (lf 52228882882575) (lf 1499295) (lf 68726792478765) (lf 3424633)) (node (lf 1400875) (lf 14832738507) (lf 64329148440629) (lf 10469531676))) (node (node (node (lf 900803498022609030) (lf 131953878499386) (lf 900803498022609030) (lf 900803498022609030)) (lf 133603213631667) (lf 16711868617) (lf 3187075)) (node (lf 30238650327047) (lf 67624059232307) (lf 57731273482279) (lf 3408207)) (node (lf 417827) (lf 1745101) (lf 1080994218401956012) (lf 3473791)) (node (lf 3288703019) (lf 100949364644899552838074382) (lf 1135043461982617780) (lf 105563719991326))) (node (node (node (lf 918828891648401546) (lf 14630469699) (lf 918828891648401546) (lf 918828891648401546)) (lf 16443187381) (lf 104576584825607806998102042) (lf 3473695)) (node (lf 32437539397643) (lf 846779546229620890) (lf 66527500755017) (lf 3408231)) (node (lf 56628540153895) (lf 963883583378350214) (lf 70926083956785) (lf 126453501706256)) (node (lf 25841409253391) (lf 132505178595529) (lf 136905641238713) (lf 12483584058))) (node (node (node (lf 113810124955787) (lf 1753189) (lf 113810124955787) (lf 113810124955787)) (lf 11437512780695877238806) (lf 139103053766869) (lf 3506479)) (node (lf 120409073868939) (lf 106115557138589) (lf 1117024664621220008) (lf 3375473)) (node (lf 3288670247) (lf 120410416455883) (lf 111830139851395719213367378) (lf 14362542104)) (node (lf 792729753094504590) (lf 133605092925651) (lf 68726792364093) (lf 105564793733166)))) (node (node (node (node (lf 11208302727) (lf 128655075131446) (lf 11208302727) (lf 11208302727)) (lf 8855234388183685070992) (lf 16443416725) (lf 1007711)) (node (node (lf 14161207443) (lf 133056611369066) (lf 14161207443) (lf 14161207443)) (lf 136901614297257) (lf 106993846205060452603936802) (lf 3375425)) (node (lf 2080612377) (lf 11806492703664571351088) (lf 110016382146554406048989228) (lf 3187075)) (node (lf 58827831894059) (lf 15906513101) (lf 139104933028083) (lf 10469810204))) (node (node (node (lf 2885804043) (lf 12885450816) (lf 2885804043) (lf 2885804043)) (lf 8929061901273753084066) (lf 1745049) (lf 3326211)) (node (lf 118208171532435) (lf 67623924949035) (lf 108203214782563847118798886) (lf 3359067)) (node (lf 1466531) (lf 56630151012359) (lf 7584211047) (lf 85771570872336)) (node (lf 11879686315) (lf 936862535504150670) (lf 7986896999) (lf 119857371365406))) (node (node (node (lf 43432789811215) (lf 16107044931) (lf 43432789811215) (lf 43432789811215)) (lf 31339772796967) (lf 120960977617098) (lf 3195173)) (node (lf 50031738740763) (lf 35738222026781) (lf 66528037642281) (lf 3539303)) (node (lf 88859811120682653817520134) (lf 14027399367) (lf 111225898279995991730552880) (lf 136349106503696)) (node (lf 11142328842871013457934) (lf 16174948557) (lf 8389615723) (lf 13825761358))) (node (node (node (lf 113811198828687) (lf 16242098290) (lf 113811198828687) (lf 113811198828687)) (lf 12282388631) (lf 139103053766813) (lf 3359031)) (node (lf 103914386186389) (lf 139101174472861) (lf 109412288176133265261412394) (lf 3482023)) (node (lf 7046897705) (lf 120410282221707) (lf 134706483716307) (lf 128653061865496)) (node (lf 62125695688749) (lf 133605361377491) (lf 114852675792889672121417788) (lf 119858445107246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c6105820d0fed 0x22c43a382090e99 0x14fc2a088689163 0x22d61b383389167) (w 0x157a45bc5bb0979 0x150c40148b99162 0x153440348bb912a 0x1b5245dc8bb0a7e)) (q (w 0x1c6433948bd8e62 0x2306398869e917f 0x1d41e9c3d30781 0x1a9e32586a69187) (w 0x1a8c462c7190e2d 0x1c5c38c86fa918f 0x232e25284c89193 0x19ba21cc4390671))) (q (q (w 0x16ec2e648cd8e62 0x1cbc31348cf89aa 0x1c5c2e848d18c9a 0x1cc439748d38c8a) (w 0x235e45e871291ab 0x14fc26a88cf097a 0x1cc434648d98b76 0x236e32386da8d1b)) (q (w 0x189c46ac8d50e25 0x16ec467853f11bb 0x2306460866e91bf 0x13da470c38308bd) (w 0xe5445a48e3830e 0x1bda472c3c3116b 0x192c32d48e78e62 0x23ae0ad81dc91d3)))) (q (q (q (w 0x1bda476c57f0a0d 0x1ce431348ef919a 0x189c325873a8e73 0x17b4418465b8cb6) (w 0x16f440b48f18bd6 0x23941e248f39102 0x16ec2de881c91cb 0x20942e1889891eb)) (q (w 0x135445c48f591ea 0x23de0cf81de9173 0x23e609f823b0029 0x197433dc71f0cf5) (w 0x9c2116c143045a 0xb8418f48fb851a 0x23fe12b85b691fb 0x8240ee88c111f9))) (q (q (w 0x81426f855a9203 0x174c464855a9207 0x1514314851309aa 0x94411e49058b76) (w 0x7040e2860a920f 0xb04346869e9213 0x243629185689217 0x22d2327c7110c9d)) (q (w 0x119423184990822 0x2144178883c921f 0xbfc17a882885e3 0xc2c3d842f185e2) (w 0x1f8c00a4911861a 0x1fcc03f88149227 0x245e3268722922b 0x1aea35cc6ff0d71))))) (q (q (q (q (w 0x246633b86bb8d9a 0x1a8248dc6450d05 0x5248ec7250e4e 0x1afa076c0e901da) (w 0x178441e491f8e62 0x192434a49219062 0x2496393868e9247 0x248c36349278ca6)) (q (w 0x1f5c07688309247 0x1f963f280149253 0x24a407780e701d6 0x3ae48f872281cf) (w 0x52494c7f10029 0x1f5c00a492b8fb2 0x24b632086ac8faf 0xce2497c6670662))) (q (q (w 0xd3c1de493187aa 0x24c623889309267 0x126249ac7350c4d 0xce42428937879e) (w 0xce249cc445087e 0x10e249dc4850902 0x124443a442f885e 0x24f649c88648873)) (q (w 0x19d249fc473121d 0x1a940f089418c8e 0x251646687229287 0x21044a3c3cf0671) (w 0x219424a87bc9293 0x3c407980149297 0x253e398867e929b 0x117a4a8c2210585)))) (q (q (q (w 0x254e2398499116a 0xce42da839f0c11 0x157c325870092ab 0x1f563ea801492af) (w 0x189c33a86ff0e6d 0x19e24acc1e10ceb 0x25760f0895b8c96 0x210c40b828d1101)) (q (w 0x258623d833892bf 0x19624b1c7270e49 0x24e441346498c92 0x17742fe4659902a) (w 0x8bc31d867c92cb 0x1f8c0a8463b8cc6 0x1f8e3f881508cfb 0x1fc621a844711e5))) (q (q (w 0x259e3d985bd0f95 0x25a63e385410f75 0x19060a186410ccd 0x199e42080771255) (w 0x25ae40885bd109d 0xb0c4b6c9250d01 0x167c2c4496f84ee 0x25ce252850892e3)) (q (w 0x1b0235ac7310d69 0x18a43e646c18e4e 0x18b4314884e92eb 0x25e6318888092ef) (w 0x25ee3178633109d 0x21e24bec3df0931 0x1a0a4bfc87d09c6 0xe5c24c4683917e)))))) (q (q (q (q (q (w 0x1e1c3158780917f 0xef402780809303 0xe5c19c49838786 0x221a4c2c499077a) (w 0x23c647888350bde 0x1ec24c3c3cf1309 0x21d24c4c7fb092a 0x117a4c5c7bd0926)) (q (w 0x14f43e2498d870a 0x151c3e2498f8f8e 0xb7c3d549918f76 0xbb4406499385c2) (w 0x153c42049958f1e 0x124c44649978fee 0x125443849998f96 0x1f4400a499b8f96))) (q (q (w 0x1f7e3ef8014933b 0x267e0c081870add 0x15b42b5836909e9 0xd9c1b5856e9343) (w 0x269632386fc9347 0x269e44e8549100d 0x269c2a1853d1009 0x7040e6850a934f)) (q (w 0x26ae1cf853a9353 0xf0a4d6c7310dc5 0x67c16249af86a6 0x53c15649b185ce) (w 0x23bc2ad49b38296 0x1c1e38c8706936b 0x239c37149b78d22 0x239e39887028dc7)))) (q (q (q (w 0xe7c29c49b98d3e 0x1bda4ddc56f0ad6 0x245c38149bd91ce 0x17f432287288e07) (w 0x2fc00a46458e2e 0x258c38a49178186 0x27063418270937f 0x8a40cf89c383c6)) (q (w 0x1c7c31a49c58c4a 0x271e0a180070cba 0x1f2a4e4c4d30b9d 0x1c9c38249cb8b22) (w 0x273e4738712939b 0x1a4e5c9cb0f99 0x1ca231ac6370c6a 0x19fc139463791a6))) (q (q (w 0x274638982210c9a 0x17ea37cc9630df1 0x16442bd49d38b1e 0x275e393867093ab) (w 0xa343c249d98d1e 0x67c40549db8516 0xf5c19c49dd9076 0x8c04d801493bf)) (q (w 0x187c11482c693c3 0x27960ad81e293c7 0x130a325c64b0d2d 0x504254469782b6) (w 0x279e17088408953 0x143a4f4c68d0e45 0x143a4f5c05100a6 0x174a4f6c04d009e))))) (q (q (q (q (w 0x148c28449ef89aa 0x27ce2c7857893e3 0x1822323c6470d49 0x191c37e49f58b1e) (w 0x27de4b682708c8f 0x1eda4fcc5230c11 0x8a42be49fb851a 0x258623b896093fb)) (q (w 0x18944f249ff88be 0x280620c85b493cb 0x1c124e2c15b1389 0x25b4160470593ae) (w 0x1ba637f86e89407 0x9643044a058d26 0x8a41614a078c1e 0x282e50282c49413))) (q (q (w 0x1a04506c7270dc9 0xb1450284fc941f 0x15962b285369423 0xb02509c5110c1d) (w 0x13942b44a158c96 0x23be47781de942f 0x9c2372c9d70dc9 0x14442b449d782b6)) (q (w 0x286e20e860e9433 0x21ca4e0c15b1381 0x11bc4984a1d8b22 0x1ec03f899c9263) (w 0x28861c18466943f 0x82440382070eb5 0x18644f74a2383a2 0x144c2ff49ef8c46)))) (q (q (q (w 0x289e2b4884a944b 0xce2514c293109d 0x10a41a28a2b8856 0xddc00a8401145b) (w 0x1edc2498845070a 0x124c1c28844945f 0x31406087b71256 0x28c418b8a2e9463)) (q (w 0x1eda517c8430fb2 0x2104518c495062e 0xce2517ca2f1467 0xf0c4204a358822) (w 0x10a420888b51462 0x28bc0128029005a 0x941e28a2f9086 0x119a519ca33005a))) (q (q (w 0x144c2ae4a3787fe 0x28ee38c86d89473 0x25224dac9b503c1 0x119251ec84107aa) (w 0xd1419c8a3f88e2 0xf02520c3bd07ea 0x28f45208a438096 0x210420083f51256)) (q (w 0xefc1a283389483 0x119c4c6804b08e2 0x291e2388338948b 0x117a524c46f08bd) (w 0x3045168a4b88e2 0x29165248a45002a 0x29045228a491479 0xc5c3db8493108a))))))) (q (q (q (q (q (q (w 0x28bc5198a311082 0x1e52517c8430fb2 0xc640b94a3185ce 0x29162158a3c9467) (w 0x10a2526c3a91086 0xce2527c029005a 0xe741b38a51882e 0x293c4a6846694a7)) (q (w 0xf0252ac8450f6e 0x292c19c4a5780fe 0xd1424988451492 0x5cc52b83bd0f6e) (w 0x29344998a2f0fb2 0xb41df4a499086 0x29345248a59804a 0x12542488a549493))) (q (q (w 0x210c3ec8a491082 0x29361a283bc9493 0x199e420807b0ccd 0x1eda52ac42b1085) (w 0x5cc4228a570926 0x28f44998a591482 0x28bc42187d91082 0xce2520ca551492)) (q (w 0x18344284a598862 0xb0c2c7859105b2 0x190c389868f0ba2 0x9c433f86810c9a) (w 0x33c07a88290452 0xce4149847108ca 0x10cc2188771109e 0x188c30f8619086a)))) (q (q (q (w 0x2954517881102a6 0xffc42684950f6e 0x29245208491108a 0xddc51546439086) (w 0x1edc24988450cff 0xd3c1a281730632 0x190c51788430fb2 0x253408e468f805a)) (q (w 0x118a520c7d9005a 0xd24524c33908de 0x109c48b837f1466 0x1edc422894d1482) (w 0x1a3c42084950922 0x190c51788430fb2 0xd841ac4427805a 0xeee01683bb06b3))) (q (q (w 0x10ac45a88bf0671 0x210c21383bb0692 0x19fc42043bb8c86 0x10a405f87b7092a) (w 0xeec32188430802 0xde425584c8884f 0x61c20183f90672 0x1fc48b816f0852)) (q (w 0x124424988410f6e 0xeec5178427108a 0x1f64321804f002a 0x10c4421407f9086) (w 0x210c218807e8cff 0x1fc0fa817280ff 0xf0a03fca2f0fb2 0x12444208173948a))))) (q (q (q (q (w 0xeec4218427108a 0x10c43ec801500fe 0xea40b944279086 0x1fc0b9c3bb1086) (w 0x21141bf8a2a80ff 0x109c33f88430922 0x1fc42043bb8c86 0x940b9407f8776)) (q (w 0x117408e417380fe 0x943218843149e 0x12543db807f0052 0x5cc4208491108a) (w 0x27bc2698a2680ff 0x5ce32687130ba6 0x15a42b6818d09e9 0x109e20c83388777))) (q (q (w 0x2962321c395117d 0xf6424c468f8856 0x28be1a88428944f 0x772519c3950931) (w 0xf642b646838d06 0x295622183389483 0x261a52cc3610671 0x1a3a52dc333066e)) (q (w 0x212252ec8430c86 0x211c25489c50a1e 0x133c0308293035e 0x64c3fb88110296) (w 0x20a418c83170076 0x3cc4a680f5005e 0x12543a687b7023a 0x1f643118a3d07c2)))) (q (q (q (w 0xccc4268a5d00fe 0x273c2bd402f8ee2 0x126201dc5910ba2 0x1192017c84f005e) (w 0x12543db8a5d0236 0xffc0178499147a 0xfd43478433086a 0x1fe2858848805f)) (q (w 0xbe421802f0851 0x199c1fc8a3d0779 0x210452e8843078a 0x211424987b70922) (w 0xbe4218429005e 0xd9c4e2c4130671 0xef4017839d0852 0x1a3a52fca5d1082))) (q (q (w 0x12444228a6188e2 0xbe421802f14be 0x1e5421a811f0ee1 0x253407687b71086) (w 0x29743ec83c1004e 0x117a076c845005e 0xbc422842114ba 0x291a531c84314bf)) (q (w 0xd2c5318a4788de 0x12543db8843129a 0xbc3ec80ed1082 0x19fc19c40ed908a) (w 0x1194422846f08e2 0x3b652e884501da 0x67c24d85091091 0x1b540f184c3032e)))))) (q (q (q (q (q (w 0x5cc31286230cde 0xe8c3b8884f0526 0x56c34784350866 0xf04414881100b6) (w 0x188c30c8313062e 0x295c3fb802f0676 0x24cc42384930f6e 0x3b442184911082)) (q (w 0x2914017c49914ba 0x187c50840ed9086 0x124452f41738c4a 0xbc52980ed1086) (w 0x3b64b68272805f 0x1a3c4a48377077d 0x24ac01584310856 0x21043ec89e10136))) (q (q (w 0x245c3db849508c6 0xae530802f0fb2 0x117a337ca6108c5 0xac337c66f00a6) (w 0x108c017402b94c2 0x253c37b402b8056 0x1a3c1bd83be8cff 0x1f6448b8841084a)) (q (w 0x1edc05f84910cce 0xbc01588450926 0xac4228491148a 0xbe37484fe8057) (w 0x251a015c02b1085 0x25142ff466787aa 0x18640cf851303be 0xefa36ac6250c3e)))) (q (q (q (w 0xef23ecc3db00e6 0x255c33c491787b2 0x1da63b480148cf3 0x188c4f1822901d9) (w 0x193439185fe81db 0x88c11389c68c9b 0x5160a28014928b 0x1de24a3c3e50671)) (q (w 0x16224a4c7750922 0x10e4432494d8936 0x24be49781428873 0x18224abc3670931) (w 0xa2c3b549e18832 0xcc19c49e38fe6 0x11ec1be84648067 0x291620e85869423))) (q (q (w 0x118a52ec3830779 0x11cc3064a5f88ea 0x29961b0842894c7 0x118a31dc63b0285) (w 0x1262533c467072e 0x23542e84a6987c2 0x16e42c88a6b8c4e 0xda41af84ce94db)) (q (w 0x29c60e6860894df 0x118c22f80530719 0x9542c185b494e7 0x29de1d1853894eb) (w 0x15aa326c64d0d7d 0x144c27d46bf8432 0xe253cc5df0a7a 0x15ba53dc02106ca))))) (q (q (q (q (w 0x10fc19c4a7d89c6 0x134c2b74a7f888a 0x10f452a4a8183f2 0x251e1ef894694ab) (w 0x17ac1b980d308a9 0x15a40e48a769507 0x14cc19c4a858ade 0x1d8a543c9a30ad6)) (q (w 0xe2544c73d0242 0x76048808d003a 0x260a545c34f0851 0x290a4c1c3c3004a) (w 0xa642e94a4380a6 0x14a42834a8d8ed6 0x2a4603983c2951f 0x132a549c2370b11))) (q (q (w 0x2a5e0b28a9589ce 0x1cca54cc7330c4d 0x189c392c7250e4e 0xcc2399c5f90e4f) (w 0x73c08446ad8d5a 0x2a7639185fa9537 0x54429d81671529 0x22dc46b85d2953f)) (q (w 0x200c40388bb09aa 0x247648e85fe9543 0x1fd2551c3370d1d 0x1ff2552c7f705c2) (w 0x1c942ff4aa79546 0x6b447c47258c4e 0x2aae325873a9553 0x161a556c627058e)))) (q (q (q (w 0x1aa43444aaf8832 0x189c139873b0d13 0x2ace173878e9563 0xef2392c2e70e49) (w 0x2a9255ac3c1004e 0x2a963d889110626 0x126255bc2e70585 0x1a2413b4ab9878e)) (q (w 0x2af639b86269577 0x2ad41ad4abf8dfe 0xe7c24c435b877a 0xce4561c3a31583) (w 0x23744674ac5954e 0x2b261d18498958f 0xce4565c3f70ff9 0x1bf655f86fc959b))) (q (q (w 0xffc3fe4abf8ab2 0x2b4621987fc959f 0x22da569c4210779 0x5942654ad589aa) (w 0x8c42c44ad789d6 0xb41ab4ad98b46 0x2b762648adb8996 0xd4c2684adf89a6)) (q (w 0x132447184d095c3 0x134401283c291c7 0x149452a4ae386a6 0x2b9e2cf860895cb) (w 0x2ba60cb83710a15 0x1fd4575c0df058d 0x203449d8ae695db 0xdf45254aef8c56)))))))) (q (q (q (q (q (q (q (w 0x1152579c7ff15e3 0x1aac1984af581be 0x2a8414c876a8d57 0x18bc48887f7086a) (w 0x2a8640185bb100e 0x2bde2f084930c4d 0x2a8457b8a4b0ffd 0x22dc36d86ff0e6e)) (q (w 0x141c1de849b0676 0x18bc45d8379079e 0x200c40384d50b76 0x2bdc46a85d28db7) (w 0x126c2c346ff8526 0x1b6446788b70b1e 0x1cd439887190e26 0x1cde26a862f0e5e))) (q (q (w 0x161c2c682550b6d 0x22ec39b862691ab 0x201c40585bb0c5e 0x19aa39bc5e11006) (w 0xa6c0ae8331125a 0x233c2e984bf0b32 0x1cc438c87130db2 0x1bfc57b872f0e6a)) (q (w 0x20043e787f90f62 0x202c26a85bb0c5e 0x5762f888d50936 0x174a198c12b0f1d) (w 0x1b66149866b91ba 0x10a40ae80c50fe6 0x1cdc19d833d067e 0x18bc45d85e10922)))) (q (q (q (w 0x201c40584d50b76 0x10d43b58af31006 0xe4456286db0ff6 0x1ff4568880b0672) (w 0xb2c02281ae82bb 0x142c4d483a70782 0x1fda19ec379079e 0xbd4179878f025a)) (q (w 0x1cd431385ef0fea 0x17343b587170e32 0xcf43fd8491086a 0x24ec304860f0b1e) (w 0x22ec19c8ac50fa2 0x202c26a85bb0c5e 0x2034401880715a2 0xdf44ff433d82ba))) (q (q (w 0x1ffc19e87fc867f 0xce40ae880d067e 0xcf61ef83ba82bb 0x57419c8ac515a2) (w 0xcfe10d874682bb 0x119a363c6cd0d8d 0xc4c3d846cd81ee 0x189a38bc7f50db7)) (q (w 0x22ec56347199556 0x1cbe40185bb100e 0x8840cb82d315d9 0x576551815c8e63) (w 0x1cc43fa8aa50581 0x1784110819705a6 0x5760ae87fc8e63 0x34e06980d90e2d))))) (q (q (q (q (w 0xe2a23bc4770c11 0x1c5e284850700aa 0x182238cc7190585 0x1cde2d287358902) (w 0x18223e7c4170931 0x7040d748019276 0x175456e48dd859e 0x183c46a892d8866)) (q (w 0x2abc19c839706f2 0x141c02a88dd0b0e 0x5744b984a50b1a 0x202a0aec7d1158a) (w 0x1e3a3e8caef0c5e 0x129a525c45301a6 0x4fc12144a78282 0x5be09d816e8487))) (q (q (w 0x902255c1410955 0x4f40d74241827e 0x6ce09e81b2835f 0x5c20d8c13d0361) (w 0x4fc11f41718276 0x8f609f823c847f 0x287a483c13f120d 0x4fc46e407780ee)) (q (w 0x233e31788ce91bb 0xdd21a1c3290685 0x4d40d043758656 0x138625784e08343) (w 0x8ba2cec4b30b39 0x4dc115422f826e 0x148625885208457 0xfca258c4b10a3d)))) (q (q (q (w 0x4cc0af43f3865a 0xd06194834082bf 0x127a250c1390941 0x4e4251449f8272) (w 0x147e31789028947 0x8b246cc62f11b1 0x178c4d8422d826e 0x22e629f88b89207)) (q (w 0x261a480c6331201 0x3454f49b18666 0x18f631e8006943f 0x1a31fc63f000d) (w 0x19740a140078c72 0x197632f81428c73 0x50a32fc6610285 0x19940a146618cc6))) (q (q (w 0x189e39d86268287 0x1b3a328c6a90ca1 0x1c7c33646638e3e 0x1e39080068ccb) (w 0x197a32ec7210cb9 0x1bd4330465f8e22 0x18f6365863c8cc3 0x18fa336c6cb0d55)) (q (w 0x4ec00a463f8d3a 0x5260a480148277 0x520a0c1410029 0x4fc00a413d827a) (w 0x51e0a38014827f 0x5234ec7dd0029 0x1f9c00a46a98f5e 0x1b2e3f680148d57)))))) (q (q (q (q (q (w 0x52367c7eb0029 0x1fbc00a46f58f1a 0x1c7e3f480148e23 0x54200ac7450029) (w 0x440a8400d801a 0x4e00981508023 0x127a0a8c32f0941 0xcbc251449f865e)) (q (w 0x54625681508943 0x128224fc4ad093d 0x105453a44a1895a 0x15961cf85648947) (w 0x23f228fc5430a3d 0x16f447d47218c5a 0x1d1631788b88e77 0x5723c6c5431201))) (q (q (w 0xb2c30747af959a 0x17bc2f087f5101a 0x152c2dd86268fbb 0x10cc3fd864b1016) (w 0x20341bc87310bc2 0x161440085070a12 0x1ebc4018ac50b06 0x121c525458582ba)) (q (w 0xa0c3f9473188d2 0x174c0a982850526 0x201a3f3c5bb097e 0x23143f384d5067a) (w 0x1dac2dd89351476 0x10cc21a84231016 0x203424d85e11006 0x1ebc56288010b12)))) (q (q (q (w 0x1cba19ec58502ba 0x10cc1dd880b0fba 0x141c2848395072e 0x1ebc562858f0afe) (w 0x1344ce458582ba 0xde42858ab50782 0x22ec2a583df0ff6 0x161419e47dd9006)) (q (w 0x1ebc0ae84030fba 0x1dc1e0433d958a 0x1fec3d883cf06f2 0x1d122c2c4910926) (w 0x2a323a2c3c707c2 0xcec1de47dd886a 0x100c2c2833c8fcf 0xeea19ec7af02ba))) (q (q (w 0x201c1ef85858866 0x2b143fe833d0fa2 0x57456787ff0f5e 0x1ebe0b6823c867b) (w 0x141c0ae86431469 0x57619e8ac5094a 0x144428988011019 0x20142a284d50ab2)) (q (w 0x1b0435b433d82ba 0x52c27a856e8c87 0xeec3f4c5390392 0x1fb606c8ab68fd7) (w 0x161a3f7c0c50fe5 0x106445cc15d094e 0x22ee19c8acb0672 0x23ee008800d027d))))) (q (q (q (q (w 0xf1c1ef833d100d 0x1fb43c784870932 0x2af454c89a5124a 0x57440285eb0a8a) (w 0x2c436d433d8b76 0x1b6e14985bb1562 0xcdc24889870ff5 0x1b6c3f948fd8ffe)) (q (w 0x200236dc221046e 0xcf440684851582 0x1dac47e86db0fea 0x17ac2a28421086a) (w 0x8840ae88050ffe 0x162419b80a5080e 0x200c45d815d094e 0xcf6568880b1172))) (q (q (w 0x2034403852f1001 0x202a36dc6290c5e 0xcf436d88b995a2 0x12443fd433d9176) (w 0x1b6e1ef83cf0e5e 0x129c46a84850932 0x20142f588bb066e 0xcf4405858f02ba)) (q (w 0x136449749018ffe 0x2b4448044d789ae 0x121c55985fc9203 0x234434f498788d2) (w 0x1bf637e855c946b 0xc4c3fb81230f61 0x1264243878f060e 0xcf42c7880b0db6)))) (q (q (q (w 0x1ffc0ae88050bd6 0x108447e4a4b9176 0x261c39188d10ffa 0x1ffc2f5893b101a) (w 0x1fd424c815d100a 0x202c2dd86db1496 0x17ac45d88030a8a 0x163c0ae88050ffe)) (q (w 0x1b6e568833d1202 0x2034403848512f9 0x22ec40586290c5e 0xf7c2ea8a8491fb) (w 0x1264406862b100e 0x2034315880707be 0x22ec0ae88fd0b3e 0x117a19ec33d0db6))) (q (q (w 0xcf456784711466 0x1f44403433d9176 0xd6a36dc39f07be 0x14bc1dd48bb86ee) (w 0x24062098a4491fb 0x261e2c484150b19 0x168440686291015 0xc243f94a338b4a)) (q (w 0xe3e027838e948b 0xce2525c3c3077a 0x72429c4a75954e 0x14da29cc5690ade) (w 0x1cd4546c60d039a 0xbae17586408e6b 0x3642ff80eb08a9 0x1ec2075c2e708da))))))) (q (q (q (q (q (q (w 0x1b0454c47ef8fde 0x2a862368a82953f 0x13ec19d849b11c5 0x1bdc35a89ad0762) (w 0xf1c1f088b10aba 0x11b43268a829547 0x17c42f5878f132a 0x265649987fc8c9b)) (q (w 0x29e42ac849b15bd 0x1adc35a8a0d0dee 0x27c2034aab8a26 0x2abe0528406813f) (w 0x544559c63f0da5 0x2b162438a68956f 0x1fda563c1310fed 0xc4c18387b10c9a))) (q (q (w 0x17ac07e80eb0fea 0x16f452240fd86e6 0x10cc2ae880b1162 0x1ad45558abd0dee) (w 0x2014289833d0d72 0x278c18f464d82ba 0x2a8c38084470d4e 0x1fdc45884990aba)) (q (w 0x1ec44888aa5062e 0x1d1c32683b300be 0x1e3c2438ab9158a 0xcf41d4837301fa) (w 0x144c4d385eb14ea 0x3f60ae8805100e 0xf3c45f83cf1329 0x29d419e80fd0ff6)))) (q (q (q (w 0x49419f856e81fb 0xcfe2de86ff09a6 0x151c3fd834f1361 0xc243f9833f0c9b) (w 0xcfe1ef83371222 0x1c4c3908a810fb9 0x10cc40582990d3e 0x234235ac4350ed6)) (q (w 0x1fcc2de86b50c9a 0x1ec418983170fea 0x1dac19f87f7024e 0x1ff421984351016) (w 0xcf40ae88050bd6 0x29d419b80fd07be 0x4c006899c81fb 0xfb42c5433f8022))) (q (q (w 0x16f41498a6a8c9b 0x1d1c17f83308d6b 0x183c21a876b158e 0x12141f0839f0e8e) (w 0x29d407e880d0ffa 0x3f440684850932 0x8844a640fd94ea 0x1bfe2718a848663)) (q (w 0xe542388acf08bd 0x22fe179860e8fbb 0x1ffa37ec5130df9 0x1f7653a80fd0fba) (w 0x1ffc4a6c4710931 0x3f63ee8a7501fa 0x49c3c780e50f61 0xe5422f47dd825a))))) (q (q (q (q (w 0x269e2018428932b 0xd3c1e18077017e 0x124c3fd87b1079e 0x1de3ff87fd0922) (w 0x30c4f1c3550851 0xddc4c480f1133a 0xffc533845f06fe 0x3f403b84710ffa)) (q (w 0x1d1a03bc33d14ea 0x24441f4878f0242 0x1fdc403860d05fe 0x18a4318862f101a) (w 0x10f440584991466 0x3f603b8339082e 0x201c31486ff1015 0xe8c49d87d1101a))) (q (q (w 0x3f436d833d02ba 0x1b6c24c415d80ee 0x1de0ae807701fa 0x1fba07ec0d308a5) (w 0x1fb41d682290232 0x192c48f845511a2 0x2594396872311d2 0x179c3fa82e701b2)) (q (w 0x57605685910b72 0x17f43f6857508a5 0x1c8c49286c1067b 0xb9c2f388d11532) (w 0x71429d457581b2 0x141c3e8c50f0db7 0xf6c09887468fdf 0xa6453685410ff6)))) (q (q (q (w 0x19142e847478fee 0x16e42c8846d05da 0x2acc24f46458bce 0x28ce35a8a44933b) (w 0x24ba0aec46d02b9 0x182228dc51d0a36 0x117a497c5ab151a 0x1fba540c3ed06e2)) (q (w 0x36419e47ef8706 0x964307433d88da 0x2a8e12c85b4951b 0x3f2552c0270851) (w 0x3f64038541153e 0x2aae2e684d30ad1 0x1cc4361c6c3118a 0x16442dc85e701fa))) (q (q (w 0x1e3c1ce83a308d2 0xc3c3f940fd890e 0x179c2ba86b50fea 0x1ec22bac5910b72) (w 0x57447483130232 0x1734214871d015a 0x115426984c5075a 0x34c36185690a0e)) (q (w 0x151c4018807100a 0x1dac2ba854b0a82 0x3f41f687fd086a 0xe5c243839d0f1e) (w 0x16e42f384690746 0x28cc3a340d38b22 0x15043fe84350ed6 0x179c24c83df100e)))))) (q (q (q (q (q (w 0x29d43fd80d30b22 0x34e40580771012 0x3f63048aa30c1d 0x3f453a84851581) (w 0x29d42428077066e 0xeb61cf80fc82bb 0x57440645758932 0xce2069c7ff01a6)) (q (w 0x27820aec48b091a 0x1ad607e848d882e 0x12c2361c5130bf1 0x12c62fc8965037a) (w 0x1cc61a484e50991 0x13223a3c4d31431 0x129439847f58692 0xd8c1af85689007))) (q (q (w 0x15b41b4856a900b 0x286625288d493c3 0x161a519c4a50a0d 0x1622551c5a507ee) (w 0x2b061188ab38b4e 0x2b1e292837d0a0d 0x278a565c39b0111 0xa042674acd818e)) (q (w 0x2b3e1a484e514ca 0x1bc633686f10961 0x1b0a56fc1c1035d 0xd8c26546c38b22) (w 0xb343074aed89a2 0x71402a81b0859b 0x28cc1cb87168363 0xdac4864aef894a)))) (q (q (q (w 0x8cc2c44af386ce 0x28c2044af78b4e 0xdf45788af988ca 0x126257dc33708e2) (w 0xdac29c4afd928e 0x162c067895095ff 0x15542e74b0188c6 0xe2c00784069607)) (q (w 0x2c1e2158afc960b 0x243c21a87dd0ed5 0x1ff453087f70ffa 0x2c2658387fc8fbb) (w 0xea4069c43101a5 0x1da3eec7dd0ffa 0x139429c4b0b8862 0xfb42bd4b0d8666))) (q (q (w 0x11c40694b0f88c6 0x1ff41d48a751612 0x2912069c7fd0862 0x10d4536876b0526) (w 0x15043ee87fd0bba 0x201c40688091016 0x127c2bb40d381a6 0x1ff458580d28fbb)) (q (w 0xe7c19b80fc81a7 0x255c24c8a75148b 0x2c2621887fc94eb 0x34e0698a751276) (w 0x34c53acb0900ed 0x11f423c833881a7 0x143c1d186da88f3 0xb40b7447d8a0e))))) (q (q (q (q (w 0x141a36dc4cb0992 0x10b419c4b0b8a4a 0x1440d7442d886e 0x14b6283850f0a5a) (w 0x2b723fac4e90fe9 0xce2588c4c906c2 0x15a2220c4490882 0x2be422f44498a4a)) (q (w 0x14ac4d4860e95f3 0x2c4e29483389353 0x3a42314b158c1e 0x2c5e20a8a7281d3) (w 0xb32547c37d151d 0x15da166ca110a52 0x87258cc9350e0e 0x251c486421d837e))) (q (q (w 0x11264a384489637 0x15b2069cad101a5 0xd9c5864ad1878e 0xe8c1cc845e963b) (w 0x2c8623d8ae6963f 0x2c8e1ff8b1f0859 0x2c82592c39d0671 0x182a590c42d1646)) (q (w 0x2abc2c44b238a62 0x12943fa4aaf8b0e 0xcf6173833c8feb 0x2c9e470841115f1) (w 0x176a594c5250671 0xd841ad4b2b8b1e 0x10444704b2d877a 0xb2e16581ae965f)))) (q (q (q (w 0xce2598c37715f1 0x7140d74b3386f2 0x107420a88e0966b 0x10764978338882b) (w 0x24be19c852901f9 0x143c026c04d0781 0x105c5974b37870e 0x2c2e1bc8b0a965f)) (q (w 0x12fa59cc59112c9 0x17320abc4d902ae 0x940b744d9937e 0x2cee1cb8a50937f) (w 0x118a59ec36b11c5 0x2d062c58b3f8142 0x2d0e39c86c708a9 0x2d161fb85a10b0d))) (q (q (w 0x15a21e9c37907a5 0x138c4998b478732 0xde41de4b4987a2 0x277e1e889de9697) (w 0xce2526c3d71499 0x12362918af3091a 0xd3c499838f0785 0xccc1a28a4a871f)) (q (w 0x1fa61cc87e8969b 0x8f25a7c3bb0782 0x2d1c29c4b5184a6 0x1fa63f483ba968f) (w 0x27825a9c4e70d7d 0xe5c4e24b558a46 0x3a620280e8938b 0x13225abc4110815))))))))) (q (q (q (q (q (q (q (q (w 0x14bc07e4b3d967a 0xe7c19c4b59866e 0x2d7626a855e96b7 0x1ff2397c5910e5d) (w 0x199c24c4b5f8d1e 0x2d8606987fb154e 0x2d865b0848716bd 0xd3c40583bb0e5d)) (q (w 0x1fec55386670866 0xe8c3fe85dd01a6 0x126424783331362 0x34c3fd8aa70cce) (w 0xb12397cb61101a 0x2534347480b9246 0x1fec55386671247 0x1cbe39787fd01a6))) (q (q (w 0x1cbe3978a751011 0x1262497c93b125d 0x199c397894d9276 0x2c2406987fb154e) (w 0xd845798a4a81a7 0x11cc24c472f8666 0x34c31488b88ff7 0x110c49d480d901a)) (q (w 0x22e253ac4991363 0x34e06988070c5e 0x1832403c36b1299 0x14bc5af48b98b4e) (w 0x182a403c8070ad2 0x201c4064b098b4e 0x2a9c4a3480781a6 0xb12069c0d3100e)))) (q (q (q (w 0xe8c2b448078c96 0x1044539480d8672 0xf3c52a4aa78672 0x2d862398a2696bf) (w 0x16225b1c1c90c15 0x18dc4b24b65894a 0x2d9e25288e28c6f 0x24525b4c2e1101d)) (q (w 0x20925b5c5410a86 0x12942874b6d8532 0x28d651a872096df 0x17fa5b8c3c31029) (w 0x10444724b7385ce 0x146a5baca2f06a2 0x28e228dc4dd09be 0x177c5124a398a7a))) (q (q (w 0x7ec1008638944b 0x2bd62f78af48403 0x2dde24384830671 0x2de600980110fa9) (w 0x2dae2a08b6b16e1 0x2d025b8c431102d 0x292c20b84190822 0x7d42684b41866e)) (q (w 0x1fcc2a2881d0956 0x151c40a83c30a92 0x4a440841f5903e 0xe642b6820f16f7) (w 0x1d240fa8b410672 0x1f403a87b30faa 0xef41e1804f122a 0x20842a487f316e2))))) (q (q (q (q (w 0x207c2a388150a7a 0x7d60068b7880fb 0x14243eac1e70fe5 0x138c40e84a90a9a) (w 0x205a48ac5690ada 0x1f448a8525085a 0x2d063e78338922b 0x2de603e8b710a4a)) (q (w 0x3225bec4690931 0xcf414d8031014e 0x1bc4115865f015a 0xfc41f782490852) (w 0x127c2bb857907da 0x1bbc331867b0c9e 0xe443b684b10dda 0x1f4c409868f086a))) (q (q (w 0x6f431286211036 0x16444b2861d0bf2 0x258c40b8b7d0c2e 0x1944325891f11ce) (w 0x173438e87130e2a 0x13e431086170b22 0x134c411855100fa 0x2de41dd84b50ad2)) (q (w 0xc65b88915104a 0x142c40a854f0fa9 0x12345ac8397077a 0x2de42b68031104e) (w 0x1eca018c07d122a 0x1d2418c80a78252 0x32610782111022 0x8ae2a787f30ada)))) (q (q (q (w 0xc2c1888b691021 0x258c11585110bf6 0x185c2c885cd0e2a 0x153c3f986210c3a) (w 0x25845ac422b89a6 0x7ac267429b891a 0xfc6271833d8ade 0xa6c413822b0679)) (q (w 0x20743f983f1104a 0x297440a854b0a9e 0x2dc441180311032 0x10442c3403180fa) (w 0x140c2b6422b8832 0x1064208858703de 0xef41e183790672 0x205403e803116e2))) (q (q (w 0x20742a687f30a96 0x7942a787f283df 0x2c2c2b68973102a 0x134411583390a4a) (w 0x2dc401881ef094a 0xc2c5bd403180fa 0x150c3f980750e92 0x2dac3d98541102a)) (q (w 0x20842a088150786 0xf7c41040318062 0x205a03ec0310a82 0x1f603e81ef8d1e) (w 0x8aa14dc42b102d 0x199c018433d894a 0xc614d807d102a 0x205a03ec411080d)))))) (q (q (q (q (q (w 0x94c306429b869e 0x151414d881c87e3 0x79c2b644b1903e 0x1fcc1e885250a16) (w 0x207429f854d1042 0x7bc018829b06f2 0x193e1c18b268537 0x194623280a308bd)) (q (w 0xc6018829b0961 0xa6e21e844914a9 0x150441085250ad9 0x2042258c547103e) (w 0x12c2053c749014e 0x153c3f983df0192 0xc440a85411042 0x1444568403183de))) (q (q (w 0x27e208809e8193 0x1e420f7c3db0931 0x62c53d44b1823e 0x7d232fc089011a) (w 0x422376c2fb05ee 0x7204cc1050132 0x76048819306de 0x1f42082c18702e1)) (q (w 0xce20b8ca33094a 0xcf458886ef86d6 0x168c2c446f1894a 0x71c2b647d18466) (w 0x206e1d183ba8fab 0x40408181cb00ad 0x245610581de8397 0xce2568c0d91205)))) (q (q (q (w 0x27a45124b11868e 0x118a5acc2e71206 0x8a42bc4b6992c2 0x26f64de855896d7) (w 0x14025b8c3d70779 0x256c0ef4a0b9416 0x19e633c81e096f3 0x23be51c819f11dd)) (q (w 0x119c23284131649 0x161c12a823c964b 0x145c2fd4b7b8b1a 0xd661ac842896fb) (w 0x16325bfc3ff0b19 0x2e061ff858704aa 0xffc5c0823d0b19 0x29265338a489707))) (q (q (w 0x1324268818702dd 0x2e1e4ec82c4970b 0x26ba517c411145d 0x29945244b8980f6) (w 0xb0a5c6c4011717 0x276416049f793ee 0x141a5c8c1df171f 0x13fa59ac50f166a)) (q (w 0xdac26746e58dca 0x2e561a784d09727 0x2c925cbc30d0055 0x2e661e283c106be) (w 0x15da5cdc34f1709 0x26dc2bd4b9d893a 0x2e7e105874a936f 0x27ba5d0c6650c71))))) (q (q (q (q (w 0x256c0ee48d791ae 0x2e9611482709747 0x271a5d3c8c103b9 0x1f5a256c32f095a) (w 0x253c1384ba985c2 0x56c24f4bab8d3e 0x2ebe5c781e2975b 0x9e012802709a1)) (q (w 0x2ec621483491491 0x2e4630f86251721 0x2ece072847f08c9 0x11925dac3c70ab9) (w 0x102636684090826 0xf5c29c83630785 0x1b3627184ca8a73 0x2ede11182e30581))) (q (q (w 0x2ca25c9c3471725 0x2ee62b68b299346 0x2e725ddcb5f0931 0x2aba5cec61f0c46) (w 0x143c3068459085a 0x161c2c482d30592 0x1bbc2ed44598b3e 0x29422c86ef920e)) (q (w 0x11662cf85890b0e 0x94c28682cf0479 0x14a4304860b072e 0xb3c1158458859f) (w 0x167c2c48587014a 0x6242b7853a859f 0xdac2ed82ab0296 0x143c2208339116a)))) (q (q (q (w 0xb4c3e883070a12 0x161c05282cf0dde 0x143a0c4c22b0b12 0x13ca155c5090732) (w 0x79c0f8856d09a2 0xe5455781af0842 0x2b0c283837d0702 0x241c0a6814f0bb6)) (q (w 0xccc15582d3047a 0x16242c380a50312 0x1ac3a041898456 0x1743a841e780c2) (w 0x34a22cc1e70f76 0x10cc4a544f39312 0x18261e4855e8a1b 0x34a377c37d147d))) (q (q (w 0x3443d249d793ae 0x142251fc8370f8e 0x18cc4544ac38a4e 0x285650a8626977b) (w 0x2efe008800d0d95 0x4c008800d0fad 0x116c209840a9783 0x3400886a88817)) (q (w 0x261c47f445b8026 0x129426848ff8b12 0x2f1625284ca9787 0x16ce2d98a1b0b69) (w 0x15ba27ac36b09e9 0x4ac3c94a1b928e 0x2f26291856a978f 0x19045e5c6d302a1))))))) (q (q (q (q (q (q (w 0x2f3e1b983b0979b 0x4225e8c3730765 0x2f4e24384990742 0xe362338a670719) (w 0x1a3a1fcc3f90671 0x239c2bd44678732 0x287650e886e94cf 0x14da5eac59f0c15)) (q (w 0x163c3264bd78746 0xccc19a848e8c9b 0x1f125edc95717b3 0x2f5c3064bdd8a26) (w 0x4943a44bd78c16 0x2eae5d5831e97bf 0x2f861f083e70671 0x157a5f1c1c508b5))) (q (q (w 0x1c43544be58a86 0x291c3df407180da 0x2f9e49d87cd0bc2 0x8245f4c4d50ab5) (w 0x179c3df4beb8a9a 0x6041934bed8f92 0x2a344fc41838306 0x24ec3074a8d8a46)) (q (w 0x2fc6271856a97df 0x2fce3c4812f0e81 0x2fbc17e87b70606 0x2fd61f4853107ca) (w 0x182a5fbc3070f6d 0xdcc3df4bf98a46 0x2ff61b9845497f7 0x118a5ffc4e30f85)))) (q (q (q (w 0x144c55f4c0181de 0x10b403e4abf8c56 0x140c1cc8589014a 0x6441b584f680fb) (w 0x15446e4c038bb2 0xb1246ec9731466 0x233434681df007a 0x30160cf85490bda)) (q (w 0x1f0a603c19f09f9 0x1f1c4b4853f1516 0xdac1b088ca9813 0x303621a87649817) (w 0x1ecc4b38a6b0526 0x17bc24886a90472 0x2a3c51987bf0702 0x1f2c46a862f0a52))) (q (q (w 0x1ed42c3858f067a 0x1294155858d1552 0x8f40078b348703 0x41a607c16502c6) (w 0x132a608c78905b2 0x2aa422d84e7181e 0x28cc2878171038a 0x41c3c44c0f894a)) (q (w 0x14ec07581cf039a 0x41e3e685e10a22 0x52c0d184f70db5 0x30561a787bc9827) (w 0x1eec22683810715 0x2ec43df4381982a 0xd5c3e38c090702 0x58c2658aed09ce))))) (q (q (q (q (w 0x3054252845b035e 0xcdc46a438180aa 0x2ec4577838b0c1e 0x68c36d836306ae) (w 0x2741c0814b0382 0x29411a82390142 0x141460a84a50016 0xd543de438180aa)) (q (w 0x1541c086a91813 0xe0460488f88703 0x2c203438180aa 0x100c35448f986ae) (w 0xdf447c4c0986aa 0x10143544c178672 0x305c199834d0e2e 0xe042c689871812))) (q (q (w 0x3054252850500aa 0x10141c486a88703 0x24640f04b05960a 0xc1c0f388b1076e) (w 0x27b4024823d0116 0x1aa20f3c371001e 0x1ec40f3838b167e 0x116c0c0816502c6)) (q (w 0x14ac30087c712d2 0x163446a82550a46 0x252c0a98b050b0e 0xd241a6836515da) (w 0x1eec19d833506be 0xe041558509182a 0x2ec41ab41e7894a 0xd3600580a1013a)))) (q (q (q (w 0x2b740a58ac309ed 0xd343548355143e 0xfec2c385a90b4a 0x261c2848c150712) (w 0xe0415581e70672 0x8dc36d434d894a 0x13dc08387b50622 0x2404284845b1586)) (q (w 0x12941558339130e 0x41e3e587cd0c52 0x17e42fd846d1821 0x1ec42a788d10e46) (w 0x132c0b2816312ce 0x41c0a5853b09ce 0x16a420f86290bc2 0x2a8c2c387cd0b1e))) (q (q (w 0x124029835707ee 0x1efc1c584910012 0x79c19c8901069a 0xe0428482ab0a22) (w 0x30543dd84a506e2 0x16a460740498f96 0x261c1fb8aa30b0e 0x2352083c4a5066e)) (q (w 0xce429481658842 0x30540048357020e 0x79e25280491466 0x30240838b1311a9) (w 0x12451984a506aa 0x2af2024c1e70f7a 0xd243de41078bc6 0x2f8a024c04903cf)))))) (q (q (q (q (q (w 0x2b741558a3309d6 0x30241b08339182e 0x168c2d08c15094a 0x2aa40d7434d8092) (w 0x13ac265802d02c6 0x58e02484a508b6 0x1b6c01682390d51 0x52c0d185d50996)) (q (w 0x168419c82ab02c6 0x12942c680490b46 0x1ef20b1c34d03ce 0x12940b185871812) (w 0x14ac484897282c7 0x16241188ad708b6 0x79e252859f059e 0x143c1c4807d0b0d))) (q (q (w 0x1240b181a70a12 0x168452c407d894a 0x116c0d382ab00fa 0x1240b1823115ae) (w 0xaac52c407d894a 0x16842d1823d1552 0x58c0078009094a 0x1f40c4807d0092)) (q (w 0x2c1203ec049094a 0x143c15583390692 0x16340b18009182a 0xd36252807d130e) (w 0x30540b883331259 0x79c0b1834d00aa 0x1294024807d0b12 0x13ac26581811652)))) (q (q (q (w 0x1540d38a3308b6 0x16244c385a3069a 0x1294024816300fa 0x149427283388093) (w 0x13dc199817080fb 0x168c0b1c5a700fa 0x116c1188589130e 0x6ac0d38a33170a)) (q (w 0x13440c3800900aa 0x69e02488cb094a 0x6bc052816b0d51 0x168c3e885870b12) (w 0x1aa40b581ae869b 0x161c2c480a50466 0xd7c2d4816286bf 0x714282845b069a))) (q (q (w 0x232c25284d1030e 0x6ba0b1c1a70092 0x26ba1b2c169061e 0x153c3e387bb13be) (w 0x19ec10081dd0a86 0x9d41388095045e 0x173c38e895b0d12 0x1eb418387b7051a)) (q (w 0x6bc01382b10f82 0x134c2b987b1170a 0x9140cb81531196 0x1f2c3e686290b1e) (w 0x16a41b289670f66 0x53c1a6835f0b4e 0x129402484d1034e 0x8be20187bc812b))))) (q (q (q (q (w 0x235404a816b0d52 0xd341af85a90b4e 0x12425284d1029e 0x1ebc3544095834e) (w 0x16da1afc0a5069b 0xd7c2c489870baa 0x116c2f881a5034e 0x12942688187012a)) (q (w 0x2e121afc0491196 0x13441a6800b0472 0xd34117858c869b 0x116c0d281a70346) (w 0x12942688187012a 0x15b2117c0491196 0x24e43b2438197ea 0x173c30482930f76))) (q (q (w 0x19cc46688c50dee 0x259c3a0820b03ba 0x9c0b6808b0f66 0x150c1b4836f0d52) (w 0x1f1c27b822f0c5e 0x1f342cf87cb0702 0x16242c6858f06be 0x68c0d287b1069a)) (q (w 0x25422d81bf0386 0x134c0cb81a702c6 0x1294268818702a6 0x2cf204ac0491196) (w 0x142402481e70a46 0x8f20b1c4a5012a 0x5a60a781690622 0x1d0422c820b1369)))) (q (q (q (w 0xd344f683870116 0x13440a988cb09a6 0x1424288850f0092 0x1ec42a184a5012a) (w 0xa241488ba08347 0x784138803f0342 0x1c044ad868903ba 0x22c3a0820b0ab6)) (q (w 0x1ecc4b38b85004e 0x150c0d182b1046e 0x162411081690f62 0xcd41b4836f0b6e) (w 0x1f043d687cb09ee 0x61c0a984d309f2 0x144402488cb09a2 0x53c3e687c70c56))) (q (q (w 0x14ec0e781c9036a 0x25428481630556 0x2d143de403f894a 0x232c01f84e90672) (w 0x129404a82ab0092 0x161c1fb87bc807f 0x2b0c03e845b0b52 0x232c2688187007e)) (q (w 0x129404a85090092 0x116c11a8986807f 0x13440c38ac300fa 0x25428480491196) (w 0x2d9a045c03f094a 0xce20b1c3350b42 0x14ac0b188d509d2 0x29411a858708b6)))))))) (q (q (q (q (q (q (q (w 0x12446584d1030e 0x129404a82ab0a12 0x16da01fc08b007e 0x14ea0b1c45b0a56) (w 0x13a40b1814f0b4e 0xfc2c489870672 0x25428482ab0116 0x12446584d1030e)) (q (w 0xe0c1e0403f894a 0x22e06c8b428093 0xfaa04ac36909ed 0x17ea0b1c335066e) (w 0xdfc23041698e06 0x199c1e041a388e2 0x70e1998a7e834f 0x1ecc4b385c317fd))) (q (q (w 0xf641f48458839f 0x176c20c8b2883cf 0xccc29c422f9376 0xd3627689ba846b) (w 0xd7e18783170f69 0xda610c821503e9 0x142a1c0c4870931 0x205a20fc81f032e)) (q (w 0xd3c5a5445b8866 0x84c10b81f488c3 0x14e623a890e89d3 0x16a61ca839f0a15) (w 0x29fa300c49914fe 0x1806300867b890e 0x1c063b68435102d 0x1d2418687b3024a)))) (q (q (q (w 0x10ac33344e989d2 0x29843d6c4990e07 0x124c40b88151032 0xe0425847af892a) (w 0x1ecc21a868f0eda 0x87a258c817061a 0x12c23e0c94717c2 0x129440f490994a6)) (q (w 0x67c1b8841e925b 0x15740ef83b30a22 0x153c4d289410d72 0x18342d78338883f) (w 0x16be0a789ab073e 0x23bc411892d0db5 0x178c55e85b911ea 0xd9c2d7860f104e))) (q (q (w 0x208404a862f083e 0x203c19081f90436 0x53422d8825060e 0xf1c48487af09d2) (w 0x1fcc035854f0962 0x107e18687b30616 0x4943b6843f0f81 0x13a40a7814d0616)) (q (w 0x1d24258830d0f66 0x23da20fc41f08b7 0xf6c22d44e98a92 0x107e20f88150962) (w 0x2fbc306839f084d 0x1592213c36714a6 0x108c04f445b8392 0x102e051840a813f))))) (q (q (q (q (w 0x1c220fc309083d 0x169423b407180e6 0x12c62498af488ef 0x23ea2b2c62b1471) (w 0x178c5db45af8026 0x1f063148b388f5f 0x2a0a47bc62b1449 0x17843f648fb8922)) (q (w 0x24262488aa08fdb 0x1cba0abc5bd02ad 0x4e4256472f86ce 0x18262a08608895b) (w 0x2faa496c5ed180d 0x18a432249698c5e 0x3ae2f180ea8c8b 0x2d62361c5e50d85))) (q (q (w 0x52c1a649b58c56 0x237e31788de869b 0x22ea50fc62914d9 0x12bc28d48bb8666) (w 0x12be25784d68a37 0x2afa1b2c3650505 0x17bc04544d78a7a 0x23be2a488ee8117)) (q (w 0x1b0a496c5491259 0x177450f46c38c5e 0x135e2ef84d6943f 0x23ba166c47b0599) (w 0x16dc2c448ef8c56 0x8c5524a25930e 0x232c2528ada8047 0x29b61c18b989473)))) (q (q (q (w 0xb601684c70209 0x1282082c37301d5 0xe541c54a838da6 0x132c57684f69543) (w 0x1974345829c954b 0x1a2e59d8498853b 0x2aa644d84d5115d 0x14242838055035d)) (q (w 0x1540df81ae957f 0x1f02561c9731466 0xaac29d4ad785ce 0x135445045098a12) (w 0x4c3884adb9126 0x1fa56ec00d0022 0x115a03fc37106e6 0x16444414af586e6))) (q (q (w 0xdcc2804b0590fe 0x2ca623988be9627 0x16ce29885b31645 0x502591c4870d1d) (w 0x2ce600680110026 0x159259fc3ff0b0d 0x294237cc8f70df2 0x1e225a1c42906c2)) (q (w 0x82c3a04b59825a 0x177439387c09743 0x19342fe47278c52 0x1b1c391845388a6) (w 0x19362f0873911a2 0x1f0a393c5b90e4d 0xfc3e24bb18a7e 0x2f8e15385da976f)))))) (q (q (q (q (q (w 0x15e25f5c22904e5 0x2ce20b4c5dd02d2 0x2f8e2ed8be30546 0x28de0288055146d) (w 0x142c0cb8b8703bd 0xb9c06c86d50efe 0x1cf4189820b0ede 0xeec02d80730f02)) (q (w 0x24cc30f86250782 0x124c3b28a570ed6 0x2cec1d184870ec6 0x25243bb84310d1e) (w 0x1b5624b84690ef2 0x1dda52bca610eed 0x1b5652b86d50866 0x1e1c52bc4311275))) (q (q (w 0xc7a36ac7770daa 0x4c3b449439286 0x18325c3c00d0022 0x26dc1634a7194e2) (w 0x119422f80cf07da 0x44006871e936f 0x230418f4bf58026 0x3409e48c183be)) (q (w 0x56c40a4bff8026 0x180c2b54c0790d2 0x8641934c098bb6 0x182c2b185da981f) (w 0x15342a488929823 0x305e068879c982b 0x17b40cf86e509d1 0x304419346e58a92)))) (q (q (q (w 0x306627186da9823 0x56c2bc870503b9 0x8a460c86ab093a 0x7e420f825d0b82) (w 0x67c2f285491672 0xc1c3eb8215067e 0x2efc09e89f117ea 0x2ce40098011001a)) (q (w 0x30442c7859f0b5a 0xc9c10a8c0f0616 0x15e42698b2a8e0b 0x56c46d8707097e) (w 0x1aac3498691093a 0x15240cf8c190582 0x170412e85e903a2 0xc2c19f4b2b8452))) (q (q (w 0xb644f88bf51656 0x2efc09e82f31782 0x3459c85af12e2 0xbe417e80130022) (w 0xc240fa433f8e0a 0x1c1417c82fd067e 0xcfe2cf85da83eb 0xce2595c5ed0589)) (q (w 0x37c60b43e387c6 0x8642768c08977f 0x15aa0fac70503ea 0xc960fa83250bb2) (w 0x15aa2ebc5d70c15 0x7d419285d70646 0x7d42978a5483eb 0xc8e030886e83eb))))) (q (q (q (q (w 0xc962f485e51069 0xb1a2ebc0b10eed 0x207a382c27312da 0x15a5fac80f033e) (w 0x11e0848103008e 0x15e06c80df0f11 0x40e24884930f75 0x205a084c547179d)) (q (w 0x2f4440a45d78bae 0x4400a4bcf903e 0x4c00686aa802b 0x24641d94bd18022) (w 0x2e8c313491983be 0x30261ee856e9747 0x15a2607c3ff1715 0x41a281ca850a06))) (q (q (w 0x2e9c18f41078c56 0x12fc2c783309823 0x246c51d85cf0e76 0x89c13b4331918a) (w 0x9340a14c178126 0x2e9260dc4b302f2 0x1c4c34485cf096e 0x243225bc8d10c4e)) (q (w 0x21fa2d8c5b113be 0x22c4425490d8b82 0x56c44948b19446 0x224e0f084e9103e) (w 0x288e3908bbd063d 0x2476390862d1239 0x2ef62a7854910d5 0x229a60ec62d1469)))) (q (q (q (w 0x24b260fc6330c62 0x19ec3cd4c218a26 0x10642254c23886a 0x18ac1e486fc984b) (w 0x148c10d856c8dfb 0x17bc4058454984f 0x296652c89169017 0xc7a174c2e905d5)) (q (w 0x231e2e982eb918e 0x28922fac5f50b9d 0x65c284425984b2 0x2e3e5c781dc9853) (w 0x2f32615c6d102a1 0x2b822cdc5910b36 0x13743564ae182d6 0xa441448640979b))) (q (q (w 0x30be5768338985b 0x178c43f8b0516d5 0x129443c4b6b9106 0x17ea618c5c3121a) (w 0x2ad448945c78b8e 0x30d60c086da9867 0x56c43c84a51529 0x37431a4a9582a6)) (q (w 0x30e627185da986f 0xf0a61dc0d10f35 0x13161ec856f098a 0x189a61ec3e90ad9) (w 0x2eec4a54807900e 0xd6c19a8a58987f 0xde4285433587b2 0xfa42b7435b8a4a))))))) (q (q (q (q (q (q (w 0x252c1c1898a9883 0x16242c78a6a9887 0x311e2418be0988b 0x1e6c624cac514fd) (w 0x1ddc09481230ea6 0x210c3de8c4b824e 0x262c06f8718989b 0x1822627c7bd10ea)) (q (w 0x261c2034c51841a 0xc646264c538b1a 0x258c360845298ab 0x34429c879a88a7) (w 0xf3c45d4c57819e 0xcdc2388b3098b3 0x249e49381189663 0x315c43a4c5b858a))) (q (q (w 0xc2c62a4c5781be 0x317605b863498ab 0x19f262fc3cf14fd 0x2f22630c3010606) (w 0x163c4e44c6389ce 0x13545b288789393 0x21ec2948a7e96cb 0x27844b04c658bda)) (q (w 0x31a61cf8a7e98cf 0x318663088b90cf9 0x1672635c4270931 0x33c587440f881e) (w 0x313c54c8719139a 0x11cc4c5459d8bd2 0x31b6223895e961f 0x2822637c43d15f9)))) (q (q (q (w 0x10fc5f04a098bd2 0x27d42e74c718932 0x27d65f484d50a22 0x1dda639c59f0c19) (w 0x17a443f4c75823e 0x31e617e867c98ef 0x31ee0ee826b0581 0x30e41178419150d)) (q (w 0x21e443e897f17e2 0x25fc21e8a1a845f 0x14444e94a8790fa 0xc6a4e9c9730312) (w 0x27b45cc4c7d98aa 0x27b61c18b3501e6 0x12fc261835d09c1 0x89c60b871886bb))) (q (q (w 0x31ea270c6270d12 0x2e3a60bc8cd0d1a 0x1a7c390826304ce 0x98e17085e3182e) (w 0x2c2c5c2822b1621 0x11a431b4267894a 0x22044af8b050932 0xf6444188430c5a)) (q (w 0x25fc14d463790fe 0x2e2413386370537 0x21ec43c886507b2 0x15242a6854f10fa) (w 0x25fe3fe86210a86 0x18e436884a102ad 0x5c588c6350c7a 0x77413a819d0332))))) (q (q (q (q (w 0x89c466894f117a 0x250c34f82290446 0xb8431687211756 0x1f3c5dc4b8f82b6) (w 0x81c43e875307d2 0x2e225dcc1f90412 0x23cc31b826707b2 0x129456386f08c6f)) (q (w 0x1b4c0ce863e9713 0x127c16081590126 0x8a45d28beb1412 0x1f8442a887f16d6) (w 0x10e263dc8830bc6 0x21e460e86371712 0x253c34688e718f6 0x2ee45c787210d3e))) (q (q (w 0x1f842f18c7d12fe 0x257c27c885510ee 0x210c170888111e6 0x205c62a87fd1106) (w 0x5345124637905e 0xb040a98221154a 0x134c36d4b8983ba 0x1424288814b0ab6)) (q (w 0x21f45c4819712e6 0x269463d84a50c6e 0x23344a7868d11ce 0x2e3c34f86a510f2) (w 0x215427c8bb90e42 0x1ff440b87e110ee 0xb8463e897f0c5a 0x315444185e31086)))) (q (q (q (w 0x257c4798881105e 0x18de5d387208a13 0x268c5c4c3a30671 0x1f3c57e8b8f8ada) (w 0x1d4c63dc3e9174f 0x18dc0fc820718ff 0x220c0ad878d10fa 0x24b23c6c87b033e)) (q (w 0x18e4368851702a2 0x8a411386350c7a 0x26b460282c10f5e 0x1a7c0ac81550d1a) (w 0xb842f187210c6e 0x2e2457e4517833e 0x2c741f4856d0f9e 0x824103887d0ea6))) (q (q (w 0x1e3443c851703f2 0x21544af850910f6 0x1ff440b87e110ee 0x210c1708c7d12fe) (w 0x14264178c551106 0x136c1a0c3af0681 0x1ac425084bf0986 0x18f431f86390da2)) (q (w 0x22f413a80170c6a 0x8a41118227129e 0x250c34f819d0332 0x307439086371756) (w 0x170c170862d0bc6 0x111c3bb43af82b6 0x21541d7878d8516 0x13e444187e110ee)))))) (q (q (q (q (q (w 0x13ac33e43af9772 0x62426581b50b46 0x21fc31e84a50286 0x5640aa8229044e) (w 0x1ebc162803d02a6 0x215446086370582 0x178c40b87e110ee 0x1a7c34682e10c5a)) (q (w 0x12944e9403d8e42 0x127c2ca8578836b 0x18fc31e86d30286 0x2fac0ac81550126) (w 0x243411485e3174a 0x6640da887f1412 0x258c01e8197033a 0x1a844a7868d11ce))) (q (q (w 0x21dc42a87210d3e 0x18b42f188170fc2 0x1e3443c84f905c2 0x220c40b8bb9075e) (w 0x6d63c68636807b 0xe8c1d2801d0ae1 0xfa424c8a55088e 0x824103887d0ea6)) (q (w 0x1e3428b43af83f2 0x67c1d781b502b6 0x25fc284803d10f6 0x215442182e118fa) (w 0x1ff440b87e110ee 0xf6417888318aa 0x17420daca0304e1 0x1b6a284c8e70e26)))) (q (q (q (w 0x145e2528ac30ac6 0x2dac05a80b71339 0x1a0432489cd0232 0x158e3f088550d0e) (w 0x2c422cac291138d 0x88c15e8119016e 0x2dc14485948b47 0x13842d1827704e2)) (q (w 0x1a2439c864902b6 0x67449a8a3b0c4e 0x55413845958332 0x5f42fa45a38522) (w 0x18d424d8639125a 0x9c4110822711fe 0x7740fc8327050a 0x17d617282d9033e))) (q (q (w 0x18de06d82271559 0x9da2fac1550be9 0x12b2343c1e30226 0xb94343815902aa) (w 0x18dc55682c101ba 0x192c344895b0f5e 0x16724bfc5e30c4e 0x12b22cec72708d2)) (q (w 0x9dc14880b5016e 0x189c344815b096e 0x5545d244b78452 0x127c3698c2d0c82) (w 0x13e42ce82e3096e 0x189c34487e110ee 0x25fc0cc819d0bc6 0x21ea25bc7bd0452))))) (q (q (q (q (w 0x5f425f459d833e 0x18d436986390942 0x78c03180670c7e 0x4620bec15b03ba) (w 0x30da4bfc1e304d2 0x249c163499d81b6 0x9ac0aa8639133a 0x462135c15904de)) (q (w 0xce2136c2b504da 0x267431c42b59816 0x1a1c172815902aa 0x256c55682c10f5e) (w 0x178c313864b0d12 0x129457182668d0f 0x1444555426787b2 0x1a3446287230bf6))) (q (q (w 0xf642f182c10d22 0x140c4c184cc8f5f 0x296410d84e5068e 0x308c2438b8f0896) (w 0x21e43cd87cf0932 0x153c43283d90a9a 0x13363fe854310fa 0x2dac14482910959)) (q (w 0x1c1c5d280b5016e 0x664348856312de 0x28240ed81d9033a 0x133417380d10f5e) (w 0x220c2f18881160a 0x189431086170f7a 0x150c43e854d0a92 0x8a43fe854f10ca)))) (w 0x2194133829b10fe 0x153c43e887b10f2 0x205c2a185490a9a 0x1db8ffa)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019736582),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,54408008319304680359378960),(14,8597119583838369095820),(17,118211594018951),(19,127008760782983),(21,12885680192),(22,128106460790951),(23,128452869835063674763034666),(24,12214722614),(25,954875282531164297),(29,2596457951153937301133983937396786),(30,1135024766727962806),(31,1094503917570736158),(35,66498447197157976588845200),(36,1058466322915647630),(38,936862535503929483),(43,711654509138894875),(56,932325396946477086),(59,133604085973038),(62,8892398125847945208020),(63,71333707672649395509747776),(69,2596440616365613605679482521739293),(74,1117024664621293736),(76,990895282651816076),(79,14631461015),(83,864791194617643062),(100,132502963200081),(105,11677712430),(115,707150362641645626),(116,1094495670428213395),(117,316950432973840415854866948125),(118,284754923200821343185946230806),(126,9335169527061367455956),(129,113260301639771),(130,2596457946922180315549132560752669),(131,128150749096656005726191675),(132,100949253964441708053258310),(157,91819019944070),(158,94018043199622),(159,98416089710726),(160,124804368777350),(161,14905419600110310195234),(162,92918531571846),(163,95117554827398),(164,99515601338502),(168,194621209362531),(171,108203325463027739284398121),(174,139103053611165),(175,10847144912192706764806),(177,1080981022584717456),(178,76171477315281166639202503),(180,2596457949944827000563971568140338),(183,819750800968704134),(184,76171292834334579537576138),(185,267427390867306544109615136794),(190,147287824081463845258868276751230395235294058356314264795860951058),(193,106115489931431),(196,9187577560622870315190),(208,10994736881380184383498),(209,986403780873633931),(211,116562125734030),(215,837765199746654346),(216,1067481768171782315),(217,1053944578930204810),(218,2474746143630839403718395256193062),(225,1646745),(229,66498447057536491931697290),(231,8892380082307343507486),(237,623986464452444004462189469755),(243,1085482419764977679),(247,14765645969),(250,139104932995265),(256,117269494144196338226946082),(270,7084346957107501006992),(277,16309305557),(278,282280554095039643588122443794),(279,76171514078141832502313062),(282,9298244509316563935374),(286,837769598330101906),(287,1089973376620331187),(288,1089971177462849682),(289,1089973376486105234),(300,76171477324297712480788658),(305,2535595863433667105373334754680874),(307,73451135930705170285379758),(309,747946879449746518318696880677477282856347561874992390158),(310,5801063804785735191217736037687310),(334,2028399433919380983149711151349784),(341,129207784546474),(346,1094503917571178700),(357,851275998628765834),(358,1139539913039519931),(359,9335174031210683580598),(372,123617277192009961460531234),(373,13909421528067460235312),(376,851266649557827642),(401,8929151935873978343439),(402,128655343706227),(408,4694637640021445719787549483868935367191617574),(410,8892366589103936471242),(414,133606435250389),(415,1139547611231748280),(416,12027705017610411302918),(417,1468229558448218118),(422,9298280541963685331113),(428,8486470663288824971398),(429,1085496716705767594),(430,59822521210100598451419113466395688998),(431,12281397278),(434,571983915489858026226276548746),(436,8892199938323725557814),(442,12175256455500821782538),(448,13960323229),(454,8634062630277010899082),(455,70730683825120790760251596),(470,76473708765677925569274061),(471,1121513959321903151),(477,9150670557827942711496),(489,1058459725644046478),(497,1085484072456224913),(504,1139544860908757171),(505,1522266157712302098),(508,968389932053233811),(516,599229175598864247485581377675),(517,133055739748507),(519,13724936103172250427444),(522,1103511116020621519),(526,76473745650166570851860680),(527,12953460790),(531,16980254908),(534,16711868620),(535,14430077081),(540,119861130412127),(544,16711778457),(548,1085496718383546573),(553,567631366935083183760035983048725752152090),(556,927828394320977935),(557,130307833077937),(560,8671010164368872169677),(563,15906562251),(571,1139544312226996437),(572,121510733349021),(574,9298240006267967611082),(582,139104396075212),(591,194620672491619),(592,194621209395299),(593,136355885244595),(595,15705358563),(596,16242229475),(597,16242262243),(598,29922832695026112912244742),(599,2454431560583041301546289728946210),(600,12765561280205473407007),(603,1440705956659090685724450651520536364294592322380256174127),(610,8892371099850389192846),(619,37783285803524145908793424),(620,14056995511447355031656),(624,21270122678717397669899915981962395667),(628,11142315338119512449038),(633,113261375897646),(634,136355080093864),(644,13688060629973163999288),(646,136903023378527),(651,4929222291819206602202799395946664),(653,2535600816102142132265419658395682),(655,13577348635934796931113),(656,13429788193594314162220),(662,71032730754029767500349595),(668,14698127514),(690,13577366650333239574576),(698,9335169527060293648589),(706,8892393619498330620104),(714,3534105318525881848328439565951560525880273788011543511306547706875600910),(717,2535600817310809674953263623241762),(718,1053959964508676139),(721,93696215663654594706530345),(724,129206643695786),(727,98968060395688),(728,614092315121309640780722897103),(729,76473708765689468830515373),(739,7707632599821125231962459606581305),(747,963870386016215063),(762,3137599701067687998605159873406092038778091583348506698769062837060212545869847333424840042430470),(768,129204026056857),(772,111225898279992691517685777),(787,15938563407515485061214),(794,14351864145614343323654),(795,21270122678717397669895410182439297043),(796,14315123789751604543522),(797,2312442300355490579888528234397714),(798,14942159955973048975366),(799,15089733908562725388294),(800,15089887040847405711394),(801,2842959),(802,37783396492986988710264861),(803,3023169),(804,3514655),(805,3547451),(806,330784038566516350809177773181468255158298),(807,8929282598548832698575),(808,120960977551507),(812,819739253143093302),(813,10589007626139715092574),(814,14499591230488700059682),(815,7674741834561635860620),(816,14794739135668052885538),(817,3187043),(818,3186987),(819,14228791503),(821,316949526759199147637865168952),(822,14942313105852063088706),(823,990912328974876811),(826,11179303436498420744286),(828,2596428236965589632691370880974862),(829,14832345241),(830,117659825176744),(831,3023159),(833,11474370236197785387046),(835,95792390601553408898453790999291722044790856873164831),(836,3547447),(837,13960306888),(838,3383611),(839,1761484),(843,886400735498758529246915125295),(846,80273610948675),(851,3547457),(852,711649014735487006),(853,1035908187906162790),(854,15052993570294320398402),(858,1139547061408858332),(860,3481935),(861,3514703),(863,1085497268139204777),(864,3416411),(865,114852565094406983399596124),(867,3514715),(869,1089951383434608754),(870,1121528813870399654),(871,1080944184179867760),(874,121506236194840),(876,2596450523211359417449391464046617),(877,8560329705972183711912),(881,3023211),(882,32644945066125572801159182),(884,3481963),(886,7121294492848293650486),(887,129207314784410),(888,8966176092743230144716),(890,702641815480746012),(892,37783101309053563100954672),(894,20771662180298961502433198090494541841),(895,76171514199766513923891408),(896,12214255640),(897,14430118095),(898,2474746143328497263843946761764886),(899,3449203),(904,1116972981198831736),(907,8707921672962785788108),(908,2596450522304369832751454587600922),(911,1053922586415644778),(912,11806479192865622130736),(914,21270183535852147381345461666014781469),(915,37783396492997436017180732),(919,1139543211507310793),(920,1085494518957662409),(921,2596457951153826611659595391418460),(922,76473561182725833756418252),(923,139104530301141),(924,15790989454925808648286),(925,11437526296992653131814),(930,911187042852144603715137839207),(931,132505110683753),(948,684627416971264024),(966,1121513959321968695),(982,14765711567),(992,14020088512500852293692),(999,1745104),(1000,1121529913046163637),(1002,1085497266528559277),(1003,837749804301860922),(1004,932356186828955793),(1006,7505368051775523558423482646446162),(1007,927821796849270862),(1009,1135006073687965820),(1010,981864992377716826),(1011,114363102478407),(1012,623996742093032377856596467912),(1013,623996742093032377856596476104),(1014,11585118278274758623261),(1015,76171182131347190535807180),(1016,12215066743),(1018,9187573052624927908041),(1021,16980336848),(1024,139104597409992),(1025,8966203116541158547657),(1026,132506990485703),(1027,2596450522304369832751454587535386),(1029,232760536037143348928926007322),(1030,8892375600151817486536),(1037,74962293182699961126068424),(1097,6125867125761139764113128326291470),(1112,8855301942176215605295),(1113,126457662546031),(1114,14228791499),(1115,108203325463028289376108614),(1116,1139544311153000629),(1117,8486488679886492393677),(1118,3383655),(1119,1139540462862344379),(1120,2596420795723315028180265773383694),(1121,932357836364963985),(1122,3449209),(1123,316949224417000704401566269488),(1124,3088753),(1125,1094503917638443206),(1126,3383599),(1127,1693419988130340967),(1128,15237587132714522099806),(1129,15532735037344119160888),(1130,9298276039463033012434),(1131,13245307242607689850936),(1132,4464634545523806453830),(1133,3481959),(1134,73450951463264431981879470),(1135,4501550553319300980830),(1136,1058466873409683663),(1137,9150666051479267770566),(1138,116562125701262),(1139,3383667),(1140,3547423),(1141,91277958128501720202207274),(1142,9039999100585275711690),(1143,309519165923712734181814820878),(1144,128657491705979),(1145,136353804632183),(1146,136354878374007),(1147,14020088508102268911676),(1148,65894353330339971014918343),(1149,104576031414278396255133725),(1150,76473708761179823231574216),(1151,9298276039463032791218),(1152,133605831188693),(1153,94905289007684416478355482),(1154,37783396483988588098682928),(1155,837771247731761298),(1156,104576695564619044209549341),(1157,11843359167465380003882),(1158,133055269232695),(1159,14765744282),(1160,12952387614),(1161,117657543196806),(1162,91278068840486961401700366),(1163,132505044336838),(1164,2231297813310500709274872139038734),(1165,3449143),(1166,2535603290470436059051997159424048),(1167,3383643),(1168,1135026965348048954),(1169,14698602704),(1170,3416379),(1172,1134987379708313724),(1173,864771402066083904),(1174,13355929156955920621615),(1175,9335169527061300281544),(1176,121510733422799),(1177,1040449725382910154),(1178,15495841549746455822430),(1179,14765646029),(1180,16980238489),(1181,16980353224),(1182,139102583464014),(1183,16980336794),(1184,3481903),(1185,2596420795723315028180265773350926),(1186,16616688732438838669006218255830958086),(1187,16174973137),(1188,981897978665754648),(1189,117661569892447),(1190,16980246728),(1191,3383607),(1192,11585361489697134043162),(1193,139102919491794),(1194,626472622208433566263493066932),(1195,1802441),(1196,2596450522304369832744856712429582),(1197,3547439),(1198,15975375790182915948558),(1199,1117010368218447929),(1200,139103053766856),(1201,3416445),(1202,114852675792886374056296508),(1203,1116992773750186014),(1204,111225640025577860217970735),(1205,1116998272918937664),(1206,2580791),(1207,2474746143630839399212046044315670),(1208,1139547611231699122),(1209,1094504467595583658),(1210,1134993976173994014),(1211,136352327803005),(1212,136353804197953),(1213,136352327802993),(1214,16175038669),(1215,411108621372640780359894034294803536232462),(1216,1135039057694302232),(1218,954877484105007302),(1219,133605831123122),(1220,927837191353917486),(1221,119861130018911),(1222,990912328639307915),(1223,1080992564033478686),(1224,1053955573106466846),(1225,1134992872366907451),(1226,990912328639324365),(1227,927847088032440384),(1228,1117012564959494239),(1229,1117005967889727583),(1230,117570471193471488694116358),(1231,132505111175335),(1232,9150670557827942449320),(1233,16174882992),(1234,3481969),(1235,1094492920239800467),(1236,1139539913106604205),(1237,1135039063399211180),(1238,3383659),(1239,1040445877024571527),(1240,16980582621),(1241,1116994424628682904),(1242,309519165923766777377276010522),(1243,36558212231953038683423498032923426858),(1244,3039553),(1245,9298244509318241452204),(1246,112132592644706963880214608),(1247,819750800968704143),(1248,91580484731311107074310191),(1249,2393596696966530735344992666304526),(1250,121510196502728),(1251,2028404384168011861222355525255174),(1252,113648066997780350145314872),(1253,9298275992726473170974),(1254,3416435),(1255,3088755),(1256,13909651240785245822998),(1258,916113412504594915006008148018),(1259,767575416983984530644435132466),(1260,2580783),(1261,1116976274834137143),(1262,9150422825756194070571),(1263,132505379938511),(1264,132506990485680),(1265,1040449725516660871),(1266,91277699838055891182370830),(1267,7600923318221502128187),(1268,3121467),(1269,129207784136843),(1270,71032730817082911062605983),(1271,13872496541113814605880),(1272,1139543212648317098),(1273,111834677768453349784174642),(1274,4193041035009162585786925387797459742690312240),(1275,2474746143630839403718395256160282),(1276,1139544862318485724),(1277,7084261359569871495198),(1278,916112505662629218849355423799),(1279,1139531116342493384),(1280,136355885498548),(1282,2974011),(1283,139104060407989),(1284,11585073225236054728730),(1285,2474726350796528145211181693747226),(1286,3416427),(1287,2974007),(1288,1139539913039519898),(1289,139102986403949),(1290,2596450522304369832751454587600938),(1291,1085497268072218825),(1292,76171477315286115515269330),(1293,132506722140336),(1294,9298248997517256466510),(1295,4612231017211601076280),(1296,1058466323049865370),(1297,792357796324009019919118565424),(1298,9298276039463032750258),(1299,16175038671),(1300,9150449786876590481433),(1301,14430077128),(1302,968389382498779286),(1303,968391031765778567),(1304,7084252354570109820987),(1305,1094504467595583690),(1306,21270183535852147381282395326098374704),(1307,1094495120404078731),(1308,73450914556265487358607560),(1309,3449191),(1310,954878032853188672),(1311,8855274911783164182555),(1312,132506990534832),(1313,114363102093451),(1314,9335169527060293624013),(1315,14832853192),(1316,120410617741466),(1317,8634058125577939419334),(1318,1085485721589465289),(1319,118211594215559),(1320,14832730312),(1321,1810641),(1322,2040012),(1323,16980353239),(1325,13893214406),(1326,1058466322915647686),(1327,120410617389210),(1328,14832853207),(1329,139104597270716),(1330,118211594494102),(1331,124826092412252982841327666),(1332,14765629585),(1333,316949526759199150936802705464),(1334,1058466322848104590),(1335,127007620407462),(1336,139104597278893),(1337,8634067138824709456076),(1338,16980582608),(1339,1135037413930541228),(1340,13356005721448725102666),(1341,109412682498185),(1342,1121528813870252208),(1343,1671321),(1344,120960976576587),(1345,224308023345251),(1346,9298244509318241820880),(1347,1121513966771503206),(1348,702645114417438744),(1349,1040449725517127830),(1350,1139543212648267957),(1351,1139539913509396685),(1352,936862535235395729),(1353,1099011914909311159),(1354,601711705544260172884920885287),(1355,1085494518957400233),(1356,15348267597156779409502),(1357,8744747586222053105812),(1358,124524082349806706056069180),(1359,12802616914984861286494),(1360,981899631557959818),(1361,1139544311555875029),(1362,9150666051479267508390),(1363,8634067138824441004232),(1364,9298276032309361516649),(1366,2596450522304369832750904227741722),(1367,9003105606939157643476),(1368,2596450522304369832749255295909910),(1369,1139544311555596466),(1370,114363102478471),(1371,282281160218219458583758716934),(1372,1802321),(1373,15975411822828426936342),(1374,15643415502336132235358),(1375,8707921672960638042284),(1376,1139544311555612853),(1377,73450951463264431780536494),(1378,13758603409),(1379,1085496717980950733),(1380,15906504909),(1381,7674768884196946591880),(1382,1040449725516931207),(1383,8892371093253520957623),(1384,94905289007702009469853725),(1385,968389932321726666),(1386,108203325476542386793103430),(1387,114852565094406981989916701),(1388,1121529913046130869),(1389,9150639029324163661929),(1390,1116991675178483832),(1391,851282595832750218),(1392,1040455772629491847),(1394,136905372836075),(1395,1139547611231781084),(1396,129758143275051),(1397,94905178255162380384550943),(1398,127008761258150),(1399,73450951463264434129682638),(1400,129207314825421),(1401,139104396075209),(1402,856691383371008016592122011674),(1403,1139544311555645621),(1404,8929215044004330766538),(1405,1090000317138518221),(1406,16175038676),(1407,9298244509316631068873),(1408,6369280803736156874078517545369659),(1409,7626502960197445134178155145658417),(1410,1135040161366614133),(1411,16175038679),(1412,1139544312226742453),(1413,1085496717980852429),(1414,9298244509318174605513),(1415,1139532216122196063),(1417,896305464738879200475201789994),(1418,9335110968169972957372),(1419,74055340518534861861535948),(1420,2596450522304591288283421685301330),(1421,1139543212648366292),(1422,1135039612953878729),(1423,130306826453197),(1424,1139547611231641815),(1425,14832820381),(1426,986403230916870298),(1427,73148683047312037466726602),(1428,1139540462795235515),(1429,11585037196439035658266),(1430,1035945575999725770),(1431,129207314849999),(1432,1089991520709894349),(1433,1058462474557808840),(1434,8670987639222433071242),(1435,1058470171206344843),(1436,124806650757288),(1437,14832722120),(1438,1117024664487215302),(1439,1099011914909573335),(1440,13960315080),(1441,995413729243398294),(1442,1121529913046393045),(1443,9298244509318241714379),(1444,9187564043225576104141),(1445,1058460275534569670),(1446,8634058129426297249993),(1447,5111781311226121239401238533570702),(1448,851282596369686674),(1449,1085497268072095913),(1450,1139543212648112304),(1451,133055538421906),(1452,711654507393826841),(1453,130306356682952),(1454,911162559004888583535002779696),(1455,16711819471),(1456,139104395944143),(1457,1139544858761240749),(1458,604188190085740745701538537577),(1459,74962367014719950362837190),(1460,1139531116342476954),(1461,7505115548278825726668077567270967),(1462,9150404751430072582169),(1463,1094503917571096746),(1464,1085481323207401670),(1465,940873120095352194018654511133),(1466,968387729405624455),(1467,14832697501),(1468,15975375790182915981326),(1469,8966135548799832473746),(1470,940873120095352198417707663405),(1471,1094498968963571890),(1472,1094498968963571893),(1473,73450582456316567458594962),(1474,8523413684433464967302),(1475,810742502202212376),(1476,130306960687304),(1477,986406529988247702),(1478,986406526230118547),(1479,1085489020459942064),(1480,235226743528457478738983337998),(1481,127007486189734),(1482,1040455773166624934),(1483,10671087680),(1484,986402131404865678),(1485,69823804979453883109982342),(1486,111829918476951087208980562),(1487,6862837375892594237487),(1488,5829819707764255350814),(1489,2596450522304369832744856712462374),(1490,93696104969681552993083430),(1491,16174940336),(1492,56220437682920204058239037),(1493,2596440602763943594268512651444262),(1494,13060772240176380764199),(1495,2474726336590210810608000522567694),(1496,1035914783298019358),(1497,1139531115805270173),(1498,111228886720091576758796336),(1499,1094501713648107550),(1501,16711909583),(1502,128656685785135),(1503,981870484633411611),(1504,837768498281513018),(1505,1094503917571063974),(1506,1094503917638443174),(1507,837755296490397713),(1508,1139543212648366256),(1509,224308023312483),(1510,1010195646232350740450671951938),(1511,55500015417953798553689371923616022542),(1512,1035926881885814886),(1513,112712559599764),(1514,1139547611231781052),(1515,9335151511563211866284),(1516,1135028616763613340),(1517,138553096478876),(1518,8633787863964255625246),(1519,819734300642762777),(1520,14228791441),(1521,9187577554575019221164),(1522,111225898279992691584794671),(1523,995405479415865374),(1524,911162559004888583535338512432),(1525,93696104969681552993083414),(1526,1089990967195295774),(1527,139104060244156),(1528,1121528814205984944),(1529,711654512695713822),(1530,8633913996085943459883),(1531,102814940921886),(1532,1139544862318485692),(1533,8043492043707663343646),(1534,856691383371008017142481805338),(1535,810742502403670154),(1536,990912328639144093),(1537,16108036281),(1538,124825538748690652589318155),(1539,8486430115490425069607),(1540,1085495067438088337),(1541,133606435250377),(1542,118208103432216),(1543,1094495120403939478),(1544,2596420795723315028180265773383718),(1545,5030631863957386563715866889134251),(1546,128658296397871),(1547,68623870031030904466285700242878095402),(1548,75264524642109965081100456),(1549,14905496164052754554914),(1551,136355549028417),(1552,109412398870107956040917039),(1554,1117027412125221016),(1555,9335137998013805895825),(1556,9298240006267967209515),(1557,222109000056931),(1558,123617129618052973334986786),(1559,1040455772965273766),(1560,1058470721364090935),(1561,7896143326083191816330),(1562,70126220951324129169359015),(1564,1121530463808970936),(1565,963856086123929627),(1566,132506990280849),(1567,1121517267856900191),(1568,132506721845393),(1569,1058463573800632415),(1570,40379884637282589030342551951096135736),(1571,121510061908113),(1572,10537345169),(1573,14361829407),(1574,14362869918),(1575,36225803712021881536044341324455305266),(1576,111225898279992691517825041),(1577,8966135553199758000274),(1578,1753263),(1579,117651703848987),(1580,1035948325181448397),(1581,2474686722508953642401609564733454),(1582,963137299869344482792256454666),(1583,14027448473),(1584,76473524199154695452033181),(1585,9335137998015349260457),(1586,9335119972066732761147),(1587,9335137998564434337968),(1588,15906513049),(1589,16980345020),(1590,963875885588619321),(1591,16712081628),(1592,14765203601),(1593,1139547611231649980),(1594,117657944973341),(1595,133055269265467),(1596,9335016377732847534248),(1597,16174678161),(1599,132505513885712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cd460989ab166d 0x99c5b78a3315da 0x78c43c8153094a 0x25043fe881713ca) (w 0x2a644a58c430d26 0x220431485e3124a 0xf40ed88f31106 0x1d4a133c82f18aa)) (q (w 0x16c02e83c107b6 0x1ef43fe8c4304ce 0x178c4928a991296 0x23cc44188810c52) (w 0x20bc62a803d03b6 0x144c520887c84cf 0x2bf443e429b8a22 0x161c0ff83fb099b))) (q (q (w 0x126c2c7859b08d2 0xa6c0b985fb0bfe 0x77c0f181f902aa 0x18a43f0887713ca) (w 0x1a3439186931282 0x21f20b9c5e3058a 0x11a452388f7046a 0x1743a983db0932)) (q (w 0x99c43d817300b6 0x1c8c54c894b1316 0x205c162868d124a 0x31540ed85e30ffa) (w 0x20bc01e87bd18ae 0x220c440862911e6 0x2f4c28b853a82e7 0x96c0a6814f1586)))) (q (q (q (w 0x23fc2c48a25064e 0x13e40be8879094a 0x1ff43f0887710aa 0xb8c17282d90ae6) (w 0x18dc0b982e70f36 0x28ec313895b102e 0x18a45568221126a 0x23cc44185e31102)) (q (w 0x1ef462b8c5503b6 0x25120bec82f007a 0x25fc03180670bea 0x1c4c506817d10f6) (w 0x2ab4324895b0d12 0x1ce431388d11532 0x205c3f0887710aa 0x31540ed85e30ffa))) (q (q (w 0x18a447987bd18ae 0x5cc17182e51102 0x5f601e882f1106 0x17412dc8ef10f5) (w 0x21f43a98b2f0416 0xf1c1ec83db0cce 0x252c4c584750932 0x5cc173879b02fa)) (q (w 0x220c62a87fd105e 0x129462241738f7a 0x165408c887904c2 0x15cc3f0887710aa) (w 0x1ce4324819f10f6 0x18a42f187190442 0x9d453f85d682fb 0x21943a9829107a6))))) (q (q (q (q (w 0x1ac02e81d7128a 0x1c640be805b00ce 0x205c3f0887710aa 0x21ec0cc819d18ae) (w 0x178c3138689033e 0x2d462e417d8c52 0x4640eb827684cf 0xacc2d1863904ce)) (q (w 0x1924344817d05c6 0x21dc42a87390c4e 0x315c2f188170fc2 0x5f60cc819d0c52) (w 0x1bdc2ac83c71659 0x21f426a84bf117a 0x126c288815b066a 0x143c285887918b2))) (q (q (w 0x252c4c58c4316de 0x65c0cf887b02fa 0x2204479862902e6 0x1ef444187fd102e) (w 0x20bc62a803d03b6 0x7e40ad8a8682e7 0x2e9a0bec1df03c6 0x1740f387530436)) (q (w 0x18ac43e817d066b 0x1a4c49289411532 0x256c4bf45038f7a 0x14ee39c86270c92) (w 0x4642b1c4470bad 0x19dc2fac6490b2b 0x14ec315817d0c6f 0x2b1452a417d902e)))) (q (q (q (w 0x5f402e87530a77 0xb1c16282e70f36 0x315c2f188170a06 0x25040f1417d8f7a) (w 0xb1462d869304de 0x192413682c68a07 0x78c3388677124a 0x140c17282e304d6)) (q (w 0xe5c52a426b8bc6 0x1d4c1ed83c10932 0x16c035805d10ca 0x21dc42a817d04d6) (w 0x1ef462b88170fc2 0x2eec2388a5482fb 0x5f4135c94b1316 0x9b62fa873882fb))) (q (q (w 0x1b4c37084a106b9 0x7e41018a870c82 0x15cc3f0887703c2 0x5544a2435d8b8a) (w 0x140e0cc819d02b2 0x18e447482670231 0x21541ae82030dbe 0x80e0f087e110ee)) (q (w 0x1d4c1f48ae50ad9 0x140c0f081f90406 0x88c136862b10fa 0x205c3f0887710aa) (w 0x6640ce8c570bc6 0x1a52101c19f10f6 0x315c2f182c30bea 0x9b431b820284db)))))) (q (q (q (q (q (w 0x2a5428b420398ae 0x56c43e8879150e 0x246c39c82770c56 0x158c08c86550c92) (w 0x178c40b82030566 0x67c43d87bd18ae 0xf40ed817302fa 0x31543fe882f1106)) (q (w 0x9b61558a548407 0x29521aec8171862 0x174432875307a6 0x29521e9c05b00d6) (w 0x262c6218b6f18b2 0xd741e982031296 0x5f40cb819f10f6 0x1ef444187fd02e6))) (q (q (w 0x20bc62a803d03b6 0x238414d887a82e7 0x1f042fd83ed08d2 0x1a3438387230af6) (w 0x2e4416081f90d22 0x5f631482290bc6 0x1d4c597820b04b5 0xf641ed866710fa)) (q (w 0x1e6c23a8499078e 0x29fa0bec17d05ce 0x1ddc24c820388e2 0x3b43a9829307b6) (w 0x5f408b811500ba 0x2c14343894b1316 0x1f8443b88550c52 0x8a448687bd1106)))) (q (q (q (w 0x175c5f540ed90fe 0x56c11782850552 0x246c0ef81e303f2 0x205c34986911282) (w 0x8d434583c082fb 0x1ac1e981e710ca 0x315c163817d00b6 0x1ef444185e310fa)) (q (w 0x1a1a0bec8170452 0x22040be862b04d6 0x1f8443b885501da 0x8a448687bd1106) (w 0x2daa076c81710fe 0x178c49a84b70e0e 0x220c314890d10fe 0x11d4593417d960a))) (q (q (w 0x126c0b482e70f36 0x310c285850f0a22 0x2c140be894b1316 0x8a448688830c52) (w 0x315c38c416990fe 0x1652117c7bd02fb 0x1ce4324822f0572 0x24343de88830bc6)) (q (w 0x96e40b887f0452 0x17cc2bc849b04d9 0x194c49289cd0586 0x178c12d8c570b2a) (w 0x21fc114890d1106 0x65c0b4888107a6 0x3b40cf887b102e 0x96e3fe87bd03b6))))) (q (q (q (q (w 0x96c4c58afb14a9 0x67c43d81691102 0x76c0b980ed032e 0x31543fe8817105e) (w 0x67c50a40ed807a 0x2a0c0ab41698a92 0x55e11389450c7e 0x5ce24c848714a9)) (q (w 0xf601e830d01d9 0x261a076cbc910f9 0x27844ef8bef11ba 0x148c2528ac30ada) (w 0x153c43e887b10ca 0x31543fe85430a92 0x242c18f41db807a 0x21f20eac1d503b2))) (q (q (w 0x14440fc820917e2 0x21ec0cf84fd03ba 0xb3a0ecc49b094a 0x15f212dc8171862) (w 0x1c3c24f8579081e 0x9ae31c86410cc6 0x132a136c4a5059d 0xa6e25285891392)) (q (w 0x122c0ae84e50b61 0x2194291860f0c16 0x15242a7887d10f6 0x19fc39d42cf8a86) (w 0x1cea1aec15b12d2 0x11fc50943d38d06 0x384021887509fe 0x103e18687bc81c3)))) (q (q (q (w 0x34420741138226 0xc9c17f848b8f36 0x7e40898275050a 0xb1425bc1dd03c6) (w 0x3b228bc15b0a9a 0x13040fc84d309aa 0x153400b801b03c2 0x7840fc8bc88037)) (q (w 0x134c26a801910fa 0x1b4c25084bf0986 0x55c00d8275185a 0x21ec28b819d0332) (w 0x15343f0887710aa 0x12dc595401982b6 0x6c4e340ed833e 0x9dc0ce81990512))) (q (q (w 0x215416085a304e2 0x12860ad87e110ee 0x21ec25082290031 0x256c3448a3b01da) (w 0x189c49a84e1124a 0x3b62a6815b1532 0x31e2167c2ff059d 0x29bc50b44a185f2)) (q (w 0x1454307887d02ba 0x1b440a8892d0a22 0xbfc070863d128a 0xa6c162887b0916) (w 0x884113825f0a06 0x15cc3f0887710aa 0x5540ac815310f2 0x134c2ad887c8917))))))) (q (q (q (q (q (q (w 0x25cc26589f10a22 0x164c2bc44b7894a 0x13063688143093e 0xf8a270c0db081d) (w 0x148c2b689e108ee 0x7fc0fe887d0ea6 0x18c20741fd83f2 0x21f429189a087c7)) (q (w 0xf8c4a28175040a 0x77400b81f903fa 0x1f8443b885503c6 0x56c13a815b096a) (w 0x5e00b894482eb 0x2dbc5cc80511669 0x16c03588650706 0x2f8a0fec4a50ffa))) (q (q (w 0x18c31e43e389d6 0x50c207806380ce 0x6640ee4067840a 0x10455b45158376) (w 0x6f427484ff125a 0x163c58145178376 0x104305852109d2 0x24b428085110726)) (q (w 0x190433186f302a2 0x21ec28b89450c72 0x89c159825f0536 0x21dc42a82210446) (w 0x21e416c85f10fc2 0x15cc0aa815902a6 0xce42d2860c8083 0x37c43a8a8f12c2)))) (q (q (q (w 0x12941868aed0f7a 0x173c2aa85208ac7 0x182c31f858f0de6 0x140428883930086) (w 0x1e6a1c9c5f1125a 0xe4a290c0d701c2 0x13a428b863f1796 0x215413981130126)) (q (w 0xe4e16c85210fc2 0x1f8442a84e10a2d 0x1a6406a82ee89c3 0x138431c86610c6a) (w 0x21ec29083930512 0x21dc42a8aad0ac6 0xb6418e85f10fc2 0x256c54c8a0d10f2))) (q (q (w 0x24d446286270d12 0x12dc43d40d58ae6 0x3540cb819f03a6 0x2a6450688790082) (w 0x24d4462862712b6 0x5640a988d10dee 0x148c2b6404182aa 0x21f43a983e901ab)) (q (w 0x74e0fc8209040e 0x22f40ab801b04e9 0x6740cc88cd129e 0x74c18f8c110d3e) (w 0x1f8443b885510f6 0x6e0ad854d0c62 0x1264047836d1275 0x1f3c5c7415780b6))))) (q (q (q (q (w 0x81c63f887c86db 0x67c60881f90412 0x56c2a686310036 0x6d40e9859c8727) (w 0x8a41c944e19756 0xe4e0ad863109c2 0x133228bc2090999 0x233446286f713ea)) (q (w 0x169428b81dd0ce6 0x8a4159887f0c1a 0xb640ad854d0c62 0xe4c16f879b0912) (w 0x148c1ae887c899b 0x12621aec60f0a22 0x21f43a9852187d2 0x7742aac209040e))) (q (q (w 0x25041ae887b033e 0x1224266873b0d0a 0xe4c16c82df0f36 0x5a1aec54d02b6) (w 0x173c13a887d09be 0x163c4a788c513e2 0x1a8c0cb819d0332 0x250c60885890d3e)) (q (w 0x21540e984a5063e 0x88431887e110ee 0x253200bc22910fe 0x1d4c1f4856f09ca) (w 0x7e4104820710fa 0x21ec0cf8c110727 0x21fc0ed8631002e 0x257c1ae88790452)))) (q (q (q (w 0xf444088f31086 0x20bc40b8c550ffa 0x74c175829a802f 0xeac1ba42eb8c62) (w 0x24b4280851908a2 0x18fc36886b302a2 0x234416289450c7a 0x1a7c34689ad180a)) (q (w 0x89c114831f1182 0x192c06b82c486eb 0x24ec63086eb0f36 0x14c427284e7125a) (w 0x5442b6856f0a22 0x1d4c4a2866307d2 0x81c0fd820110fa 0x21ec1ba81f90412))) (q (q (w 0x5640aa850305d6 0x21fc0ed801702a6 0x215411082290446 0x21e431887e110ee) (w 0x23cc421895f06ba 0x31543fe803d1102 0x21fa00bc82f102e 0x66431e84c1096e)) (q (w 0xb040498197033a 0x239c4d282730586 0x1a7c352894f0d1a 0x215443d81d3063e) (w 0xd7443c87e110ee 0x7540aa815902a6 0xc7a06bc63109c2 0xb04346869f0726)))))) (q (q (q (q (q (w 0x18c400b80d7033e 0x210c4af835d10f2 0x1ff401e888111e6 0x5e417881718aa) (w 0xd7443c85290569 0x1ff444088f312be 0x18342d2860f18aa 0x210c16f879b0912)) (q (w 0x8a443f801705b2 0x35e01e882f102e 0x145c0ee88d30ce5 0x234c37341fb8c62) (w 0x5441c9c92d0403 0x7ec0aa86390cc6 0x163c2d280d710f6 0x76c307860d0a22))) (q (q (w 0x21dc11482b310fe 0xd7443c86310fc2 0x1ff444088f312be 0xb7416c881718aa) (w 0xb7c3cd848905b6 0xf4421882f002e 0x12942d28c2e81af 0xeae284857883f7)) (q (w 0x198c24f81fb10fe 0xf4c0a981550c72 0x21e431887e110ee 0x15720fdc58f10f6) (w 0x114634289a51572 0x2bc25bca7f0eed 0x9cc0ac81430c7a 0x674228873b0b46)))) (q (q (q (w 0x14a443e854303f6 0x183c30685110a46 0x21dc42a887b03a6 0x12241ae86310fc2) (w 0x7ee2aa83d2815f 0x283404980e10c79 0x215454c8ab1155a 0x163c1c940e18fc2)) (q (w 0x544307860d0a22 0x10e21c9c6310ae6 0x80427f4451944e 0x163c28889b706e2) (w 0x21f42288a630c1e 0x122430742018912 0x13362eb87bc88a3 0x112c20d8a9b0a6d))) (q (q (w 0x12644ab839f14fe 0x21fc100855108a2 0x13e41ae86310726 0x23cc2448549033e) (w 0x198c07088171102 0x5640aa81430c72 0x2bc2a4819f03f6 0xb6c3cd848901ae)) (q (w 0x5c16c82dd05be 0x21dc421895f0c62 0x1ff440b882f0fc2 0x23cc440803d18aa) (w 0x15340ed8878802f 0x103a057cc550ffa 0x249416280d798ae 0x44c13a40e18ce2))))) (q (q (q (q (w 0x189c4928689058a 0x1cdc4a341139532 0x25120edc52301aa 0xf6c432806900ca) (w 0x82c102875302ae 0x7e40ed887d03fe 0x215407081e303ba 0x8a443f87e110ee)) (q (w 0x2a3c186898a80cb 0x261c389833911a2 0x21e4252829b15da 0x55e43f815302b6) (w 0x14ac30181830cf9 0xa6c4b98ab30b12 0x3b44628879094a 0x3b640b887f126a))) (q (q (w 0x8642508b090cf9 0x60e29181db042a 0x253c34688bd0031 0x310a00cc229119a) (w 0x21fc43c8b6f061a 0x6438989ee83b7 0x3b40c1887d03b6 0x21ec0ab8065032e)) (q (w 0x205c114887f0442 0xb144b682748033 0x44c3de8115022e 0x67c07081e3061a) (w 0x2834462848a80cb 0x21fc54c8935124a 0x1d4a070c15b0452 0x24e43bb81ef024a)))) (q (q (q (w 0x3b63de894b161e 0x1940708113861a 0x2caa00cc8170032 0x196338892501ae) (w 0x21943a9836d03dd 0x1ef40f3806b00ba 0x78c0ee830d03f2 0x316a032c19f00ca)) (q (w 0xc343de8c57066a 0x315c0358c5a81af 0x19413480d681c3 0x21f40c1887b033e) (w 0x21fc00c86190c5e 0x77200cc8170452 0x256c28a81e300ce 0x1963f0887710aa))) (q (q (w 0x1ef44a589390bad 0x24f42eb4067861a 0x9d418687bd00d6 0x205c4ad868903c6) (w 0x298c2c785d081af 0x189c18681159316 0x10206bc0d70e3a 0x21fc06b815b0226)) (q (w 0x8a400c82b305b2 0x169457e40d7902e 0x44e0e1893b0c1a 0x47c031869b05dd) (w 0x1a144a0851503c6 0x21543bb85d704ea 0x17c420788170fc2 0xb64089831d11e6)))))))) (q (q (q (q (q (q (q (w 0x139410c856e822f 0x169c4a383390cfa 0x1834298852f0b4a 0xd8426741578c1e) (w 0x21e40ab893b09ca 0x21f408b815302b6 0xb6415980d70c5e 0x88c47988810032)) (q (w 0x205c114887f044e 0x1ef44a580e08033 0x38618680d790ca 0x45e14987771272) (w 0x1ef44a5865b0231 0x2514034830d02af 0x45c0ce8199057a 0xa443f0887710aa))) (q (q (w 0x1ddc49c886504c2 0x67c07040698526 0x18bc43e818310f6 0x984114887f00d2) (w 0x1a614987771272 0x252c31780650c4d 0xacc089830d10fa 0x1ddc49c806905b2)) (q (w 0x2bc00c829304be 0x8a4111822710fe 0x31543fe8817105e 0x5c4798881007a) (w 0x8401a83568033 0xa942738195099e 0x24e408984a10432 0x842eb840e8043)))) (q (q (q (w 0x19c54c862f10fa 0x56c48d887904e6 0x6d4348892502a6 0x27da010c8170582) (w 0x8bc62b81db02b6 0x18bc18685730f7a 0x67c43d818310fa 0x8640b8021032e)) (q (w 0xc343de894b02f9 0xd614987771272 0x35c035826503c5 0x1a4c18689410f7a) (w 0x60c43d819f0582 0x219401a862f10fa 0x8414987771272 0x4543134021902e))) (q (q (w 0xd64a786890e26 0x9cc0ad80670081 0x106010881704e2 0xb64020830d0069) (w 0x175c38240358042 0x67c207881718ae 0x21f40c1811310f6 0x8416c80350c5e)) (q (w 0x189c132895c806b 0x1ac0fc862f02ae 0x252c193887d18ae 0x24e408987bd10ca) (w 0xa141498777061a 0x2bc01082d9006a 0x31543fe8817105e 0x5c4798881007a))))) (q (q (q (q (w 0x31d43cd40218032 0x21e443282cf1272 0x130201ac54d0a9e 0x168c138863d02b6) (w 0x2d40cf819d0332 0x2ab44e68689016e 0x10654c86271562 0x318c27384ab0995)) (q (w 0xa842d9867c80cb 0x19603284a1064e 0x914033c2670c71 0x77c33e819d0332) (w 0x1940fc8219042a 0x1a649c886500d6 0x246c43c82730bae 0x54c0ad81551282))) (q (q (w 0x28244fb86930d22 0x3b4020862f10fa 0x21fc3de803518ae 0x21dc3f0881711e6) (w 0x27ca06bc88110aa 0x148c4f8860b0936 0xb1c0cb819f10f6 0x21e2070c925139a)) (q (w 0x54c0ad85d700d2 0x1a042d1827104e6 0x35c16c80e10ce2 0x3b4020862f10fa) (w 0x21543de803518ae 0x220440b87e110ee 0x1ad201ac87f11e6 0x106239849918d2)))) (q (q (q (w 0xd63fe830d0069 0x55c0ce819900cd 0x1f8443b8855155a 0x1ef4035894b0a9e) (w 0x664256406790ca 0x1c1c0f18579033a 0x1a4405b80b51282 0x1a6161896f0d26)) (q (w 0x3840fc867103c1 0x1a603482d9064e 0x194329832101c1 0x56c13288790232) (w 0x172c43e806902a6 0x315c03580670c5e 0xa1443f87bd1296 0x21942a782910512))) (q (q (w 0x220414987771272 0x640108035061a 0x205c41788f3002e 0x5e01e8c550ffa) (w 0xb7c63984890f35 0x31b43bb401985b2 0x8642188170516 0x21ea01ac489121d)) (q (w 0x21e41ba806584da 0x30440ad815902aa 0x205c3f0887710aa 0x136c358834080d3) (w 0x251431f84bf0986 0x9d40ec80b310f2 0x6740cc85031286 0x89c4b8849b00d2)))))) (q (q (q (q (q (w 0x1f8443b88550442 0x22f44a788cd102e 0xc7c34f88d1135a 0x67c032887880d3) (w 0x1a45d582c102b6 0xc7c34f868d102e 0x96c2ce8c1680cb 0x205c18f869f00ca)) (q (w 0x29d41f4875280cb 0x18cc43e80698262 0x84223877700ca 0xf441780af0032) (w 0x1ff44218017075e 0x113c1f9401998aa 0x127c2bc857d0b2e 0x18fc13586d10d7a))) (q (q (w 0x67c0ce81990c7a 0x2fac50482c10126 0x253c34688e711a2 0x56c0ac815503aa) (w 0x8a418f8bab0d3e 0x18442d680aa8043 0x2f4c1d0839f0132 0x5cc52a8447087a)) (q (w 0xb6416f879b0912 0x111c034877680cb 0x2154010863310fa 0x17142f887e110ee) (w 0x19440b87fd075e 0x6443f890d0f1a 0x315440b882f1086 0x295200cc017007a)))) (q (q (q (w 0x128433e8bd50a6a 0x8f2010c2a3054e 0x25c45578587080a 0xbe425084eb094e) (w 0x12144008c730a52 0xcfc52a8443087a 0x5c01e859f0042 0x2c3c5dd40218032)) (q (w 0x111c2eb8ab11296 0x8a40fa887d0a86 0x30fa032c7bd102e 0x150c627871908e6) (w 0x205c11481f510fa 0x29d2034c7bd18ae 0x19c092875307b6 0x92c2238777051e))) (q (q (w 0x205c114806500d2 0x2192032c7bd18ae 0x1ac244875303de 0x47c08c879b024a) (w 0x192422387770bae 0x315c40b8a090d2a 0x19603286190f7a 0x19416c842714e9)) (q (w 0x8443f890d061a 0x205c41780170032 0x5e01e8c550ffa 0x304443c815305d5) (w 0x184c11082bf0036 0x17a443f861b0c3a 0x662f6887b03a6 0x12944f68a8f0de1))))) (q (q (q (q (w 0x1ff440b815b10f2 0x21fc2f6887b18aa 0x17bc43a803d0bd2 0x2eaa00dc82f002e) (w 0x74c30d86130032 0xf4a00cc5ed10f6 0x6c00c82b70576 0x205c440895f189a)) (q (w 0x21ec42181d30c3a 0xf441780170bda 0x295200ccc550ffa 0x86573801b8a52) (w 0x21fc2f6887b0032 0x21d401e84730bd2 0x6641780170bde 0x17442e9858f16c9))) (q (q (w 0x7f443c406590fe 0x23a4344897f02ea 0xafc032871d12b6 0x31543fe88170442) (w 0x187c30d861d0c26 0x60c43e85ef10ea 0x17b443d85e910fe 0x6462b8881002e)) (q (w 0x8f2033c82f007a 0x163c0508a6305f2 0x186c30985d100ca 0x60c43e85ef10ea) (w 0x21ec2f4887f0032 0xf441780170bda 0x29fc2528a8e80cb 0x9cc4eb85d710f2)))) (q (q (q (w 0x243c032871d0d12 0x186c62a881700ce 0x21fc2f6887b0c3e 0x17bc43a84730bd2) (w 0x20bc01e8881002e 0x22d4476895280cb 0x255c24c87371002 0x21fc2f6887b18ca)) (q (w 0x17bc43a84730bd2 0xa4c032840e80cf 0x19c3bb88171102 0x20bc01e80170032) (w 0x21d443f84730042 0x17b42f785e910f6 0x5e417803d002e 0xc5c3de4019862e))) (q (q (w 0x6600c87bc8043 0x142a01ec3730961 0x21fa032c1bf0392 0x129456040678b72) (w 0x24e2e4855a80d3 0x295204cc4ef0671 0x24ea055c49907c2 0x312c00c40af87ce)) (q (w 0x312c01040199086 0x251c0b940219086 0x276459540b38906 0x221a06bc19f09d2) (w 0x222a070c5df0bc2 0x178422940ed8bba 0x1f1c01f8bb08227 0x17840764115931e))))))) (q (q (q (q (q (q (w 0x177c2ee889e81db 0x151c29e886c822f 0x223c2f388ac82af 0x153443440ed81da) (w 0x2db43b641758a9e 0x28a43b8417d93b6 0x445ff418393b6 0x7262cf8aae836b)) (q (w 0x74e2f385eb113d 0x170c2a6815b12b1 0x153c2a1886c83ab 0x2104030874c83b3) (w 0x7be110871883b7 0x7ee43380d90f31 0x1ea20fec5e3111d 0x222a100c7910b7a))) (q (q (w 0x74e0e988870bca 0x5600680130029 0x7f2117c2550b5d 0x277445041fd8bde) (w 0x17041148718848b 0x9862f287c884b7 0x228a033c0671101 0x386070888f0bd6)) (q (w 0x99618183011781 0x9a63e585bb0f85 0x4400680130d9d 0xa3e0cf8aea801b) (w 0x6340dfc1bf0369 0x1f242e087b28523 0x17042df881c8537 0x20e42f6889e8543)))) (q (q (q (w 0x179445142a3864a 0xbf417c8b38854b 0x22342de8818856f 0xade27582b68577) (w 0xaf60a782f917ad 0x2232162cba10f8d 0x228445787a915a2 0x34448142cf9076)) (q (w 0x22bc3d487cb05b7 0x178c41a42dd9076 0x17b42ef883c85d7 0x20dc0cf889c8603) (w 0x209c2de88ae864b 0x1f142ef87cc866b 0x5340a7821e8683 0x1f3447787c6843f))) (q (q (w 0x67c5d743578f6a 0xdd65cf883686bb 0xe4e436820b0ea1 0x1f2212dc5e904b5) (w 0x7f449043af8bd2 0x17a42f188ac83fb 0x20f42ee883887a7 0x30ec41743d387a6)) (q (w 0x179c2f7883887cf 0x20c42f4888a87e7 0x17bc3b7440f87e6 0x16f4453444f8ef2) (w 0x179c3c144519042 0x17bc40744538ef2 0x148c5a9448b9032 0x98613087c48943))))) (q (q (q (q (w 0xbaa256c5eb17f9 0x16bc4b842eb8602 0x136e2918abe8963 0x45e08b82a51159) (w 0xa9618082eb1145 0xbae06080c70281 0xc062dc85bb112d 0x22aa16ec2dd1141)) (q (w 0x131c2b744df8b7e 0x22a450f88a4898f 0x13be1a78b3c89c3 0x142641e819f1145) (w 0xc0618084df1131 0x2f5a26fc4e1114d 0x27c2c344e196c6 0x135433545158b3e))) (q (q (w 0x14661a788e48a2f 0x183c2da8535162d 0x139c4dd45558c1a 0xc9a2b1c14b0432) (w 0x31dc417457b83f2 0x164e28987328afb 0x22c2191c3230eb9 0x4cc60d459583a2)) (q (w 0x99617a82648267 0x4222cbc5c11749 0x18cc62841098922 0x168e3178be88b3b) (w 0x1cd22d8c5e316e5 0x53c2d945b58902 0x4e609c859a8b67 0x5a22cdc5e31239)))) (q (q (q (w 0x188413141698bda 0x140e09b850284c7 0x2462147c5eb051d 0x15241ae45bf8a9e) (w 0x17262a386fc86bb 0x2b52260c5b90981 0x14fc2d145cb8a7e 0x12b624884ac8b47)) (q (w 0x4e22dac5a50b69 0xb842cd41398966 0x166e60a88928967 0x17221aec5ed06b9) (w 0x2d5c01145c98bbe 0x17ce0e281b48baf 0x1dba2fac0d90f45 0x1dba301c7830bd2))) (q (q (w 0x1d5230ec77f0bda 0x1d6231ac74b0bde 0x18de0cf83250416 0x1eaa225c7cf0895) (w 0x4943bc463f81b2 0x1cfa320c7bf0eaa 0x4843d54649824a 0x19863e687610cb7)) (q (w 0x1eaa33bca890ec9 0x1e9233ec7cd023e 0x31c233fc7c7023e 0x47c32442038406) (w 0x10fc57e46498cee 0x24ec4aa84988cef 0x1a0e1e488ee8d03 0x168e2d188c9119d)))))) (q (q (q (q (q (w 0x22cc44a854b10d9 0x1a962c887868d33 0x19b228bc53f0a2d 0x19fc3c043cd879a) (w 0x1ac6095875e8cff 0xf32359c1250ebd 0x7a41e043cb8796 0x2bc434741e98a16)) (q (w 0x1d2a35ec3ff079b 0x82c34146d3824a 0x1b861ff845e8d07 0x1d043dd83c906ad) (w 0xd5e22c87c5058a 0x1bc63c1811f0f4d 0x1f1a1f0c3e10d1d 0xb6c44f435786ae))) (q (q (w 0x245a16dc7a71072 0x11b456b46f3869e 0x1c1648088d48dfb 0x8b4334800102bd) (w 0x1d02000c1370cba 0x19243c487650256 0x57e1d787b4826f 0x1d2a116c47311c1)) (q (w 0x2c1a1d7c7930242 0xc2401046499276 0x19762f588448043 0x2132334c3f70b15) (w 0x2112387c8490bca 0x118a39ac8290bde 0x2bd4420473b88fe 0x16323c6c849108a)))) (q (q (q (w 0x132202c239080a 0x23f419c404d80aa 0x27c40e085b28f5f 0xe641dd45b389b6) (w 0x1f8652583bd0666 0x219619b83d10f5d 0xfc243ac60718cd 0x277c1de43f184aa)) (q (w 0x284051858c90ef 0x224e25388d48147 0x252a458c3171315 0xfec33348b3862e) (w 0x234e21980209183 0x20bc43e89b50f35 0x125443343e787ce 0xc5c081c1030f7e))) (q (q (w 0x219e28985a2905f 0x2cfc21589530b6d 0x8446983ff1702 0xce41bb8ab491bb) (w 0x31c2188a2f0cce 0xcdc2ba48e78042 0x8446984730d1e 0x21a2476c4a711ba)) (q (w 0x219a434c7c3092a 0x21b450e88730726 0x29a41ab849510d6 0x262443488d31336) (w 0x239c3478471062a 0x129c46e802111da 0x1f1c24a886c86af 0xc5c187835690cf))))) (q (q (q (q (w 0x1d9424a877486af 0x1a3c238897c91bb 0xd5e1ab802111cf 0xd541ff84ab09a1) (w 0x841ab816d159a 0x1bbc1be852c86af 0xd5c35e84a90d1e 0x14b618a830f0042)) (q (w 0x534141830f0485 0x6ba0a6c4f71806 0xc542b6850b00ca 0x53403e8947061e) (w 0xfd4218868f06fa 0x5b45668355099e 0x31c1ab86bd0a5a 0x234c00580090042))) (q (q (w 0x1f0a121c8b1029b 0x1f321abc8850926 0xce2296c88f0926 0xd44517843114b6) (w 0x90c063814d0206 0x2c2eb40c7862e 0xccc2948800829b 0xd4624887548487)) (q (w 0x16322ebc9b913a9 0x2632377c3ff04fe 0x1bbc516813f08e2 0xffc2c68405018e) (w 0x1aa424a87de880b 0x101413f83588ddf 0x10161ff80c70b1a 0x234e3e6849510e5)))) (q (q (q (w 0xffc20283cd094d 0x124c3f243cd8042 0x124c3e344058d52 0x7e40ca47e59112) (w 0x144429a85a30022 0x11403683a7006e 0xdec2c383bf0b1e 0x1094347809f09e2)) (q (w 0x145455186670862 0x1ffc24987b08023 0x25c40088998806f 0x40c1ab80bd1582) (w 0x1f9406380c1080a 0x9fc1e688b1018a 0xef2008c28104f6 0x1b621584250cce))) (q (q (w 0x1b20cac5a50cd1 0x44036c4a7070e 0x31c06084050206 0x461e688b1018a) (w 0xd141de804f0785 0x65433380111276 0x304202810304fe 0xf3445880c5018e)) (q (w 0x10ac04f88d48023 0x124c3b2409f8866 0x27c45841958ef2 0x40c0368011079a) (w 0x31406380c1080a 0x2662008c3cd1162 0x163c24d833b11b2 0x162c2c684290866))))))))) (q (q (q (q (q (q (q (q (w 0x2b4a036c2390806 0x10c41fb833906f6 0xd5c3f2806d080a 0x31c1e688b10022) (w 0x10ac4a685b6813f 0x16342c382310866 0xf344588431013e 0x199c1fb8a2c813f)) (q (w 0x2b2451640c5879e 0x1341de850b0842 0x101404f84a7070e 0x1f941ab80c700da) (w 0xf344588011018a 0x461e6882f062e 0x1b600780f70811 0x31c05e81270ed1))) (q (q (w 0x24e4157409f8056 0x84184809f0506 0x4fc0a4813b0d52 0x10cc06386ef028a) (w 0xddc516409f8042 0x304200865106b2 0x840638473013e 0x10c41fc8a2c813f)) (q (w 0x10c449d8937017b 0x101401081030182 0x136204fc0c7013e 0x4ee26a86230c32) (w 0xc241878ba90055 0x18642c8813b0bf6 0x1b3c49485130c3e 0x1c4213dc0c70e3e)))) (q (q (q (w 0x1b2c355827b0866 0x27c0108011018e 0x9fe1bb80bc84f7 0xd6413f8a610ca1) (w 0x31c13d80c10802 0x124c3e2427b8042 0x824482427f910e 0xc5401580370532)) (q (w 0x8421a81950612 0x9fc29687e506ae 0x266201bc27b013e 0x8413d80370866) (w 0xe0c09e850e806f 0x8b43f7409f8dde 0x3042008af106b2 0x4425480c7013e))) (q (q (w 0x2cd204fc0370042 0x2f41bc830f062a 0x27c08184050182 0x4425480c7006e) (w 0x12c0d340378042 0x12e4c6846507ea 0x1ad204fc473070a 0x11cc211868f163e)) (q (w 0x53c0e68554817b 0x29cc1fa80fd0a6e 0x143405e40fd88e6 0x440108037013e) (w 0x11cc2ba80fc817b 0x31c05e835907ea 0x840088037013e 0xdc010809f0a1a))))) (q (q (q (q (w 0xe140258020813f 0x1a3c010404b806e 0x3f609d86c2817b 0x12e02584710179) (w 0x21ba05ec4230cdd 0x1254435413b892a 0x4ec3e441958f8a 0xdc05e80208277)) (q (w 0x2e744e788ce817b 0x69e219899b0b22 0x31c05e835907da 0x27c46988670042) (w 0x21a40ca80110276 0x164407e404b8096 0x84530804a813f 0x142c294868e8097))) (q (q (w 0xe24239846500a2 0x2f601080370096 0xe2425489eb08c9 0x11f401b804b0022) (w 0x12a405e80370712 0x40a025c04b0022 0x2f602580210f5a 0x3f601084311276)) (q (w 0x8b644584930f91 0x2f42968469013d 0x1f941ab899901fa 0x12c13f8011045a) (w 0x2cda05ec0210866 0x12c08180bd0e06 0x442548021006e 0x13ec37185588023)))) (q (q (q (w 0xde30f86250c32 0x186428989bd1739 0x2804531404b8c4a 0x11cc35a814f039a) (w 0x2f43278536817b 0x2f659884730d6a 0x2d84008c3170021 0x310c57f40fd9316)) (q (w 0x22ec24c8b2d148e 0x3f413dc98b07b2 0x10c43d740fd8022 0xf6421982838856) (w 0x1a3c56483ba855f 0xd661ec84330862 0xd141dd83a30fd5 0xd6400843458fc2))) (q (q (w 0xdac5a340fd81fa 0xd6659683830fd2 0x22cc07ec31701f9 0xdfc07b846486f7) (w 0x1264530837a86ff 0x3f618b80fd0206 0x3f41ef868f06f5 0x290c23240118022)) (q (w 0x1b941af40fd870a 0x1ff4015820907ce 0x144c18783150612 0x21ec1b8805b10fa) (w 0xd1c52e83bd0786 0x11bc23a88830672 0x1264234847308e2 0xd7e008894b1316)))))) (q (q (q (q (q (w 0x2c741a38c4316e1 0x11cc238846f0672 0x252c4c5835f0932 0x269a1afc3170022) (w 0x506255814105d6 0x2d2c0a08b0711c5 0x10cc218868f1676 0x24cc1a783c3009e)) (q (w 0x461af8011018e 0x13e41684950f69 0x1d42063c92306bd 0x31c417414186a2) (w 0x12443ce40118022 0x12543a040c78f32 0x291434742eb8ea2 0x4c417543518866))) (q (q (w 0x10d421588dd17c2 0xc24015894b0022 0xdee1a888d286bf 0x84008870306bd) (w 0x125440a4011862e 0x299a010c0110f66 0x1744578871307da 0x187c31186190d1e)) (q (w 0xfb401d88d286bf 0xe7c149845f0d6a 0x1a3c4cd88dd116a 0x186421984350856) (w 0x4ec4a5861f0c46 0x2654539403b8042 0x108459e8868870b 0xfb44a58433034e)))) (q (q (q (w 0x12ac0ca813b10ce 0x252c1c283f5128e 0x12644a5837b0932 0x256c22c8914834f) (w 0x65c0d4871d1312 0xbac285804f0ba2 0x8a42c8829310ce 0x23744a38be1073e)) (q (w 0x1a3c01d88b51336 0x186421984350856 0x4ec4a586230c4a 0xee0d384990042) (w 0x188c11485d70e41 0xdea027c28d0c3e 0xee4a584990076 0x13a09dc3770d1d))) (q (q (w 0x4440b404f841a 0x144c24e8036834f 0x6a63d6803a806f 0x238a175c011002d) (w 0x12ac1ea845f0772 0xdde01d849907b2 0xd4c1dc806d1225 0xf541bb83fd11c6)) (q (w 0x12641ec84ab0cce 0x12a036c03b0352 0x135443f80371502 0x12641ec887d078e) (w 0x220458288830076 0x5a01bc1a910f6 0x4401b887900da 0x2cbc33340378352))))) (q (q (q (q (w 0xdc01d84990097 0x2f201bc03b1776 0xec24c81a907b2 0xde01d8bbb006e) (w 0x443d984931031 0x1b61bc868e8077 0x24cc1dd85250d1d 0x24ca05ec43100da)) (q (w 0x1a3c4c541a980da 0x40c24c83cf06a7 0x278a01bc03706ef 0x28413986ef015a) (w 0x17442c7858b0442 0x1bac3738689118a 0x237414986230c32 0x219a010c021086a))) (q (q (w 0xdc40108a79160e 0xffc231845f00a6 0x235424d84a7006e 0x266c4698a73066e) (w 0x4ec01b83ff032a 0x8601b83ff08be 0x252c07e86511865 0x9d450784fa815b)) (q (w 0x2e4c26481530936 0x188c312836b06c2 0x94c02340fd8c3e 0xb5407c823d029e) (w 0xdc008858b0142 0x106c20c890f131a 0xf6c1e7866707f6 0x844a580370932)))) (q (q (q (w 0x6560cf85008043 0xdc1ff83850931 0xdc1ff845f0276 0xf3c2da866686f7) (w 0x252c24c83a787b2 0x8601b802106f6 0x860108433187d 0xdee01086bd006d)) (q (w 0x310c47088c10159 0xdc010837b1296 0x7cc287402186ee 0x248c24b8020806f) (w 0x2e4c13d887c815b 0x9d42fc81530a26 0x1c7438a868912c6 0x2974149887b0ba2))) (q (q (w 0x29fc1b086d5099a 0x4430f86230c32 0x11cc44181a708d2 0x11c419c894b1262) (w 0x9ee056802108de 0x2b40108473160a 0xddc52a888086ef 0xdde056802108e2)) (q (w 0x11c41498a7f0da9 0xdee05681a70042 0xd8452e8b1d06b1 0xef41b880fc86b3) (w 0x27442c440fd86c2 0x3f443c84a713de 0x21ec1ac887d0a26 0x9ec2668a5d0b1e))))))) (q (q (q (q (q (q (w 0x443118a7f06c2 0x24c42398883034e 0x11bc23883391296 0x22041bd83770042) (w 0x4b401540ad815a 0x11c452a80ac8057 0xe5c1c740ad8042 0xf641a280fd9266)) (q (w 0x2b4081898b0042 0x13bc04f8356834f 0x9fc25581a70fca 0x14b4116899908d2) (w 0x262c08184311276 0xeea04fc0ad0042 0x2d041cb83a31266 0x844c583d9034f))) (q (q (w 0x11f2116c0ad0206 0x2d04010893b072e 0x27c11681a90952 0x2b44c581030862) (w 0x224a04fc021092e 0x2cec52d89330842 0x27c08184170d1e 0x2b4010893b1316)) (q (w 0x2b4081898b169a 0x11f20d4c021092e 0x8b648088d5138a 0xcec14988d70b95) (w 0x10d41a98a5b0daa 0x266401d898b0042 0x12941ab80ad0206 0x69c3f2822d0936)))) (q (q (q (w 0x27c4c580211276 0x10c405681030352 0x8424b80ad1316 0x86056898b0866) (w 0x1cf201dc0610d05 0x1d8a04fc12d025e 0x27e04f873f0262 0x2b621586bd125d)) (q (w 0x1b54015830d0041 0x1a3c24380c7086a 0x29ca015c499148e 0x1262081c33707f6) (w 0xac21c81a7948e 0x4b4098873e8057 0x1f64039865e8353 0x123c1d281a90042))) (q (q (w 0x4b43d5427b8daa 0x2ddc13d8b9684ff 0x1f3c24c84351676 0xae4a6802b0042) (w 0x9ee3d4812f0ebd 0xd163ad81310f01 0x1b521a9c1310ebd 0x69c01543578352)) (q (w 0x69e18980208057 0x10c40158011002e 0xac18980168057 0x1be2015c0210022) (w 0xbb447b4359841a 0x132c0c0834c86ef 0xaa1a6cc1909c6 0xf840a0437b892e))))) (q (q (q (q (w 0xee621c802b0262 0x25221dfc021172e 0xefe21c83bf086a 0x12da1bdc37b0f5a) (w 0xf6c3a983cf0262 0xdec5cb802b077e 0x1c0c015437b8042 0xffc5238384879b)) (q (w 0xf561bd802b06ce 0x10d42158be10689 0x2e5c1bd802b11ce 0x4c43c143458042) (w 0x8343a543e78eba 0x26942fd856505c2 0x174438a871b12c6 0x187c31186190b22))) (q (q (w 0xfde289802b078e 0x11d45f0842f06ad 0xdec015839d08de 0xf9e21a83e686af) (w 0x207c3ac804f1069 0x10d40be404f8022 0xfdc02743f98022 0x243c1bd404f87f2)) (q (w 0x394027827a87ef 0x2f841f383f701ea 0xd5c1c283ed07ea 0xf541bd802b0042) (w 0x13e0108b97068a 0x10ac5f081310ec1 0x13c01584350f0e 0xd42027c021172e)))) (q (q (q (w 0x13c239838507fe 0x10cc1e6837b0056 0x2e5c1768358809f 0x251c5f0887d0ea6) (w 0x843cd887b1106 0xac234804f078e 0xdec23a846f08e6 0xd1607a801684f7)) (q (w 0xdec010801107ee 0x243a027c04f04f6 0x191c18f427b868a 0x40e5238102868b) (w 0x4c40638c470281 0x845cb802b025a 0x5065f081a8818f 0x11d423786d50056))) (q (q (w 0x845cb86d5018e 0x2e5c1dc8948818f 0xdf434743578042 0xd5c00b804f0dc2) (w 0x5021acc011018e 0x8448780e50856 0xbac06383570056 0xd7a063c021172e)) (q (w 0x1e142c8804f02fa 0x2e5c008876d0452 0x1ddc3c3876f0f06 0xd5c0108359018e) (w 0x442198016818f 0xf340108313018e 0x841898011002e 0xd9c52340c7886a)))))) (q (q (q (q (q (w 0x69c06382ea8283 0x69e2918716818f 0xbae06383510055 0x5c02786bd077d) (w 0xd5e01080110626 0xd5c063847305d5 0x84008827b077e 0x4606383bf08e6)) (q (w 0x13c008804b06f5 0xc5406940118056 0x1dbc09687928043 0x12e2de881e8057) (w 0x22a2027c1831021 0x223a063c62f0c52 0x60e4518873095a 0x12b213dc63f111d))) (q (q (w 0x18a406c8547153e 0x2124420885112d6 0x213c41488450f2a 0x150444e42eb8022) (w 0x18ac082435782ae 0x212442088510a26 0x444258795108a 0x18a431588a6820b)) (q (w 0x4a4091873e86b3 0x1dd4096879886bf 0x210421a843116ee 0x2a6447b845086f7) (w 0x4448f86c10e46 0xee6096879c870b 0x441b980571015 0xf36091879c877f)))) (q (q (q (w 0xf564c983bf0f7e 0x1e543b8811f0f6d 0xf560cf83d487cf 0x1f141fbc1230f45) (w 0x13cc1f383d507f3 0xdb45bb81370422 0x11a424b84350862 0x49c3b143d586f6)) (q (w 0xb9c2de880687fb 0x7ec40a819f0c52 0x21ac43988710f32 0x202a0fdc011177a) (w 0x101600880d905ce 0x1d8c10086d90f21 0x1012204c0110f52 0xaec36c442386e6))) (q (q (w 0x108c44687791032 0x1ea2212c0110812 0x1094314888d0846 0xaec2898724884b) (w 0x441ac88890f3a 0x12e02588a08577 0x7bc326442f8612 0x240424741ef8022)) (q (w 0x10e657784a50746 0xfe41dfc19f077d 0xf3442243f985c2 0x9bc00043cd8f7e) (w 0x78c54c84bb02ee 0x18a42748119076e 0x1ea4147850100d6 0x1ae4374879f0f12))))) (q (q (q (q (w 0xb944ad88e90c96 0x1b14360840505c6 0x12b40cf83bf0d92 0x6008805706e6) (w 0xb9c314842f03dd 0x15cc00087a31142 0x2544089400180ae 0x170c33a81e28227)) (q (w 0x44a0bbc01102b6 0x44e34f86a10d1a 0x206a137c30b01a5 0x2ef413742e3873a) (w 0xc2419a426f8022 0xb8442443bf9532 0x2a6436081ef095a 0x10160f789e70022))) (q (q (w 0x55e0ab835710d5 0x259c02583850079 0x3640f7403d86b2 0x44089404b85ce) (w 0x1e9419284228227 0x721abc2b1113a 0x1f1a00ec39d074a 0x31c457438597ba)) (q (w 0x1c8406c8112874b 0x134c0fc82e10812 0x2a141b682eb02fa 0xac40fe8469062e) (w 0x17d2175c43912ee 0x288c25981130a26 0xd5c170820902fa 0x153c1758105062e)))) (q (q (q (w 0x125c234831901a6 0xdec2198977086a 0x4415881fd0872 0xfe4010803c8227) (w 0x55c082840505c2 0x11a4089805707aa 0x10e41bd843312ee 0x8600882b103fa)) (q (w 0xf63bc83b91089 0x8659184350042 0x1e92082c4310b09 0x44e4258781025a) (w 0x23d40be82091469 0x4418b831901a6 0x211c2dd804a82af 0xbae4bb884f0f2a))) (q (q (w 0x10d4089897702ad 0x7f4219869905d6 0x48c1fe41138562 0x15c0f7826902af) (w 0x1a6417582e10226 0x10d415881fd020a 0xe8c01e843312ee 0x125c20b8469091e)) (q (w 0x865918021086a 0xac40fe830903f5 0x34c1868000807b 0x2a12000c0110616) (w 0xc2415d842509a6 0xf40008887033e 0x7f42348439177a 0x34c21a8433092e)))))))) (q (q (q (q (q (q (w 0x4415880210616 0xf61dd86988003 0x102426a83bb0f49 0x23d402587a90f42) (w 0xd6201ec03d0612 0x222201ec03d0776 0x206414985170776 0x221431485bb0612)) (q (w 0xe8c01e888d0ef2 0x84591868f0002 0x125c21984350862 0x4415881fd08d2) (w 0x861b98a788003 0xc9c186821b0cc1 0x126c16c822111fe 0x14242808b2b058e))) (q (q (w 0xac40fe830b01a6 0xf600888a304f6 0x1ba401e80c7077d 0x1b2436286c10c96) (w 0x228c0c1826f06e6 0x223c43982b103fa 0xf6008827b115e 0xc2428b8293104d)) (q (w 0x226c06388a90b76 0x214401e843905c6 0x1a3c457878704fe 0x10cc21a84311646) (w 0x415881fd08d2 0x307c42540018022 0x18bc44e403d92f6 0x18bc44440579142)))) (q (q (q (w 0x18bc3e340c7911a 0x18bc44a41058f96 0x2bcc19c41139132 0x652b80008307) (w 0x21420f7c3e3094d 0x7ee4bb88af0c62 0x1d9213fc49b0041 0x55e1f3815716b2)) (q (w 0xaa15dc2e30d1d 0xae0008829086a 0xbae3d5812310a1 0xc4c1abc43502ad) (w 0xc343da402b8056 0x11a454c86c111f6 0x20d4416883101c2 0x4413780010f26))) (q (q (w 0x18a4184880f0b7a 0xac000883d1076 0xd661ac83a484df 0x9be015830704dd) (w 0x10d428b82930edd 0x20cc41b880f0022 0xc2447a81fd1076 0xac15d830706b2)) (q (w 0x2f6413784390002 0x56c3a440018866 0x2c8c000402b8eae 0xd540b584d08003) (w 0x9be146833082d7 0x208215dc3130f99 0x2198c89502b6 0x12140c1400194ae))))) (q (q (q (q (w 0x17ac3bc41838902 0x2fec3e2437b8efe 0xee659c84b0874b 0x22aa1dfc35f17e5) (w 0x1fb21eac5bd0b82 0x4621f1c6fd13d2 0x4422a41198022 0xfe6008845687cf)) (q (w 0xed21d9c0110765 0x441d843b58022 0xede00883b68763 0x2ac21fec011143d) (w 0x4446844058022 0x10960088a6a8813 0x24d2217c0110c4d 0x4454c44398022))) (q (q (w 0x115e008873888ab 0x2ab223ec0111579 0x4407544878022 0x34e00880d281d7) (w 0x135a045c0110115 0x4458c448f8022 0x124e00888de8923 0x16fa24ac011179d)) (q (w 0x4439944b18022 0x12de00887268967 0x172225dc0110e31 0x4408344c98022) (w 0x5a60088168820f 0x2e8a266c0110d0d 0x440ea44d78022 0x1366008880683ab)))) (q (q (q (w 0x145a12dc01104b5 0x4426f44f18022 0x13ce008859289bf 0x1e32286c0110cd5) (w 0x1b1c22b40118022 0x21fa28ac62d1212 0x4843e445178866 0x18b4441452d861a)) (q (w 0x241a29ac4331086 0x1942b6427984f2 0x4943a640658a4e 0xc1c18480168a6f) (w 0x10cc4d88535002f 0x158438b455598de 0x49c3c1455987be 0x15d618c87c88ac3))) (q (q (w 0xf522c2c30b01a5 0x12c21eac90d0866 0x208a2c9c373033e 0x2c1a2d1c3d5062e) (w 0x10d42b045b786da 0xc2442685a30f92 0xf54411851700ce 0xf5603583b480cf)) (q (w 0x1f2228bc5310fa9 0x23a42174561861a 0x300407645a38232 0x1a3c43f45bf87a6) (w 0x133c44b45c9958a 0x18241da81530972 0x1d74105832303c2 0x158225cc86f0a82)))))) (q (q (q (q (w 0x1e0c2e4875d024a 0x172437885608b93 0x86c296875c8ac3 0x12645bb87a706da) (w 0x251a1b6c5610386 0xdb62b0836d087e 0x22a296c48918d5 0x222c26c851115d2)) (q (w 0x291c06882e70b62 0x11143d382db08d2 0x20e40338c4918e2 0x65c300889e8117) (w 0x1743d381df09d2 0x22c3ae820b0242 0x10244a0864b0e46 0xf4c3158107085e))) (q (q (w 0x20e42b08067115a 0x150c18687c9060e 0xdb4452830b1012 0x111c1d68a7e8117) (w 0xdb4638849902c6 0x58e2b0808b1272 0x58c16dc4451275 0x1e9a045c5610116)) (q (w 0x22c426812f0cf6 0x111c45541638eba 0x10bc3538721051a 0xf4c40485430412) (w 0xc4c18c88231072 0x1e9c09187c9062e 0x22b431680671892 0x58c045884d05b6)))) (q (q (q (w 0x134c14688c686db 0x15b42b4882303f2 0x29fc1d18067062e 0xfa417684471156) (w 0x1f2416d88ad0c5a 0x229462487a70246 0x58c045884d06da 0x45c57d80ec82c7)) (q (w 0xeb60b18c7086db 0xa3439086a7085d 0x208c41c83d3115a 0x150418b83130d02) (w 0x404437820d0152 0xf7c1d083cf114a 0x1e9c09487c900ce 0x255c1d6875d025e))) (w 0x22ac318843f14fe 0x22c4268163088e 0x54c1630932 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1094496220117393614),(3,14499438098204019736582),(6,1080962878159519856),(8,7018293144695921616968264259731482),(9,98967590600851),(10,810742502202146832),(11,1753281),(12,14362869946),(13,139104932962539),(14,8597178146578054185105),(16,109412398870107956041179215),(17,118211594018951),(19,127008760782983),(21,8486322008206566809616),(22,128106460790951),(23,128452869835063674763034666),(24,12214722614),(25,954875282531164297),(26,139102919041178),(27,1058470170803429519),(29,37783101309046414865981457),(30,136355549544577),(31,1094503917570736158),(32,1139547061408719001),(35,66498447197157976588845200),(36,1058466322915647630),(37,40377896829917973466037767556896874525),(38,114363102224523),(39,9150449851754151936057),(43,1117024664687747178),(49,122406174417886809864421391),(50,1085496716772851885),(51,16241320050),(52,9335147005214604058805),(54,129207046365387),(56,932325396946477086),(59,133604085973038),(62,8892398125847945208020),(63,71333707672649395509747776),(69,16241926258),(73,7464243683368268650762276337819696),(74,1117024664621293736),(76,1085495617529675945),(79,85772108693569),(81,133605830647955),(83,864791194617643062),(84,133051242979442),(85,16711909521),(86,9335169523211935867080),(87,139103053684881),(89,136905372704925),(94,9150670557277180264655),(98,1094492920978464918),(99,1117024663614005338),(100,132502963200081),(105,1425454),(106,1139543212648169648),(107,32340979549718945017839630),(112,138554170359931),(115,707150362641645626),(116,1094495670428213395),(117,38690238400125353480118301),(118,138554707230843),(126,70730683838633239379574991),(129,8966171582546465898696),(130,1117024659587473438),(131,15643401989337891323963),(132,12322906976431257542726),(137,1117024664419311718),(138,1094506661450473502),(139,138554707361915),(140,1288046537603203086),(153,1819518574713471015),(155,86871888822416),(156,37783396502000237560561704),(157,120410953343179),(158,94018043199622),(159,98416089710726),(160,14832853201),(161,14905419600110310195234),(162,92918531571846),(163,95117554827398),(164,99515601338502),(166,1089990971020664967),(168,194621209362531),(171,105563720745112),(174,139103053611165),(175,1089973375009251358),(177,133055739273330),(178,76171477315281166639202503),(180,38689980141187678482087983),(181,1040455773166362759),(183,819750800968704134),(184,76171292834334579537576138),(185,16711811229),(186,126457662529583),(187,316949526353303193781449080846),(190,1116992773347090489),(193,139104396075229),(196,9187577560622870315190),(202,896305464738879200474060775471),(208,10994736881380184383498),(209,986403780873633931),(211,76473450479738995181469900),(212,85771571175449),(215,837765199746654346),(216,1067481768171782315),(217,1053944578930204810),(218,98967590625448),(223,98967926169768),(225,1646745),(228,76473745663672971553325268),(229,66498447057536491931697290),(231,8892380082307343507486),(233,133056612221051),(234,38690127697123120131727374),(236,131955220668463),(237,7600923328665922953231),(243,1085482419764977679),(244,71335294263840300300902575),(247,75264635336085756714516649),(250,139104932995265),(253,138555109671041),(254,138553096355963),(256,1116992773615968284),(257,14698094737),(270,7084346957107501006992),(271,1080963428250927248),(277,16309305557),(278,623996742166846378499186073800),(279,134702188298408),(282,9298244509316563935374),(286,837769598330101906),(287,1089973376620331187),(288,1089971177462849682),(289,139104597401805),(290,9150639005139001606187),(300,76171477324297712480788658),(301,38689869474234035106930714),(304,1089999763288317982),(305,309520977762821076142776508458),(306,1139514620849135674),(307,117570471175457090184601610),(308,1117019162029252638),(309,276878198174164375577057872769416134793868303904604194),(310,9335174031210683621558),(311,573075883791680385716253599105094649307174),(316,102266997989522),(317,9298140883638609731611),(319,109416162059945487457017935),(321,9335169526511208947920),(327,94904624852840169098043423),(328,128105185681579),(333,1089971175985963038),(334,2028399433919380983149711151349784),(336,126456051982451),(337,133056611958907),(338,138554170097787),(341,129207784546474),(343,1139543212312682703),(346,1094503917571178700),(347,76473745618639724662497469),(349,138551015473182),(350,9335151511563211907253),(354,8855148803289835233310),(357,851275998628765834),(358,1139539913039519931),(359,6369300612288459218998474782474287),(365,16980353177),(366,6369300612288459074867893543829551),(369,9150670554528803823816),(372,123617277192009961460531234),(373,1135012669683630111),(376,851266649557827642),(384,136355684073591),(401,8929151952371149299727),(402,8855491099955487432747),(408,8855473083357954695207),(410,1135043457754038391),(414,133606435250389),(415,1139547611231748280),(416,1135035759562022942),(417,1468229558448218118),(418,13614273622888107409456),(422,623997044324487282064853745838),(424,1139543761397407953),(425,1116971880478679065),(427,118210386182300),(428,138555110064257),(429,1085496716705767594),(430,32340979549720044529565710),(431,85771571175455),(434,571983915489858026226276548746),(436,8892199938323725557814),(438,1135040161367302267),(442,8855274904080005603375),(443,114852565058373786924490781),(445,1053962169773678616),(447,990912328303599755),(448,13960323229),(450,8855491084563197567006),(454,8634062630277010899082),(455,70730683825120790760251596),(457,8855364976073895190575),(466,8634058098081557733406),(467,1139544312092696783),(469,2596450523211359444477036810666034),(470,133051175805042),(471,837755302262030367),(472,12322920481182758551622),(473,12322920481182758551566),(474,12322920481182758518798),(475,12322920480632667160590),(476,9335174031206992150696),(477,9150670557827942711496),(479,86871888756801),(485,122407908650548009959440401),(486,981890282487513178),(489,138554706968699),(490,100949364581849157786263583),(496,14430118033),(497,37783396492986988307562525),(499,12765696388745191309338),(504,139102986346675),(505,133053390217307),(507,1053928081825734687),(508,12765696388194831515674),(510,563016481593212984),(514,316949526648482624708486250518),(516,1860057023036440686),(517,133055739748507),(519,133055538217083),(522,1103511116020621519),(526,76473745650166570851860680),(527,12953460790),(529,309517351981630540618521722909),(530,38690127778222552604590136),(531,16980254908),(534,16711868620),(535,1945625415956480110),(540,1891582220428034158),(544,16711778457),(548,1085496718383546573),(549,1117010369292337304),(551,981886983549706264),(552,1117024661198004336),(553,1089990966792642584),(554,1873567821918552174),(555,1927611017446998126),(556,927828394320977935),(557,130307833077937),(560,8671010164368872169677),(563,15906562251),(571,1139544312226996437),(572,121510733349021),(574,1909596618937516142),(579,316949526648482626357418082330),(581,981886985562972214),(582,139104396075212),(583,4612217505313006092368),(584,316949526648509678745534873682),(585,549505682778234983),(586,6774904225824438300009259652792334),(591,194620672491619),(592,9335137998015349399721),(593,136355885244595),(595,15705358563),(596,16242229475),(597,16242262243),(598,12765628834750780792858),(599,2454431560583041301546289728946210),(600,24181431311148993462222862),(601,316950433490457350056102953052),(603,4612231017211601059900),(604,33618262294160234826144664376852332439432713601071),(605,316949526648482626907777941530),(608,4505254168279410255556399132841752717999538210),(610,8892371099850389192846),(611,8892371089404491858087),(612,37783285803524144230694929),(614,11693407055853687609605208276125465695437935886367),(619,316949526648482620309902802982),(620,316949526648482626907777875994),(621,76473450479738993033724076),(623,76171477310785256680177720),(624,9335151511563211866289),(628,11142315338119512449038),(631,9150666051479267893455),(632,38690127778222552403206200),(633,2596457951153826611661244793184348),(634,136355080093864),(641,247607957310063223079140941863),(644,9298212957725321977899),(646,38690127778222552201887800),(650,20771662180298054697315956835041402909),(651,1139543210836074669),(652,1040449725651345550),(653,2535600816102142132265419658395682),(655,13577348635934796931113),(656,16175038609),(662,16980082845),(666,138555176779905),(667,864770297587556377),(668,14698127514),(669,16711393425),(682,16712081537),(684,72846451650959023888015566),(689,9298244509318174482601),(690,13577366650333239574576),(698,133052651946014),(701,106115490054193),(702,133055269781627),(706,1581102),(713,264946674421302480245042307086),(714,1080969473349263407),(715,11437499272096421175334),(717,747786514375139103323181146126),(718,13577312602188029632529),(721,316949526648482610962644516878),(724,129206643695786),(727,98968060395688),(728,114852675792881974466011165),(729,626472622208528154501192302766),(730,9335147007963584700620),(731,132505581256880),(735,9298249005219810877563),(739,7707632599821125231962459606581305),(741,13208413754460270772294),(761,130304208887976),(769,1089973374606598168),(782,1053944577587634200),(794,981886983012835344),(795,594281947880267333963476230187),(796,14315123789751604543522),(797,2312442300355490579888528234397714),(798,14942159955973048975366),(800,981871590387089498),(801,2842959),(802,37783396492986988710264861),(804,139104395911368),(805,3547451),(812,819739253143093302),(813,1134992876326084625),(814,981890280138301504),(816,1134993977986121852),(817,3187043),(818,3186987),(819,14228791503),(822,14942313105852063088706),(827,16175038617),(828,2596428236965589632691370880974862),(830,1134993977985957913),(831,1080950782457741424),(836,3547447),(837,13960306888),(839,1761484),(843,886400735498758529246915125295),(844,131956832059503),(846,80273610948675),(850,9297843626821280489496),(851,3547457),(854,15052993570294320398402),(856,1116971880478384153),(857,1116971880478400537),(858,1139547061408858332),(860,3481935),(861,3514703),(862,133606435152087),(863,1085497268139204777),(864,3416411),(867,3514715),(870,1121528813870399654),(871,1080944184179867760),(873,837748699420680217),(877,8560329705972183711912),(880,1094495670428688586),(884,3481963),(886,7121294492848293650486),(889,1085494518219399370),(890,702641815480746012),(895,76171514199766513923891408),(896,12214255640),(898,9298276039463033086162),(899,3449203),(903,1089999765570019392),(907,8707921672962785788108),(912,11806479192865622130736),(919,1139543211507310793),(920,1085494518957662409),(922,981890284366291008),(923,139104530301141),(925,1139531116342124698),(930,911187042852144603715137839207),(931,132505110683753),(982,14765711567),(983,76473708761179823500034248),(992,14020088512500852293692),(999,1745104),(1000,1121529913046163637),(1003,837749804301860922),(1006,7505368051775523558423482646446162),(1007,927821796849270862),(1009,1135006073687965820),(1011,114363102478407),(1016,12215066743),(1018,9187573052624927908041),(1021,16980336848),(1024,139104597409992),(1025,8966203116541158547657),(1026,132506990485703),(1030,8892375600151817486536),(1074,76473708761179823164465352),(1082,9335137990317962666160),(1083,1085484072322023622),(1114,14228791499),(1115,108203325463028289376108614),(1116,1139544311153000629),(1118,3383655),(1119,1139540462862344379),(1121,932357836364963985),(1122,3449209),(1124,3088753),(1125,1094503917638443206),(1126,3383599),(1130,9298276039463033012434),(1133,3481959),(1136,1058466873409683663),(1137,9150666051479267770566),(1138,116562125701262),(1141,91277958128501720202207274),(1144,128657491705979),(1146,136354878374007),(1148,65894353330339971014918343),(1150,76473708761179823231574216),(1151,9298276039463032791218),(1155,837771247731761298),(1156,104576695564619044209549341),(1159,14765744282),(1160,12952387614),(1165,3449143),(1169,14698602704),(1170,3416379),(1173,864771402066083904),(1175,9335169527061300281544),(1177,1040449725382910154),(1180,16980238489),(1181,16980353224),(1183,16980336794),(1184,3481903),(1187,16174973137),(1193,139102919491794),(1195,1802441),(1197,3547439),(1200,139103053766856),(1201,3416445),(1202,114852675792886374056296508),(1203,1116992773750186014),(1205,1116998272918937664),(1208,1139547611231699122),(1209,1094504467595583658),(1210,1134993976173994014),(1212,136353804197953),(1216,1135039057694302232),(1218,954877484105007302),(1219,133605831123122),(1224,1053955573106466846),(1225,1134992872366907451),(1227,927847088032440384),(1230,117570471193471488694116358),(1231,132505111175335),(1233,16174882992),(1234,3481969),(1236,1139539913106604205),(1239,1040445877024571527),(1240,16980582621),(1241,1116994424628682904),(1247,819750800968704143),(1248,91580484731311107074310191),(1249,2393596696966530735344992666304526),(1253,9298275992726473170974),(1254,3416435),(1263,132505379938511),(1272,1139543212648317098),(1276,1139544862318485724),(1277,7084261359569871495198),(1278,916112505662629218849355423799),(1279,1139531116342493384),(1280,136355885498548),(1282,2974011),(1283,139104060407989),(1285,2474726350796528145211181693747226),(1286,3416427),(1288,1139539913039519898),(1291,1085497268072218825),(1292,76171477315286115515269330),(1293,132506722140336),(1296,1058466323049865370),(1298,9298276039463032750258),(1301,14430077128),(1304,7084252354570109820987),(1305,1094504467595583690),(1307,1094495120404078731),(1308,73450914556265487358607560),(1309,3449191),(1310,954878032853188672),(1311,8855274911783164182555),(1313,114363102093451),(1315,14832853192),(1316,120410617741466),(1318,1085485721589465289),(1319,118211594215559),(1320,14832730312),(1321,1810641),(1322,2040012),(1323,16980353239),(1326,1058466322915647686),(1327,120410617389210),(1328,14832853207),(1329,139104597270716),(1330,118211594494102),(1332,14765629585),(1334,1058466322848104590),(1336,139104597278893),(1338,16980582608),(1339,1135037413930541228),(1340,13356005721448725102666),(1341,109412682498185),(1342,1121528813870252208),(1343,1671321),(1346,9298244509318241820880),(1349,1040449725517127830),(1350,1139543212648267957),(1351,1139539913509396685),(1352,936862535235395729),(1353,1099011914909311159),(1355,1085494518957400233),(1358,124524082349806706056069180),(1360,981899631557959818),(1362,9150666051479267508390),(1363,8634067138824441004232),(1364,9298276032309361516649),(1367,9003105606939157643476),(1370,114363102478471),(1372,1802321),(1373,15975411822828426936342),(1375,8707921672960638042284),(1376,1139544311555612853),(1378,13758603409),(1379,1085496717980950733),(1381,7674768884196946591880),(1383,8892371093253520957623),(1388,1121529913046130869),(1389,9150639029324163661929),(1390,1116991675178483832),(1391,851282595832750218),(1392,1040455772629491847),(1395,1139547611231781084),(1398,127008761258150),(1399,73450951463264434129682638),(1400,129207314825421),(1403,1139544311555645621),(1404,8929215044004330766538),(1405,1090000317138518221),(1406,16175038676),(1408,6369280803736156874078517545369659),(1411,16175038679),(1413,1085496717980852429),(1414,9298244509318174605513),(1417,896305464738879200475201789994),(1418,9335110968169972957372),(1421,1139543212648366292),(1422,1135039612953878729),(1423,130306826453197),(1424,1139547611231641815),(1425,14832820381),(1426,986403230916870298),(1428,1139540462795235515),(1431,129207314849999),(1433,1058462474557808840),(1434,8670987639222433071242),(1436,124806650757288),(1437,14832722120),(1438,1117024664487215302),(1439,1099011914909573335),(1441,995413729243398294),(1442,1121529913046393045),(1444,9187564043225576104141),(1445,1058460275534569670),(1447,5111781311226121239401238533570702),(1448,851282596369686674),(1450,1139543212648112304),(1451,133055538421906),(1453,130306356682952),(1454,911162559004888583535002779696),(1455,16711819471),(1459,74962367014719950362837190),(1460,1139531116342476954),(1466,968387729405624455),(1467,14832697501),(1468,15975375790182915981326),(1469,8966135548799832473746),(1470,940873120095352198417707663405),(1471,1094498968963571890),(1473,73450582456316567458594962),(1474,8523413684433464967302),(1475,810742502202212376),(1476,130306960687304),(1477,986406529988247702),(1478,986406526230118547),(1482,1040455773166624934),(1485,69823804979453883109982342),(1491,16174940336),(1494,13060772240176380764199),(1497,1139531115805270173),(1498,111228886720091576758796336),(1499,1094501713648107550),(1502,128656685785135),(1503,981870484633411611),(1505,1094503917571063974),(1506,1094503917638443174),(1507,837755296490397713),(1510,1010195646232350740450671951938),(1512,1035926881885814886),(1513,112712559599764),(1515,9335151511563211866284),(1517,138553096478876),(1519,819734300642762777),(1520,14228791441),(1521,9187577554575019221164),(1522,111225898279992691584794671),(1523,995405479415865374),(1526,1089990967195295774),(1527,139104060244156),(1528,1121528814205984944),(1530,8633913996085943459883),(1531,102814940921886),(1532,1139544862318485692),(1539,8486430115490425069607),(1540,1085495067438088337),(1541,133606435250377),(1542,118208103432216),(1543,1094495120403939478),(1552,109412398870107956040917039),(1554,1117027412125221016),(1555,9335137998013805895825),(1556,9298240006267967209515),(1557,222109000056931),(1558,123617129618052973334986786),(1562,70126220951324129169359015),(1564,1121530463808970936),(1566,132506990280849),(1568,132506721845393),(1573,14361829407),(1577,8966135553199758000274),(1583,14027448473),(1591,16712081628),(1592,14765203601),(1593,1139547611231649980),(1597,16174678161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed4269833b0971 0x1bdc4a086b90b3a 0x21bc191840908fa 0xf3c31888a503b2) (w 0x111c53f88ab07be 0x58c0338499078e 0x202407180e5081e 0x4bc3d380a90632)) (q (w 0xeb43ae81290f92 0x15d2054c08b109a 0x21340548783024e 0x31ec45240e38116) (w 0x7e407188090412 0x2a43c181310eba 0x20e2071c08b109a 0x102434f87210626))) (q (q (w 0x1e0c09387c900ce 0x22c426862d0152 0x153c548886e8203 0xd8445582990202) (w 0x120c5bb8be102e6 0x4c43ae81270f92 0x2a43c1812d0f4e 0x4020b1c08b109a)) (q (w 0x29542a188ab0532 0x2b140b18521114a 0x4b43d381310eba 0x22c42680a90f06) (w 0xb6428886108203 0x1a7c37b831f0aba 0x150c45584090532 0x2f8420c8a550c66)))) (q (q (q (w 0x148424c88a5078e 0x19c08088ad0912 0x1e9c098875d158a 0x21340548783025a) (w 0xc6406941018116 0x49c3e480e30202 0x22c42680a90f06 0x122423a80ed01c7)) (q (w 0x2a43c1812d0f4e 0x1cea080c08b109a 0x183417a840f01ca 0x104420c80e30b7e) (w 0x1e9c080849917c2 0x4c409687c90eba 0x21340548783024e 0x67c243408b8116))) (q (q (w 0xd9c1b08a5c8153 0x406092877081c7 0x1d320b1c6430765 0x2d545f743238242) (w 0x139c3d743a18a46 0xccc19b83df0892 0xf3e04c8b1a875b 0x21f20fdc53503f5)) (q (w 0x210a23ac8430c66 0x1cbc49d448392f2 0x10ac21e84828973 0x5f40274521928e) (w 0x14d62428498809f 0x120a290c5210931 0x7ec2aa852114ae 0x120e5f0849883f7))))) (q (q (q (q (w 0x7ec01e843308e9 0x7ee23484ac807b 0x203a23ac9470ad1 0x14862cd883303aa) (w 0x1c5a2b0c3971569 0x11f22bac507072a 0x8342ae459b934a 0x12e236804a8b7f)) (q (w 0x15b22e4c62b10e5 0xc4c3de45d787ba 0x6618e8c4b0032 0x5e00c80171085) (w 0x19da00cc02f08f9 0x15ba017c1c316ee 0x1ba423e45f589ce 0x18ac2048a9c8c03))) (q (q (w 0x24fa304c5df0a26 0xb6c638461181ea 0x926124863a85b7 0x16b60a785ad17ad) (w 0x24ec24084e51435 0x17ac1b980188903 0xb5423140198a8e 0x152420445838b06)) (q (w 0x153447546198bbe 0x188e4ba87ca8c3f 0x7840f1863706e9 0x21342f3884486eb) (w 0x189e52b86b48c4b 0x100620083ff0481 0x12ce2ee85910965 0x2cea319c3e5148d)))) (q (q (q (w 0xd861e083c306c2 0x12642198a5706b1 0x2b231bc3c710fa 0xf422a40ad8862) (w 0x180630085008c77 0x18fe3d181231091 0x29da321c435002d 0x10ba303c1cd0c0e)) (q (w 0x8a424346479576 0x49c3a044878b82 0x13ec42e464d8e7a 0x6ca327c32b065e) (w 0x7dc02681c50a0a 0x175c1e083c3005a 0xc5410880751812 0x6ac287402d87ba))) (q (q (w 0x12a42d941ab870e 0x7de17f852c8367 0x277c4b0841513f1 0x11402c441587ae) (w 0x2b2a022c08f0122 0x1a3c2be4059872a 0x16ce23f8b148123 0xa8c2d984190c19)) (q (w 0x24220cc40f08fe 0x2ec0664091866e 0x133c30181930322 0x2a3c254812706aa) (w 0x142c0af81af02c2 0x39c07280ff15f2 0xce42948a1106fa 0xc0c17882650122)))))) (q (q (q (q (q (w 0xa8c1f985f10832 0x22c2f4840f08fe 0x246207847f12ae 0x126205dc20d1769) (w 0x111449740cd8912 0xc4c20740e7887e 0x57e183840e81ff 0xeda0b0c52d0799)) (q (w 0xb6c3aa426580d6 0x114c076812905e3 0x189407f8bed024e 0x3b604585e702be) (w 0x1e0a07fc2090ac9 0x29d20afc7870bba 0xbd40ab430396be 0xfce01e8456879b))) (q (q (w 0x4f2207c3c90769 0xe541e144198142 0x167c27043c5878a 0x343178adc88a7) (w 0x15962e4886c801b 0x1f8a2d9c12b0f55 0x12622e4cadd0c52 0x12e61ec87fb0972)) (q (w 0x10a2301c62910e1 0x3061a784030182 0x286a120c3f10481 0x8442b740998132) (w 0xbcc096870e8c4b 0x45c15182f50f46 0x74a328c08b0bca 0x19443bf81170082)))) (q (q (q (w 0x1dfc223808b0bca 0x194604585e50ca2 0x11cc48780ef0f45 0x1c3c18982610246) (w 0xa8c08b81d30612 0x98232fc08b0bca 0x74c07a80ef07ee 0x98604585e50546)) (q (w 0xfde0e98473022d 0x6c616b83110361 0x11940d880a50481 0x9841fb860f08c6) (w 0x1944151811703a6 0xc1c42441178cbe 0x22c2f282a3022e 0x74e17983cc822f))) (q (q (w 0x9062d283fb0b15 0x98645a86e1002d 0x23c41528241022d 0x23c4239811704c2) (w 0xa9447887fb054a 0x183c0d884648483 0x6c617a80ef08fe 0xefc3ca83230f6d)) (q (w 0x18440ab8c7104c3 0x6c60d882f308e6 0x298c30785a516b5 0x45c0d8847312ae) (w 0x1d620d8c2410ff6 0x49c094877f05b6 0x212412083130f8a 0x4bc178837a8547))))) (q (q (q (q (w 0xb5e422879d025a 0xb5c17a831302c1 0x6c412082a30bd6 0x9020b0c241060e) (w 0xcdc22441b1860e 0xb5e19b85b48547 0x992178c54f07a9 0x150420742658a9e)) (q (w 0xf362f58b128647 0x13c21eac46d0845 0xf6405e43f78b76 0x5de2a68176817b) (w 0x12ca171c33305c5 0x111c07343fb8b72 0x103e31584f281cf 0x12a211c5430cf1))) (q (q (w 0x18c4137404b8bc2 0xf6c03983c084df 0xf362a383cc8893 0xfea1fbc62f07ed) (w 0x14f430443fb8c52 0x103e29e840e88c7 0x1562056c4330159 0x125c1a8446d87b2)) (q (w 0x9be2e1826e86a3 0x14e4523844502ad 0x6c41208313121e 0x18fa222c16101c2) (w 0x111407782eb0bbe 0x6c407083130682 0x21220b0c24102c2 0x17b441541b18cba)))) (q (q (q (w 0x27ec3d9424190ba 0xd061aa8b3c85d7 0x11165cd80270a31 0x119224bc2e516f9) (w 0x119e239862708ce 0x18bc3d480d11075 0x1d6a259c10b147e 0x2282278c75f0c5e)) (q (w 0x22bc3d4888d1212 0x14ce299856c89e7 0x15664468629111d 0x16d63b086290ebd) (w 0x20f22f6c2f91171 0xf9a304c83b0c52 0x18a43d4416382c6 0x3662ac80d904f6))) (q (q (w 0x19c424c86c103f5 0x7ee2c984e9078e 0x9ee3d4862f0f49 0x13c408283e78242) (w 0x20dc317883a8c23 0x1eac31587a48c4f 0x18fe21980168c63 0x15a2328c3f10b5d)) (q (w 0x14942ba856d0522 0x8ec2c642918556 0xbac3e5423b8806 0x212c14688a685d7) (w 0xa440d3465d9042 0x31cc0e68ae6834f 0x1e4c176883c8cbf 0xbd40d446699326))))))) (q (q (q (q (q (q (w 0xe7c45f860f0362 0x295c347849917c2 0x10d41bd842b01c2 0x17cc28740e191e2) (w 0x1a2c22441a98a0e 0xeea0d8cbdb07b6 0x3c449542f58862 0x1524054437b81e6)) (q (w 0x70404883048153 0x142c3078a0700a2 0xdf4294847b1422 0x2461e9811701da) (w 0x2440e0c42d0af9 0x142c294842c8123 0x1194208805115f2 0x142a028c38908be))) (q (q (w 0xdf4294860f15be 0xc2c0e0847b00a2 0xf4c08b80ed0122 0x105c529880c80a3) (w 0x70621b80168123 0x7044d88a4703f9 0x1b841be842c8383 0x7f40e08051002e)) (q (w 0x178c3d5437d854a 0xe7c3fd43898f26 0xcfc1b584ed083a 0x5841f885af15ce) (w 0xdf40e088f10cbe 0x3a4182433f80a2 0xcfc153829f120e 0x23c40b083f10b5e)))) (q (q (q (w 0x7040288c730cbe 0xdf4573801b06fa 0x14e200dc1c100a2 0x43de405181de) (w 0x2694049831e81d3 0x1c8c39586a70812 0x2b1434740938e5a 0x304253858c81df)) (q (w 0x3032060c2390806 0x1c603887410262 0x244403a83bf0f6d 0x188a03acb7701a6) (w 0x10cc13441c18aaa 0x1c43db4239807e 0x259a038c3090182 0x1c611c80710866))) (q (q (w 0x9a41a78a530785 0x2038c0710866 0x1c63de807114c2 0x1c41bb89630c75) (w 0x2f9c23487c7022a 0x2ddc3c4893b0f9a 0x138c04840c18f6e 0x9a621a87bc8473)) (q (w 0x154c1df8c410f8d 0x173c18f84d303f2 0xc241348156853f 0x30f41df426996ee) (w 0x17fc18f851103f2 0x18ec20489630d3e 0x73c04842a7807a 0xe5c46183be8123))))) (q (q (q (q (w 0x304153854901a6 0x1f3418e878905da 0x11a45bb8be71276 0xf6437f82eb14a2) (w 0x304048893b007e 0x73e1348bb7063a 0xbac2fe858f1871 0x18ec1538963050a)) (q (w 0x30404881cf1322 0x11a418e862d05da 0x1e2449d87cd17ce 0xfc5db826916ee) (w 0x12c2a48910839f 0x70404883070f6a 0x24ec3e68a470f7e 0x2edc1348b770f12))) (q (q (w 0x1ed2048c1cf0f6e 0x1c8c0e0c5b1060e 0x1c41c2862b0812 0x1edc04887c7022a) (w 0x2f9c234803f039e 0x2ddc3c4893b0f9a 0x24621987bc807f 0x12da0e7c22907c5)) (q (w 0x1edc06982ed0a86 0x73c3da83070622 0x1efc23480910f96 0x1ecc5bb8789148e) (w 0x1f34134803f0f92 0xbb45fb42a79276 0xa9e15387c6867f 0x188c14d829f17ed)))) (q (q (q (w 0x1ecc0e787b51396 0x1efc5bb878904d2 0x1cb435384b7148e 0x1f243e08729118a) (w 0xfc11c87cb08d2 0xa6e49d87cd054e 0xa6a14fc30705d5 0x73c3da829f067e)) (q (w 0x1f2415382390f96 0x1efc13487b3007e 0x1e2449d87cd148e 0x19143db403f96ee) (w 0x73c3da829f060e 0x1f3452387bf0f66 0x24ec3e58b770f12 0xb8c53f41cf8f92))) (q (q (w 0x12dc29f87c702ae 0x73c18487b705da 0x24ec3e684690f96 0x1f0c3e48b770f12) (w 0x3a20e7c091007e 0xeea074c1cf148e 0x3a41ec87cf1712 0xf0a048c091007e)) (q (w 0x12fc19d815b00ea 0x135424d87b30b96 0x1f2c11687b5061e 0x1efc00084330096) (w 0x1f0c5bb8789148e 0x45423e88db007e 0x1f343e3862b17ce 0x73c04880711276)))))) (q (q (q (q (q (w 0x704060403f8f7a 0x11a401f87c5070a 0x10243918b770f12 0x1f1c3158be7022a) (w 0x244038893b0f9a 0x5a01fca53039e 0x1d624280718d1e 0x213a048c309102d)) (q (w 0xf4425884716ba 0x3a61b983b28183 0x4563ac81210f45 0xce10b80330089) (w 0x1362022c531142d 0xcec17841c1833e 0x148c39b83ce839f 0x1ea424987a0845b))) (q (q (w 0xd142ae42398f4a 0xa6e1e485be84d3 0xa643c883090f29 0x58214cc7630526) (w 0x12fa119c1170466 0x29f20bcc17f02f2 0x214fcbf1073e 0x11ec1cb82a79266)) (q (w 0x2171c52f0c1e 0x2b3c0b742eb871e 0x183417583ff149e 0x267c0f58b390b4e) (w 0x1cc44d18045099e 0xce4246834909ca 0xa42022c42705c6 0x97c390416f958e)))) (q (q (q (w 0x10240b484d70d3e 0x7ae170819f04c6 0x38e59780e30671 0x126212fc3d11695) (w 0x1aec1db429196ee 0x8e1ff802285c7 0x402175c317009d 0x1cf2080c74d005e)) (q (w 0x4040938129005e 0xad619e82b48203 0x2f9219fc0df07f1 0x12621a2c5430b36) (w 0xe742b0436b86c2 0x1834538830486ef 0x1de42f08786860b 0xe1c026850a86fb))) (q (q (w 0xe741d18570809b 0x132c0c88aa4870b 0xdbc0c984f68323 0x91e12384c08327) (w 0x174414c84350f35 0xdbe2c885b90c5e 0x1b421586671265 0x15043cc879b00db)) (q (w 0x8e41b787130812 0x103c3d1862f0aa2 0x17743d485910b72 0x126405d873e8473) (w 0x1bdc23485f718e2 0x146a05dc62f0812 0x2bec14a879d08d6 0x29fc21a83fd0b9a))))) (q (q (q (q (w 0x2ec23185fb0f46 0x1c4c2b987970f16 0x8e431784090e46 0x1ea42dc85dd0b22) (w 0x11ac57d879c8177 0x1e2c289851b0f46 0xb642bd42958f2e 0xa2414a85fb0aba)) (q (w 0xf1c1fe85cd050a 0x15cc24c8a7f086a 0x1c8c38986f708d2 0x17742c8862f0812) (w 0x1e5418487910b72 0x2ee3d482390176 0x1ea405d829907f9 0x150c18a878e8177))) (q (q (w 0x1e4c11483aa8473 0x126c11c87910622 0x18bc21a84ef0532 0x150c3c787a90b72) (w 0x1e842a885410f32 0x164405d879b0a7e 0x126205dc7a90bba 0x18c615423998be)) (q (w 0xa260cf84e90c3e 0x198c031817702a1 0x7fc10286390286 0x18e0cf8c210512) (w 0x29c425382b717c5 0x12140e482430c1a 0x54652a843d0b3e 0x4c43d480ef0ebd)))) (q (q (q (w 0x5de2de8017025a 0x5dc3c2825d0fe1 0x5de2de830d109e 0x5da0e4c5bd0f96) (w 0x10b20ffc0170866 0xa7c21642439692 0xa5661a84ca8513 0x83c3af8129109d)) (q (w 0x18fc3e582998422 0x17b214fc1ff0b7a 0xc8456e8045082e 0x11618d8219042a) (w 0x2c1c5298479054d 0x283416e850106e2 0x1742748671124a 0x25ac10d8b1d0ebe))) (q (q (w 0x1854022833503d6 0x97400b861b0c42 0x126c0fc81ff0f96 0x18fc12280d31142) (w 0xac42e08067094a 0x5a022c29f0b7a 0x2584382429f960e 0x105c22242a787fe)) (q (w 0x19c14f82a70002 0x114398863f0b82 0x1f2c14c825d002e 0x1160ff85bd0c7e) (w 0x2dd20ffc197058d 0x2e545cd89bf0052 0xa661e283388053 0xef407e8c0b1675)))))))) (q (q (q (q (q (q (q (w 0x294c07ec001069e 0xa9c31985b6854f 0x19c00b8045053e 0x7a40d740458b82) (w 0xde429280650ada 0x23d2032c3d106b6 0x114033c25d0c7e 0x7a62018b50808b)) (q (w 0x1d1a14cc34f0531 0x291c33b42b7878e 0x39c1b6431b8386 0xcd608b8a7f086a) (w 0x27e21b6c4c70785 0x1b34225436f90ea 0xccc47e438787b2 0xc2418a87f6871f))) (q (q (w 0xeae29b87b6873b 0x251c3ba85410f01 0x1bcc3be43bf8cce 0x1dfc2a385450eea) (w 0xf162b482a30732 0x2e542a481ed01a5 0xa645a584ab0efe 0xc443b741ed869e)) (q (w 0x34c107877105c2 0xeec0f687750a9e 0x258c2fc85110ada 0xf1426985cd0e2a) (w 0x1a3c21886290b8a 0x1df20f6c42b077e 0x14fc3bf877508c2 0x7b43c0853d0a82)))) (q (q (q (w 0x7b6215868f077e 0x179c49786a50925 0x22da107c7850ae6 0x235423e849b11b6) (w 0xa662dd85f10bc2 0x142c02681f30595 0x24ec294860f1352 0x83c04582990f0e)) (q (w 0x1df457884d50ef2 0x24cc1e0833b0842 0x1a3c21883791696 0x10cc3c2862f0856) (w 0xe641de404d8eea 0x163c2c388010842 0x10ac333868f0926 0xabc3c08431094e))) (q (q (w 0x1df421987850eea 0x38409d86e083e7 0x1dd4218893b03e6 0xf2c534873c8277) (w 0x16640bd81b70286 0x123c2ad84ff049a 0x1354289849307ee 0x1bdc3bd87730ece)) (q (w 0x177c23e86e90812 0x16ec3bf85450c52 0xe5c1b884330f0a 0xeec3c0417b8d1e) (w 0x10c4219839902f6 0x10ac3ba86670d1e 0x5ee09d87870efa 0xef4219842b02c9))))) (q (q (q (q (w 0x1dd4333813b02f6 0x172a09dc4a70856 0x18bc23e88db0fce 0x16ec21587750cce) (w 0x12ba0b2c4330f0a 0x17ec27e824b0372 0x1c4c39186e90b9a 0x1244204847d081a)) (q (w 0x164431483fd07f6 0x21941dd87870a22 0x15141c887730ece 0x1df424e87850b76) (w 0xe6435a878682f7 0x124c0b28591072e 0x45c24e817b0f02 0x1df42a2813b0116))) (q (q (w 0x1a3c21987850862 0x1dfc21587750cce 0xd3c21889848277 0x1dd421586670276) (w 0x1e0429f804c8277 0xde4499877d017a 0x10cc3ba86670276 0x113a026c42b0d1e)) (q (w 0xc54027850d0622 0x1d1424c413b8f0a 0x1db40ad826f0df6 0x5963b8878509aa) (w 0x2f843b281290e79 0x34c0b28499062e 0x152c215868f0276 0x1e1426a862f0b76)))) (q (q (q (w 0x1341d480010866 0x184211413b8ee2 0x1cf40ad820b0792 0xc2c534876d00ee) (w 0x1af4000813b0612 0x1341d4868f0862 0x10cc3c284d50c5e 0x164424940778efa)) (q (w 0x22c497878702be 0x10ac21880770f0a 0xbd203bc4330efa 0x1dc3c089470a4a) (w 0x1de215868f0866 0x10244b181ed0f81 0x16442e687130e2a 0xa9c314808b0b72))) (q (q (w 0x24ec523878706fa 0xa8c2698b0708d2 0x10cc3c2868f0862 0xc1c3b7413b80ee) (w 0xbb417381658ee2 0x1d8c577808b096e 0x2ddc52383a30f0e 0x1f720bdc4691276)) (q (w 0x146c31c83ef0cc6 0x6de2c885b9037a 0x50c17482e502c9 0xfec235866d0d5a) (w 0x1dcc3b3824b036e 0x16e421c87070ef6 0x50e26e817f0c5e 0x147428d866d048d)))))) (q (q (q (q (q (w 0x50c4b285fb08d6 0x16443bd87730ece 0x10e438384090e46 0x13740bf862f0b72) (w 0x15dc24d8b3c8287 0x1de457883ed0842 0x1c4c38385cd0286 0x16441fe84090872)) (q (w 0xe44045815f0b72 0x1dc25a84f90d1e 0x150421987850c5e 0x17c4026813b0f02) (w 0x2d9c2108a188287 0x10c421985f10286 0x50e09d80770856 0x2b425285750931))) (q (q (w 0x50c3c3892f0a52 0x1e042a0817b0856 0x1341d480770276 0x10c434784330f0a) (w 0x11ac6168bcc80ef 0x4e420784250b9a 0x1c4c01080190336 0x186437b85130a3e)) (q (w 0x16f42ef847d0dd2 0x132200cc62f0a8e 0x291c534873d0416 0x1dcc3b380190ef2) (w 0x1db42de83910ef6 0x74c30640218612 0x1e1c2c7893b0273 0x4ee2f283fd084a)))) (q (q (q (w 0x4e6212858f0271 0x384164858314c5 0x22c49d813902c2 0x13c3b685bd0276) (w 0xc4c183803d061e 0x1dc3bf804d0a8e 0x4e621884330f0a 0xffc1c682d50b15)) (q (w 0x3bc080414386fe 0x145400c87630f02 0xe443bd87730ece 0x1dac3b884b50d1e) (w 0x177c18987650622 0x1db42de81390f0e 0x151c2198785061e 0xc1c02680770efe))) (q (q (w 0x1de452381428033 0x177c212858f0032 0x4ec04581390f0e 0x1db401e804f0b7a) (w 0x10c418783070626 0xea421987850d1e 0x13403b877f0a8e 0x4061ff8b008033)) (q (w 0x144423a41398b1e 0x118c2fd84d30f02 0x404045413b8b9a 0x10ac09d858f0b22) (w 0x291c3b784330f0a 0x1c4c217864b0862 0x6430e84090e46 0x13403b877f0a8e))))) (q (q (q (q (w 0x1e0401085848203 0x404170877115fa 0x10cc3c2842b0d1e 0x12d403b877f009a) (w 0x10c452380190ede 0xb840cf8a0a8043 0x1dc43b580cf0936 0xc541b88a4911aa)) (q (w 0x1db437083ff0612 0x842dc85bd0116 0x10cc3c2842b0be2 0x1dbc026877f0a8e) (w 0x291c03b80190c3a 0xffc4a940218862 0x1e1421585b90116 0xffc5b441018866))) (q (q (w 0x4ee218843308ce 0x8a421281390115 0x34c18a876d02fa 0x192c3c284bb0382) (w 0xa6c39e4139885e 0x144429780ef0f02 0xb6416f860f0ec6 0x40420486f70272)) (q (w 0x1dfc2a3868f0866 0x6430e876f009a 0x33c2188a4700ee 0x40601087870276) (w 0x22c30783990dc1 0x67c0e0848705b2 0xc2c3b6876b0b7a 0x33c08087710612)))) (q (q (q (w 0x1a3c01087870276 0x1dfc2a384330f0a 0x6430e876f009a 0x862188a4700ee) (w 0x14bc30783210ad9 0x1e1c3c08101928e 0x8401e86290c5e 0x10ac3478431148e)) (q (w 0x164a010c4330f0a 0x4043c083c90416 0x10ac185876b00c2 0x1dbc03b877f009a) (w 0x1cf401087790032 0x10c449d868f14d2 0xcec35c81088203 0x18bc1e488e308fa))) (q (q (w 0x1d92084c5470aa2 0x17c042831f05d6 0x109c1d9873d05b2 0x1ae424c83c717c2) (w 0x10cc217847d0d4e 0x6430e85470856 0x134010877906e6 0x10c449d80770efe)) (q (w 0x2160808771007a 0x82403580df03f5 0xc5418b876b0eca 0x1e1404285bd0eda) (w 0x1dc3bf804d0866 0x843bc80190ede 0x2e1a042c1010ee2 0x281c2b4851709ce))))))) (q (q (q (q (q (q (w 0x1e044a3852f0c1e 0x1a3c218893b010a 0xb9c25b40858856 0x3f43b1808b0203) (w 0x251c583846916ee 0x10cc3c2842b0862 0x13403b877f0a8e 0x1e1c01080190ede)) (q (w 0x1ba413f40fd810a 0x18a42a3847d0212 0x24c2e382688213 0x1db41ce82e1041a) (w 0xec1e481090b7a 0x3ac3b180ef0e7a 0x18a407e87810a26 0x1de41b980850f0e))) (q (q (w 0x643b7861d0042 0x151c21987850862 0x6602680770efe 0x1cf459f800114d1) (w 0x123c24983c90b1e 0x1dfc1d4868f0bbe 0x16ec03b84a7009a 0x1df4219878509aa)) (q (w 0xc1c0f440218032 0xc2430685870b12 0x128c58f8b288077 0x124c0b080e10c3a) (w 0x1e14347803b0b1e 0x64253877d0866 0x1e1c218893b00ee 0x183a01dc7810042)))) (q (q (q (w 0x100409d8b1f05a2 0x38430e8233046e 0x24ec03b868f02c2 0x2b1418240858862) (w 0x16745498ac10e7a 0x124c37b804f0b1e 0x1dc404284090a1a 0x843c3893b0076)) (q (w 0x1dfc2a3868f0862 0x16ec03b84a7009a 0x1e143c084d50c5e 0x8600c877d0866) (w 0x1e1c49d83510931 0x1e0421884930b22 0x22c08b84330f0a 0x1dc00c877d0042))) (q (q (w 0xb8420685fc8043 0x8a4112829d095e 0x173424b81790af2 0x1c4c3918a3b0e0e) (w 0x164420484390922 0xe3c3c3862907fa 0x1dcc3b3808b093a 0x1df42dd83910ef6)) (q (w 0x11a4583403b8f0a 0x17e428883ba810b 0x251c04287850c52 0x1c8c21880210856) (w 0x151c30e86290812 0x16ec02680770efe 0x10cc3c280190efa 0x24e0008b06810b))))) (q (q (q (q (w 0x2142c780eb967e 0xec25383a90f0e 0x10ac4a3876f0c3a 0x1342a380190042) (w 0x10cc34780770efe 0xee01084310c92 0x251c21980190505 0x1092042c42b0042)) (q (w 0x16ec2a3830f009e 0x18a43bf85df0efa 0x13418387850f0e 0x21403b803b0032) (w 0x3ac045403b8866 0x1e1c01d858f0b22 0x642538021010a 0x1e1402683a900ee))) (q (q (w 0x8a404540198866 0xee0a080008043 0x1332026cbc30115 0x18a03bc549033e) (w 0x1ba41148223044e 0x10bc23e807712b6 0x2dfc04540638a92 0x216156832680ef)) (q (w 0x3ae3a4805f1029 0x37c3d18035110d 0xd608c80cf01a2 0xf6c53a84b900ad) (w 0x1ac02e886b0eb2 0x5c52b8c7281fb 0x1424135808b0213 0x27340ad85c50c2a)))) (q (q (q (w 0x194c49282c305b2 0x267430981d70232 0x4d40cc81550c72 0x2174448850302b2) (w 0x34c1588bf5033e 0xc9208cc03d0612 0xac408c862b0aaa 0x155444e411981a6)) (q (w 0x5c52b8b06826b 0x70c49d86768273 0x18a409c85088277 0x22740e88135048a) (w 0x46209ac03d060e 0xb5c5f04119850e 0x8a4281808b06ea 0x2244184881f0c2e))) (q (q (w 0xf4183883510ba 0x228c2a8805714ea 0x9ca0a0c1350c56 0x25040a082770232) (w 0xd432a86571236 0x74430a80fd0162 0xc1c41a8309103e 0x154402b862b1146)) (q (w 0x1f1201ac03d026a 0xf43bf8035061a 0x4d42a88057088e 0x111c09d8626806b) (w 0x182207ec03d060e 0xf418380fd088e 0x1e4a07ec035033e 0x31bc0598119823e)))))) (q (q (q (q (q (w 0x1424304862b106e 0x3f43b7830d0f6a 0xf41838035033e 0x1ed42448118826b) (w 0x46405586d28233 0xc343da80fd0ede 0xf41838035033e 0x4e431340fd826a)) (q (w 0xf4183813501fa 0x21ca01ac035033e 0x18ac3ad40fd8c06 0x18ac3e341198ec2) (w 0x18bc41241358f9a 0x4ee01e83091042 0x5063c386290f09 0x4da0a1c3070079))) (q (q (w 0xf4186815f94fe 0x8643288489090a 0x59601e82150436 0xd345e889c10c3d) (w 0x9441b48b390b92 0x7441848615050a 0x8640fc8221006a 0x20920bcc03d042a)) (q (w 0x4da0bdc8270c52 0x37c2ac831b0a72 0x19c449282c7019e 0x16d4304805d03be) (w 0xd430b86130c46 0x12645bb813681bf 0x111c2ed84430ace 0x5e4183830d01be)))) (q (q (q (w 0x86c10a822f02ca 0x7e4110803d0432 0x59631f835881bf 0x47c33f862b0f0d) (w 0x5920bcc631026a 0x85c552417d81be 0x4840a9811309e2 0x1a4c4a081dd0c3e)) (q (w 0x14b413d84b3058e 0x114c2c08627020a 0x107c2708255047e 0x37c0be8307061a) (w 0xc2430b861303f2 0x37e1108035007a 0x54c0ad81910225 0xb1c348891b04e2))) (q (q (w 0xc9c29682850966 0xc1c31386150c26 0x4ec01e830d020a 0x14bc04c822e8227) (w 0x44c4a3856d0a62 0x26611085810b4a 0x31c27e8a05051d 0x12043138057020a)) (q (w 0x183424d84a70a22 0x26453185870c16 0x184c11f823d014a 0x88401a83090c2e) (w 0xf4186830701be 0x15c128832680af 0x8fa02bc03d01be 0x15c0fa85ad0212))))) (q (q (q (q (w 0x15e01e83070612 0x26630b86151385 0x31e01e85d9064d 0x1ac07e8235169d) (w 0x79c2b780c70c46 0xaa453d40c780b6 0x23c19383c3031e 0x1742b2811907b6)) (q (w 0xf41ac813500d6 0xa41c3410980b6 0x3f4262836d0c86 0x158c53e862300d6) (w 0x4240f380c7161a 0x74401e830900b6 0x58c1b981148053 0x18cc5bb8559177e))) (q (q (w 0x188c30b861308d2 0xf41838609061a 0x3f41f483e5078e 0x72c09b406b87b2) (w 0x29fc20d800f0142 0xc34183832704f2 0x26cc20d8046818f 0xf4184802f064e)) (q (w 0x251c03580c6808f 0xf45d383df07d2 0xc3401481650aaa 0x15e01e80df00ae) (w 0xca035c3a706d5 0xf45f08499090a 0x31e1f384f08067 0xe34308843302a1)))) (q (q (q (w 0x16bc019808100d6 0x59417f82fd05ae 0x2c00780a1014a 0xc1c1868b51047e) (w 0x94c0e8803d0612 0x2062aa806b80ae 0x15b406fc3df02bd 0x73417d830d187a)) (q (w 0x15c129803d0b92 0x2352084c08100d6 0xc245a880a50456 0x44e01e8563094e) (w 0x4ee01e830902f5 0x42402b83070225 0x206040806b007a 0x8fa084c30d0c45))) (q (q (w 0xf418480810286 0x1722040c05704a6 0x2040e382190aaa 0x1ac02b8253007a) (w 0xf410c80128103 0x37e1f480de8027 0x129c2c386050931 0x4c2d780df0bea)) (q (w 0x2d4405282ff061a 0x1ac18482f3047e 0x94c01e808105fa 0xc3401e401380ae) (w 0x22c12c858880af 0x19c449282c10452 0x188c0ad805d03c6 0x184c09d85b50c12))))))))) (q (q (q (q (q (q (q (q (w 0xb6400980350c2e 0xc342aa84b5094e 0x1ae01e8307007a 0x20644d86291131) (w 0xc343d481210c45 0x29601e85c905ee 0xf542ac846f154d 0x15b43d483df128e)) (q (w 0x3f405281cd05f6 0x50c30485b5006a 0x20458e803d0ac6 0x155431488a100d6) (w 0x2941ec8ba6814b 0x1eac0908108814b 0xbec2e440df807a 0x158c05280df05ee))) (q (q (w 0x1ac2aa85b50102 0x181c61e406b807a 0x1ae03583e90932 0xc1c16e86290cb5) (w 0x29601e830d0c46 0x40c330862909e5 0xbc419d84d10956 0xf1c1ec894701fa)) (q (w 0x2c7401e830d0c46 0x1a4c34a86b90d8e 0x54c0408ba7014a 0x2ddc02340a58b6a) (w 0x251c1ef806b014a 0x11e0408b1d174e 0x40c00b82a7160d 0x11c04c82290116)))) (q (q (q (w 0xa401a8081163a 0x4ec0358327050a 0xf418683070c12 0x2e9c1f4894707b2) (w 0x26447f8020808f 0x11c25a815b094e 0x4c01a813b0c12 0xa141868029060e)) (q (w 0x8601e806b064e 0x31bc1f480b3026d 0xc9c01082a9174e 0x8601e806b061a) (w 0xa645186291141 0xf6427a8a850931 0x22c0498016808f 0x1ae22683cd093a))) (q (q (w 0x1c2049c58d0115 0x1ac2ac829f08e2 0x19c4506804701fa 0x7e410c80810c3e) (w 0xf4010813b006a 0x12b2023c5550052 0x291c5bb855901b2 0x19c4360829f08d2)) (q (w 0x7e430b806103be 0x8410d85b5006a 0x50c3048029007a 0xa60238b1d0aaa) (w 0xc3416786290cc1 0x16c0ef8671124a 0x12645238b7706c2 0x2c7401480fd07b2))))) (q (q (q (q (w 0x86c2aa8143008e 0xf430b802103f2 0xc9a010c139006a 0x86c61e402984ae) (w 0x82c1984047807a 0x185c0f181df0056 0x8401a803d0612 0x206181813480d7)) (q (w 0x20402e83030231 0x5cc09b408188b2 0xce4223842714d2 0xc3430689570b56) (w 0x2aa04cc9b1007a 0x1eca052ca75015e 0x33c49f40ab861a 0x1842c980d71032))) (q (q (w 0xc0c53a8815078e 0x203c05287490416 0x84184881f1042 0xf404c82f305b2) (w 0x33c49f83a4815f 0x2043dd80d70962 0x15c3e282c50f6a 0xd41818a75078e)) (q (w 0x26417982d90042 0x73c1c94081807a 0x1ae403581df09a2 0xd7434981531282) (w 0x22c25582290582 0x8401a86170c26 0x167c0f783b880d7 0x155c31b40b392e2)))) (q (q (q (w 0x185c22c806b03be 0x1a4c4a0810b0042 0xd404582290582 0x2bc16c83030c26) (w 0x26417e82f90166 0xeba009c03d0026 0xf404c82ff05e6 0xd40098114806b)) (q (w 0x20401e809905fe 0xcc0634013814a 0x41416b852d006b 0x4c045803d061a) (w 0xbfc01a406b8042 0xf4186810500d6 0x4c010808b05ae 0x1ae2d382bc806b))) (q (q (w 0xb6c10989b3064d 0xc34082812109e2 0x4c01e82fd0612 0xb6c15640818042) (w 0xbf41848213064e 0x1ac040800c8133 0x20601e80130042 0xbf4040852d04f5)) (q (w 0x840358013001a 0xd2035c08b007a 0x6201ac06b0296 0x484278801705b6) (w 0x84009827b023e 0x1ac02b810480d7 0xa2035c0210026 0x18343078a0108b6)))))) (q (q (q (q (q (w 0x122424c803d05fe 0xbf417c800c8053 0xa40354081807a 0x4e00980350ae6) (w 0x5e2014c1251301 0xd6429d803d061a 0xd6422380130042 0xa201ac0210026)) (q (w 0x4d401a8119088e 0x840098359061a 0x49408c4013807a 0x8601e830d026a) (w 0x2604010853b02f1 0x4da010c03d061a 0xc3401080a503ee 0x16d2010c555007a))) (q (q (w 0xf410d8029824a 0xfa4014403586b2 0xc343118035174e 0x841ac8141007a) (w 0xd6193803c8053 0x1834244811f04f5 0x4c01a825717f2 0x41201ac03d05f2)) (q (w 0x1e0202bc0570742 0x1e141d0806b8c5e 0x840098057006a 0x2a3201ac03d05f2) (w 0x29601480130306 0x309203ac0750051 0x29a44ab860d0d1e 0x87c17c802100ea)))) (q (q (q (w 0xa401a81d1014a 0x2bbc0454035807a 0xc1c2528abe80eb 0x2be1838abe814b) (w 0x12241868099026d 0xd4006852b0c1e 0x8401e80810026 0x2ce418384da801b)) (q (w 0x20600981d1007a 0x20410a82fd0741 0xd4009803d001a 0x8541848084801b) (w 0xd6401a85c9007a 0x4da040c021001a 0x20401e82fb061a 0xd642e48527008e))) (q (q (w 0x840098035001a 0xa40928056801b 0x1e1201ac0130042 0x109c3e7404780d6) (w 0xd427881f70066 0xa425080470296 0x8401e8013001a 0xc342968136806b)) (q (w 0x340148035042e 0x4ac2784035807a 0xd417f827b008e 0x3401484a10042) (w 0x1c202bc03d0026 0x15c019806b866e 0x52c01e803505fe 0x412019c029001a))))) (q (q (q (q (w 0xd601e830d023e 0xf401a81f704f5 0x6ca01ac0210052 0xeb41d0822d05e6) (w 0xd402340578432 0x34014803300ae 0x4c0e8803d0042 0x4573400d8c86)) (q (w 0xf400685848027 0x861ab8016801b 0x342a0859b0abd 0x4c409487648053) (w 0x75c32340338c9a 0x3424385c10452 0xac0308c06806b 0x11e4b9808a807b))) (q (q (w 0x22a02bc3ff0115 0x162404540818462 0x2662c3808a810b 0x12aa059c4a50115) (w 0x15fc04540c78ae6 0x366006831e81af 0x174a06fc00d0ba1 0x342e640fd801a)) (q (w 0x41600685ce8207 0x1572084c4030115 0x342ad4113801a 0x46600685fa822b) (w 0x157a09ac5a10115 0x15cc254413b801a 0x50e46a808a8283 0x22a0a8c00d0809)))) (q (q (q (w 0x2864045415f8e6e 0x596401808a82c7 0x10220bcc8cb0115 0x34217417b801a) (w 0x5fe006843882fb 0x115a0c1c00d08a9 0x3423e418f801a 0x66e4c3808a8323)) (q (w 0x22a0d9c4770115 0x1fd404541b7968a 0x706519808a837b 0x22a0e3cb210115) (w 0x2d9c04541cb955e 0x73e115808a839b 0x22a0e8c33d0115 0x62404541d39706))) (q (q (w 0x5c60b8808a8313 0x102a0f3c7d10115 0x3424841e98ae6 0x7be47f808a83db) (w 0x22a0f9ca250115 0x2dec04541f59472 0x82e51b808a83f7 0x22a107cc0f0115)) (q (w 0x15cc020421395ee 0x5a600681688083 0x22a034c0690115 0x2b6404542179582) (w 0x87e629808a8433 0x135a111c26d0115 0x340ea4225801a 0x89e006825a83ab))))))) (q (q (q (q (q (q (w 0xc02115c57309bd 0x15cc1e9422d8ae6 0x8ce35e808a8463 0x53211ac00d0a19) (w 0x314045414d8ae6 0x8de2b98350818b 0x22a051c0a30115 0x1b8404540018002)) (q (w 0x22c006804a847b 0x8fe00685208097 0x22a122c00d090d 0x343004247978a) (w 0x9462c1808a849b 0x2d5a129c00d0b45 0x15cc07642578ae6 0x45e2b9811681db))) (q (q (w 0x2a2073c57301cd 0x8ec04540a9801a 0x966605808a8477 0xd1212dc2b50115) (w 0x15cc19a4269801a 0x7ae00681ea84d7 0x22a011c0230115 0x34031403b8076)) (q (w 0x18e052808a801b 0x34a009c0130115 0x8a4054408b8a92 0x40452b8826814b) (w 0x1e440188469104a 0x2042136c433101e 0x209c25b82ed060e 0x11a4219882514ae)))) (q (q (q (w 0x45a137c7910062 0x1d2213cc0ed059a 0x6413dc12b14d2 0x9bc3c8868f086a) (w 0x10d4096801884df 0x1e44136827a84ff 0x10d400c868f04de 0x9be16d874884db)) (q (w 0xc9a136c26d002d 0x126c0f6427b883e 0x146c40f840d015e 0xc2c35f882108c6) (w 0x1bb43e081190a22 0xa5c13d82d905f6 0x134c321876d009e 0xa1438987230206))) (q (q (w 0x16e42c883fd02f6 0xc440987d30b8a 0x2092057c5dd04da 0x2f7a057c0af0c7e) (w 0x9b43b6801701de 0x3a440c41038f66 0x207c07583c70d76 0x3340c786590082)) (q (w 0xb6c13587f10472 0x1224081844701ce 0xc43d980af104e 0x4c4408404184da) (w 0x1d243b680af861a 0x104321806b0906 0x13c16c827a8083 0x20941fe84b7050a))))) (q (q (q (q (w 0x294c2448173104e 0xc4321804108d2 0x70c0ae404184da 0xd9c1ca8a2a80d7) (w 0x295c04840cd847a 0x12243c8812d1022 0x4bc13740918eda 0x2ac090826e81cf)) (q (w 0x2ae04880e71022 0x244055806b0f21 0x1ac534807080d7 0x29fc0658bd280e3) (w 0x49417f876d04f6 0x1c43a487b3014e 0x1252053c30d0123 0xc640e087f300c2))) (q (q (w 0x63c26a86bb103a 0x83440c848b0052 0x20844128bb3073e 0xc40208a7f0fe2) (w 0x10fc18983c7116a 0x24e432c802f088e 0x2044098876d0932 0x1ac2f88091014e)) (q (w 0x1c02014c0710e92 0x1d2401487910256 0x47c380402980e2 0xc618687b30f22) (w 0x153c02087f10095 0xc4c18c880f0fe6 0x6c440a8819104e 0x1ecc096876d0406)))) (q (q (q (w 0x4bc3a480290246 0xa63c880311022 0xa601480ef002d 0x1d2409280af0f65) (w 0xa601486430eda 0x412018cb230f59 0xd412940418b1e 0xc5c01440358a86)) (q (w 0xd62e080348097 0x18e40aa820503c1 0x1ae2a1811104ce 0x92c17781bb03bd) (w 0x4cc2bc40718572 0xb040b48199093e 0x18f4368869b00e2 0x43c06d815b02b2))) (q (q (w 0xd40a8827701ba 0x192c344895b0452 0x150c0bf870702fa 0x15e201ac5e90b82) (w 0x92c1278597175a 0x67431e806b0da2 0x2a411382450332 0xd405b80b5021a)) (q (w 0x5fc4ad86890e0e 0x17a42e0854302fa 0x27410740358452 0x1ae0e980770146) (w 0x362038c70702fd 0x1f5a048c17d0d4e 0x2142051c0f101e6 0x642053c6691462)))))) (q (q (q (q (q (w 0x19a441440a98d72 0x2c2c0b740a7814e 0x2be10a85328157 0x8940be803d16f1) (w 0x2ddc57e403d82ea 0x93205ac3370666 0xcac069808b033e 0x20ac27c8241065e)) (q (w 0x20ac022830b016f 0x32432740cb860e 0x60c35d8a0d0762 0x20ac1208045031e) (w 0x13e419583290622 0x17c17140c98a8e 0x9043dc8045031e 0xca418883191056))) (q (q (w 0x324108874f0656 0x1ee2064c54709f2 0x37613280db8626 0xfcc05b80e78d76) (w 0x34c2a3832b0652 0x2152064c0cb0192 0x3ae43080e98866 0x214c06481038b7a)) (q (w 0x43609c88628193 0x326064810f8bbe 0x15a208cc1290e9d 0x90c42a413387b2) (w 0x4ca09cc5bd10c2 0x2834327851109c6 0x43c06481390306 0x8d20a8c4f90116)))) (q (q (q (w 0x2184146813309a6 0x193c288883f02a2 0x32409c8183141a 0x13e4045810f0196) (w 0x49c3b9408b8622 0x32c0a8c83f086a 0xc643dc40cb90aa 0x22c05b80cb02bb)) (q (w 0x2e9a045c0c90272 0x1d3a064c3e90422 0xbc3b980c9024a 0x484064874e805f) (w 0x20fa017c02f0f2e 0x2c2c12d40c98616 0x2cbc43b40cb8166 0xcbc2f489fc8243))) (q (q (w 0x32c42e4139865a 0x2a413241698116 0x5a442980a98a9e 0xbc3fc832b0652) (w 0x178c0864169808a 0xcac19f410d82d2 0xd6c0714169865a 0x8a416380e3832e)) (q (w 0x994429870d0c96 0xbc3fc87090d72 0x5a442b832b0652 0x11409c870b0d8e) (w 0x22c42e810d0bd2 0x11e41a3887682df 0x288423287970826 0xe0c0b780cf01a2))))) (q (q (q (q (w 0x994429816910ae 0x1c2438586b90d8e 0x11408685e90272 0x22c42e832b0652) (w 0x96a022c02f0ff2 0x2a2068c0b3158e 0x482054c32b0652 0x1a3a086c383069e)) (q (w 0x217442a834f04be 0xa5414441218116 0x2cc430885509c6 0x217412e85c10b7a) (w 0x2a4429416f8116 0xbc0b787f90242 0x43407680ca805f 0x218c10981a68153))) (q (q (w 0x2cc06888570bc2 0x218c13c848c8197 0x20ac05480cb0bba 0xbc045885d008a) (w 0x11606d802f90aa 0x1494055814f157d 0x59418c81cf0672 0x2174059802f0f72)) (q (w 0x11642a80450116 0x153c42984330179 0x217442a83190ff2 0x60c01787b90116) (w 0x17a42e08139139a 0xc4c4154045808a 0xbe01787b9008a 0xe0c4708a4d08f1)))) (q (q (q (w 0x17bc0b4404580ae 0x2a6312874e8117 0x148c0d9847f15f9 0x178c3cb885710c6) (w 0x1b140c881230116 0x1ee4017885b0b86 0x2c6a055c82b107e 0x218c42b85230366)) (q (w 0xc4441585e30bde 0x17c1e380a8817b 0x11442983b70762 0x22c09188570f2e) (w 0x1ae405e818f0d8e 0x170c19583290156 0xc643dc802f10b6 0xc44415830b107e))) (q (q (w 0xb408c405f90aa 0x17c016c54b10a6 0x1ee4017885b09a6 0xc44185883f0632) (w 0x152c1ec885280bf 0x22c2f786c10c76 0x1ee442d823310ae 0x18ea054c82b0616)) (q (w 0x22c2f786c1005a 0xb6415883f0f72 0x19407c809b1685 0x11451088e11486) (w 0x6c430404580ae 0x236c389819101fa 0x214c2a584bd117a 0x2a40168857008a)))))))) (q (q (q (q (q (q (w 0xc64185831100be 0x170c197832910aa 0x122016c02f10b6 0x57201bc383006e) (w 0xdc42b80458116 0x1b1c0c1854b10a6 0x17a409c870b139a 0xb40a0885b0b86)) (q (w 0xc444154037805e 0x7fa01bc03700bf 0xe0c592850f019e 0x214c1eb804510ae) (w 0x192c36381830a96 0x4e4386870b139a 0xc4441585e90452 0x170c0168141006e))) (q (q (w 0x102016c02f10b6 0x15ac1d0836f09a6 0x215c0ee852303f2 0x17bc15f886110c6) (w 0xde415801b0bc6 0x1d3c07a805d0f71 0xec442983dd14da 0x16c1958329078e)) (q (w 0x17606e88528083 0xca402d80410092 0x38c42940658656 0xcac03283b703c6) (w 0x9c401b86dd0d76 0x1c4c46d81910d12 0x130c36f895b117a 0x15340ad8329065e)))) (q (q (q (w 0x216c2e1802d0ff2 0xd6c2464065805e 0x19442b85e110c6 0x153426188db0322) (w 0x1fe40ad8329065e 0xbc42d85c3005a 0x1b7435d832b00ba 0x1c4c3448271006e)) (q (w 0x64436f895b117a 0xcbc0ad84c311b6 0x1fe42a685c30652 0x176017885b005a) (w 0x214c10385d70e9d 0xf1c17983b1107e 0x7740fc80d50742 0x218c291805d032e))) (q (q (w 0xdc03288570bc2 0x1aec389819104e2 0x22f446d895b0d12 0x56c26186df0dba) (w 0xca401687f90a9a 0x216c2e1832f0656 0x81c3a7402d805e 0x148c18385d7107e)) (q (w 0x104024403783f2 0xdc43185e110ae 0x6440f1861f00b6 0x1b7446d895b0d76) (w 0x15340ad84c30dbe 0x216c2e1832f0652 0x10ec42a4037805e 0xdc18887f88083))))) (q (q (q (q (w 0x130c07386dc806f 0x152c18887f902b6 0xcac194803710a6 0xbc42d85c3065e) (w 0x1aec19580dc806f 0x15340ad84c30dba 0x170c194832f0ff2 0x1dca024c02f10b6)) (q (w 0xa3414588610882 0x214c1ad8307107e 0xb40248037032e 0xa3406440378622) (w 0x126020802d10c2 0x1243b9828b0191 0x1043b94049805a 0x106146828b10c2))) (q (q (w 0xf1c0308c270e9d 0xcac19483b1076e 0x21dc40283ba80bb 0x17442984150706) (w 0x218c42b85230366 0x6c2f185ef107e 0x27340c880410272 0x1b7436b88db0d76)) (q (w 0x1fe42a6815b0986 0xb401b882b0092 0x216c2e1832f0652 0xadc27d401b805e) (w 0x1ae437484bd0762 0xca40bf81911476 0xb62a2832f0656 0xb401bc3110481)))) (q (q (q (w 0x2174017885b0b86 0x134c099402d8036 0xca40bf8a3b097a 0x64437484fb0a22) (w 0xc44120832f0b86 0x216c00d885d0a8a 0xb4429832b005e 0x236c0878190805b)) (q (w 0xb43fc815b0986 0x170c00d885d0a8a 0xcbc194802f10b6 0x11cc1288a628037) (w 0x218c0b081170592 0x17ac42b84f90bbe 0xbe51d817e805b 0x150c19783290d2d))) (q (q (w 0x36a020c01b10be 0x150c0f082750222 0xa3400d885f0412 0x1d3c16d87728093) (w 0x1763dc8129024e 0x29e4030c8630626 0xcbc19581910dd2 0x217c2a1802d107e)) (q (w 0x14ec3a7402d8036 0x20fc3dc80210252 0x16f443080658626 0x16440f6402d805a) (w 0x184196832f0bba 0x6c42f854310c2 0x1fe441f80650b82 0x256c344804880c3)))))) (q (q (q (w 0xca40ad85cb0dbe 0x26e00d885f065e 0x93c08a88c90209 0x554123863909a6) (w 0x150c3ed885902a6 0x23a054c01b10be 0x91c36d8181030a 0xf1c04384d30e9e)) (q (w 0x16c4d28113022a 0x97402481e10d0a 0x6c42f82090a86 0x216c02385110166) (w 0x922024c7f90136 0x246c37b82710a3e 0x2a40248673119a 0x11c0d085110cca))) (q (q (w 0x1f6c42c81970372 0x82415880050006 0x216c146801b10be 0xe3fc885d0136) (w 0x884042858f01bd 0x246c46280b304e2 0x91c26980fc800b 0x16462800502a6)) (w 0x498ce6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,995415378846400626),(1,254560123620234042940260205742488478474283),(2,1042416545993133313416638169143),(3,14499438098204019736582),(6,1393962652311626479378268270735714380721438751),(8,7018293144695921616968264259731482),(9,76473745632143375913828466),(10,810742502202146832),(11,214),(12,14429650968),(13,16173785143),(14,8597178146578054185105),(16,12886196380),(17,986406525491798130),(19,127008760782983),(20,1490998),(21,8486322008206566809616),(22,7084391956263154933807),(23,197370525433966),(24,14430101661),(25,86871620321345),(26,1382802750975056111318139732779841349853896732),(27,128654605508675),(29,995413729176305778),(30,4665464295147507778444010981810218),(31,121509457936414),(32,13208400238161414250543),(34,1558341684445077563),(35,1062978720179241074),(36,750262696721783568540444852279),(37,1302582),(38,1058472919313989746),(39,1116998272919207993),(40,14698373277),(43,120410953375858),(44,923349533773119624),(46,139098824663105),(47,11744600122),(48,7084391993100015788087),(49,71335294367415393269940338),(50,136902084091971),(51,15436013623),(52,9335110974215340597362),(53,8338914727845095194738),(54,129208120172751),(56,203967595200622),(58,71335294367430789385797746),(59,1017933926738837618),(62,8892398125847945208020),(63,71333707672649395509747776),(64,100617462112370),(66,134155586650226),(69,1558295503346032671),(72,36876591425279282448367664),(73,124258908258418),(74,1117024664621293736),(76,134155586912370),(77,463026149052671074339882721327),(79,85772108693569),(81,8080511661237051899962),(82,302093037140544473188650049562),(83,1135012671697158205),(86,139103993290967),(87,1085481873164476589),(89,129208120270962),(90,16174915741),(91,837765196122251331),(93,9150287690829002579996),(96,7464540824947335808532202278879280),(98,968388832742522994),(99,15705333875),(102,990912328974868594),(105,1425454),(106,1139543212648169648),(107,134705409843314),(108,1441187618913452080),(112,128657491943547),(116,2039875),(117,983107),(118,14630740083),(119,14429692049),(126,1693419988264484920),(127,111225787599529898595065903),(128,37783396492997435882692637),(129,7986503735),(131,15643401989337891323963),(132,118211661160562),(138,13577312605488510992432),(139,15704481907),(154,136905641074802),(155,86871888822416),(156,13651122102527513288759),(157,13577312605488242360368),(158,94018043199622),(159,98416089710726),(160,15436898419),(161,9298276030116244635762),(162,92918531571846),(163,95117554827398),(164,99515601338502),(166,981902925864427635),(168,118210385436703),(171,105563720745112),(175,139104060350578),(176,15704932475),(177,76171477279255118197964914),(181,1040455773166362759),(184,76171182131349938308202610),(186,126457662529583),(187,136350113128503),(188,1058473471284658290),(189,227057339383918),(190,237502699847790),(191,230905630081134),(196,9187577556224219463794),(199,235303676592238),(200,233104653336686),(201,136355549880457),(202,896305464738879200474060775471),(205,124259109585010),(209,986403780873633931),(212,1058470170803470504),(213,1058470171138973835),(215,837765199746654346),(218,98967590625448),(219,1121520566459342962),(222,9187537021627811831922),(223,98967926169768),(224,1062978720179503218),(227,1139547609620996210),(228,136347428249630),(229,9003029041347177382002),(230,74962256311735308865028210),(231,15168348274),(232,129208120156274),(234,4501469454986541129742),(236,131955220668463),(237,7600923328665922953231),(243,1121520564580032626),(244,121510196109427),(245,2535603291075452371180973009010735),(247,9298276030114432434290),(249,9298276030114096889970),(250,71032952232058840738758770),(251,16980123805),(253,8338874179505261527154),(254,138553096355963),(256,1116992773615968284),(257,14698094737),(261,986406527370879090),(263,986406526230118514),(267,1139534962821079154),(268,1121520564311597170),(270,7084346957107501006992),(271,8338910223695174844530),(273,9335174026812368273522),(274,36876591425269935727001638),(275,4243246565901516333082),(277,76171477301709337948700728),(278,136354877857907),(279,134702188298408),(280,138550948356211),(281,129207314866290),(282,4501550554418611290168),(283,139102651031667),(285,1017931725836279922),(286,990912328974811250),(287,6125867125761287662359525789655054),(288,128655343706179),(291,1058473471284396146),(297,36876591425260588468715534),(299,119860928594035),(300,129208120057970),(301,129208120082546),(304,105563720745104),(305,309520977762821076142776508458),(306,12322780866295170981919),(308,36876591438811523149332527),(319,14428938269),(328,13960282269),(336,126456051982451),(338,138554170097787),(341,129207784546474),(349,138551015473182),(354,8855148803289835233310),(401,12322933991431280402446),(416,9150666051479267893383),(417,1468229558448218118),(425,1116971880478679065),(431,85771571175455),(434,571983915489858026226276548746),(443,121509928083591),(445,8080538682834816122944),(448,13960323229),(450,1085495068377850032),(452,1135009371148738588),(469,864777999537930265),(472,12322920481182758551622),(473,12322920481182758551566),(474,12322920481182758518798),(496,14430118033),(505,1927646201819086958),(507,549505682576826424),(510,563016481593212984),(524,806238351946498182),(546,69823804979456633566838958),(548,113813010768017),(552,1117024661198004336),(556,927828394320977935),(566,8892389117548708970705),(577,14765686929),(595,15705358563),(603,4612231017211601059900),(652,1040449725651345550),(662,16980082845),(666,16980246733),(668,14698127514),(698,8707921672962785812686),(714,1080969473349263407),(724,129206643695786),(727,98968060395688),(729,1134992876326035473),(741,13208413754460270772294),(794,981886983012835344),(800,981871590387089498),(814,9150666030035837517881),(819,14228791503),(830,1134993977985957913),(831,1080950782457741424),(836,3547447),(839,1761484),(844,131956832059503),(846,80273610948675),(856,1116971880478384153),(857,1116971880478400537),(860,3481935),(861,3514703),(864,3416411),(867,3514715),(871,1080944184179867760),(877,8560329705972183711912),(884,3481963),(890,702641815480746012),(922,981890284366291008),(1007,927821796849270862),(1021,16980336848),(1024,139104597409992),(1122,3449209),(1133,3481959),(1138,116562125701262),(1148,65894353330339971014918343),(1169,14698602704),(1173,864771402066083904),(1181,16980353224),(1197,3547439),(1227,927847088032440384),(1239,1040445877024571527),(1272,1139543212648317098),(1279,1139531116342493384),(1286,3416427),(1293,132506722140336),(1309,3449191),(1310,954878032853188672),(1315,14832853192),(1323,16980353239),(1327,120410617389210),(1328,14832853207),(1330,118211594494102),(1332,14765629585),(1338,16980582608),(1340,13356005721448725102666),(1349,1040449725517127830),(1355,1085494518957400233),(1360,981899631557959818),(1362,9150666051479267508390),(1364,9298276032309361516649),(1372,1802321),(1389,9150639029324163661929),(1392,1040455772629491847),(1398,127008761258150),(1411,16175038679),(1425,14832820381),(1433,1058462474557808840),(1434,8670987639222433071242),(1438,1117024664487215302),(1466,968387729405624455),(1467,14832697501),(1474,8523413684433464967302),(1477,986406529988247702),(1478,986406526230118547),(1502,128656685785135),(1507,837755296490397713),(1520,14228791441),(1556,9298240006267967209515)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1d3a054c8c501f9 0x4ec1e38087011e 0x64c0c680a90df6 0x16c1238aa509a6) (w 0x1240ee81df02a6 0x217c10485430006 0x216c059828d0036 0x21743fc88610136)) (q (w 0x36400286a28007 0x6c42f82090006 0x218404d885b051a 0x194001c85d0ff2) (w 0x1fe4016883f0c36 0x1714001400580c2 0x11c0d281b48007 0x134c27581150a22))) (q (q (w 0x892024c0b303ce 0x1b6c0a9814b1852 0x21841118049048e 0x9740bd86f70006) (w 0x217c3fc85430412 0xe42e80b30036 0x6d41aa81670099 0xaac0d681a5027a)) (q (w 0x6f40db823b0672 0x16f4430885503ce 0xe42e80b30006 0x216c2e1802f0081) (w 0xb403080050006 0x6c42f87f90a86 0xf1c3fd4003907e 0xec41e38a74800b)))) (q (q (q (w 0xb62a1832b0652 0x13ec28881c70025 0xcac01686b7141a 0x4e4298543065e) (w 0x2172001c3070005 0x215c03580b3032a 0x1adc3608a0d0116 0xcbc195832904ca)) (q (w 0xc343dc402d9056 0x186c03385c1005a 0x6c42f85430006 0x218a016c25d0ff2) (w 0x20ac2a181eb0026 0x217c3fc82090006 0x65c15540138036 0x218c0db82630672))) (q (q (w 0x217411181bd0166 0xb441f82090026 0x19c2e085bd10c2 0x6c42f825d0c36) (w 0xea4001882b0ff2 0x1ae455c83b08027 0x215c00085ef0322 0xea42a1832b0652)) (q (w 0xec40028862805b 0x1b7446d86bb020e 0x1ac059885b0082 0x9741958329005a) (w 0x6c42f87f90a86 0x4c05b885d1056 0x17a403840058006 0x4c002802d8272))))) (q (q (q (q (w 0x6c42f87f90a86 0xb2002c0031056 0x6c42f87f90a86 0x2152009c0031056) (w 0x3a40e44005800a 0x2cc2158444805f 0x11cc1c1823c8093 0x17bc030c86310ae)) (q (w 0x10446d8191020e 0x150c12e804910b6 0x20ac00d885f0ff2 0x2174009800510a6) (w 0xbc42a8003016e 0x22c030402f8216 0x1b7446d86c7020e 0x2154024885b0082))) (q (q (w 0x40c05b801310ba 0x14429802f0f72 0x1fe42a180031056 0xe00d885f04ba) (w 0x172c07540058622 0xcbc194817f1476 0x6c42f885b0a7e 0x215c11988548027)) (q (w 0xb400982410bde 0x217c42d853f1056 0x17a002c0050036 0x2152009c0030bd2) (w 0x17bc017c85700d6 0x97405983111056 0x1400980370006 0xc6402e40138006)))) (q (q (q (w 0xde001830b107e 0x10604e8a8b10a9 0x24a024c10910a9 0x2b8434e80490082) (w 0xc09c80b30356 0x14f442e870b000a 0x4c0c7854110a6 0xc02f801b10be)) (q (w 0x1403688548083 0x31c2198b3c8093 0x6c42a834f0092 0xb402f4049800a) (w 0x217c02488530a82 0xba016c0030036 0x2cc02086c7008a 0x1401683111056))) (q (q (w 0x218a001c25d0006 0x6443748a79006e 0x4c001885d0a7a 0x6c42f832f0656) (w 0xc5c3dc40038206 0x27c40df80d4800b 0x4e0598a9700d2 0x53c04081ef06c9)) (q (w 0x204c18481508037 0x204c00288550006 0x10ac47240038006 0x1440764005869e) (w 0xd7c1018156805b 0x42c18e80ed005a 0x199c09a8094805b 0xaac293838b135e)))))) (q (q (q (q (q (w 0xb4c2d781a9008e 0x26404981fb04aa 0x2c0048179030e 0x1340b680b3004e) (w 0x96458381cc805f 0x74420380050002 0x2c0598027005e 0xbe2ea8188800b)) (q (w 0x5b40bc80b3000a 0xaac12d4005809a 0x2e1402681f1006f 0xda002c0050166) (w 0xccc0b840418166 0x85c0cd807d09ee 0x7040d480810432 0x61c059804100aa))) (q (q (w 0x116002804d02f2 0x212023c0b31679 0x126059827d0baa 0x9f4009801b03e5) (w 0x124023846d0502 0x140bc804d0166 0x160598037008a 0x15d2009c52904b5)) (q (w 0x108447c401b8cce 0x1161a38b32806f 0x6c02280750931 0x4c0af81c10037) (w 0x7d2009c0050166 0x2640b184330baa 0x4c00280b3006e 0x14059801a806f)))) (q (q (q (w 0x6e05981cf0382 0x6ba01bc1d1006d 0x1b6c10f830f001e 0x72c0c081e5045e) (w 0xd8c1a481711436 0x14059833315da 0x6c0e285050026 0x5a007c1d10082)) (q (w 0x140078037069e 0x3e1838850800b 0x1774007802d0461 0x8c42ee82bb0462) (w 0xcc1d58770801f 0x6e534868e8027 0x19f409280ef0ec1 0x27fc152402d8f9a))) (q (q (w 0xd5409f80f700a6 0x83c53284290142 0xce070816100ae 0xde29280af00c5) (w 0xdc02c821d0ad9 0x73429281c10aea 0x15c01780b30556 0x10a40b6801f02ce)) (q (w 0x96c28c8179009a 0x9c0b5825903a2 0x1da00fc0b306aa 0x14105820f0832) (w 0x2cc00f825b0556 0x1e041498234803f 0x10cc21a88a708a2 0x197411540279042))))) (q (q (q (q (w 0xde29a868e805f 0x32003c003000d 0xc01a400d8006 0xd62e080a48007) (w 0x1063ef85410d9d 0x1d82022cbc70e95 0x1ac43d440478b66 0x1d6409587a28093)) (q (w 0xc7405d8002809b 0x1e7c3c583090052 0xf6c01d80cc8007 0xe242f780370f3a) (w 0x2cc03540518562 0x9d40ad87a1000a 0xc028817d0d12 0x8042a180290562))) (q (q (w 0xc1c3c940038612 0x47c0588003000b 0x3bc00c83090052 0x29a2001c30b01a6) (w 0xfe218868f007e 0x12001c30d0006 0x291c01680e1001a 0x1e7c3c580291276)) (q (w 0xc24100830b01a6 0xc3401f811f0f46 0xa4c07780030032 0xc2401484330f52) (w 0x10c401f811f0036 0xe186801901de 0x86c347801d0709 0x3bc00d80030cfe)))) (q (q (q (w 0x2c8c09b4003861a 0x1f2a002c30d0006 0x1c357400d8d66 0x13740ac83430086) (w 0x25c1da83b307ee 0x1d443ad827304ea 0x49405882530e86 0x63c35d8293046a)) (q (w 0x7642de817d0d12 0x1f0c0a984ce800f 0xc8c1fb81e10676 0x1d043e382c50f76) (w 0x134c35d895b000e 0x116411a818f02fa 0x1e14985bd03b2 0x3c2f0823d0c81))) (q (q (w 0x3400381f7005a 0x10cc34783c7072a 0xc40028499160e 0xc2c0698003026e) (w 0xc240148019061a 0x8c0004003886a 0x95c21440058106 0x3600f8032800f)) (q (w 0x8dc0ec83fd008d 0x1264583804f0092 0x34c00c84330906 0x146418c81e901ca) (w 0x762088003023a 0x76411a8353109d 0x10cc58384d3009e 0x34c267801914c2))))))) (q (q (q (q (q (q (w 0x1bc03c802500f6 0xc01485c1003a 0xd540038429086a 0x7618b800b0186) (w 0x2443a582e10ec1 0x200436380110262 0xd041cf83f301ae 0xe040bb804f0b2a)) (q (w 0x10cc218868f160e 0x10d4001801901de 0xc4c00580fb07da 0x418b80290012) (w 0x2dd418c80d3177a 0x10a402b80cf0236 0x30c00e801f06aa 0xf1c13480268023))) (q (q (w 0x126426981c90b2a 0x133c5de8433160e 0x1ec002802901a6 0xc5c18c806f004a) (w 0x7400f8011023a 0x30c08580090006 0x2b408b400586aa 0x140068007001e)) (q (w 0x16061800b06aa 0x3600780ad01d9 0x3e34784710299 0x77c0cb85a90931) (w 0x256c0078b070b2a 0x1a3c02d800d02fa 0xc5c11f400d8006 0x45c03c80d300b6)))) (q (q (q (w 0x291c58385950626 0x45c0be895b0862 0x34c03d8175001a 0x1bc219822d00f2) (w 0x360a680050006 0x30455480ff15b5 0x10cc2ca802f04d2 0xa4458383c7046e)) (q (w 0x5ec37b800316ee 0x3ea007c2a1022e 0x2407783e11246 0xd402240118016) (w 0x1a00ec117009a 0x74072800f0696 0x10d400580190022 0x33c18983170052))) (q (q (w 0x34c5ba8175023a 0x14061800d0632 0x2a841a58290801f 0x2c00480e5000e) (w 0x4ac3ca40078186 0x1c005c09f0e9a 0x47421a80030032 0x240078b3516ea)) (q (w 0xc4c18c80050282 0xc4c00880c3001a 0x1e061800d023a 0x1bc18980110239) (w 0x4c439a40098186 0xacc3a5400d8c6a 0x4c414580d904e2 0x211a007c1db03ae))))) (q (q (q (q (w 0x7840ea802b0262 0x1a7c014803d001e 0x5f4344895b02f6 0x340028699062e) (w 0xfac1ca823d0626 0x34c2ca801906ce 0x30c062803b160e 0x240018435000e)) (q (w 0x24033804a8013 0xddc0004009800a 0x24003868f0932 0x129c0a1400f8632) (w 0x15c11984330856 0xc640048037001e 0x4a002c005000e 0x260ab800781de))) (q (q (w 0x14007c003086a 0x260018008800b 0x1e0018435000d 0xc0ab820304c1) (w 0x3c45c64007800e 0x27c4954011817e 0x1a3c53084830346 0x297c00880050856)) (q (w 0x760018b8b0172 0x3941bd827f0de9 0x14001801d01e6 0x1124020401d8022) (w 0xb7c0978015044e 0x51c0a28b070052 0xdec05186f50292 0x3940f4845d062e)))) (q (q (q (w 0x1400180cf01e6 0x4600e80570022 0x27c00acbe11245 0x543a6401f886a) (w 0x1e5421a80190256 0x4429c8003003e 0x1c008c01d07ea 0x2340c58038800f)) (q (w 0x65c03f40158112 0x28f40ed83b303be 0x1d8200ec3c7108a 0x1d2c16c82e10a5a) (w 0x256c00e813101b2 0x63c0be869f0d76 0xe7c2ca81d902f6 0x2c1c080b50cce))) (q (q (w 0x10cc00c804f0392 0x1c0018337086a 0x34c18b80290216 0x1262005c68f0632) (w 0x265c08040018002 0x20a43ca884f10a2 0x1eac2a784b6803b 0x7409687a90f32)) (q (w 0x12642348b23014e 0x34c2198003006e 0x10d400c83190002 0x1a3c1cd80148003) (w 0x1cc22480050862 0x1c1f084350002 0xc01040018016 0x4a002c0ef0002)))))) (q (w 0xc0008005086a 0x3452b801a8003 0xc008801903fa 0x621a80090002) (w 0x5c0008313001d 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h16 h43 h95 h97 h108 h112 h114
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4026,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1187,Z2103,Z3220⟩,⟨⟨Z347,(R Z4122 u43 43),Z347,Z347⟩,(R u95 Z1384 95),(R u112 Z2367 112),Z3574⟩,⟨(R Z719 u80 80),Z1545,Z2726,Z3832⟩,⟨(R u82 Z997 82),Z1888,Z2947,Z3936⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4046,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1235,(R u108 Z2198 108),(R u63 Z3241 63)⟩,⟨⟨(R u65 Z449 65),Z4160,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1432,Z2512,Z3615⟩,⟨(R u16 Z779 16),(R u95 Z1634 95),Z2779,Z3868⟩,⟨Z1048,(R u98 Z1944 98),Z2994,Z3955⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4067,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1285,(R u108 Z2265 108),Z3328⟩,⟨Z554,(R Z1469 u31 31),Z2619,Z3735⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1768 u43 43),(R u63 Z2814 63),Z3897⟩,⟨(R u82 Z1107 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3031 63),Z3973⟩⟩,⟨⟨⟨Z310,Z4099,Z310,Z310⟩,Z1344,(R Z2324 u111 111),Z3491⟩,⟨Z638,Z1504,Z2673,Z3800⟩,⟨Z949,(R u108 (R u98 Z1827 98) 108),Z2897,Z3917⟩,⟨(R Z1154 u31 31),(R u112 Z2052 112),(R u63 Z3127 63),(R Z3995 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4031,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1191,(R Z2114 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z401 u80 80),Z4129,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1398,(R u112 Z2371 112),Z3579⟩,⟨(R Z723 u80 80),(R u127 (R u95 Z1586 95) 127),(R (R Z2748 u119 119) u125 125),Z3839⟩,⟨(R u82 Z1007 82),Z1898,(R (R Z2960 u123 123) u125 125),Z3940⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4050,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1248,(R (R Z2222 u111 111) u123 123),(R u63 Z3265 63)⟩,⟨⟨Z497,Z4164,Z497,Z497⟩,Z1439,(R (R Z2538 u97 97) u114 114),Z3620⟩,⟨(R u16 Z785 16),(R u34 (R u1 Z1663 1) 34),Z2787,Z3876⟩,⟨Z1064,Z1958,Z3001,Z3959⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4074,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1293 18),(R u108 Z2269 108),Z3337⟩,⟨(R Z589 u44 44),(R u95 Z1474 95),(R (R Z2641 u119 119) u123 123),Z3741⟩,⟨(R u82 Z903 82),Z1780,(R u63 Z2821 63),Z3901⟩,⟨(R u82 Z1115 82),Z2021,Z3080,Z3978⟩⟩,⟨⟨⟨Z319,Z4108,Z319,Z319⟩,Z1355,Z2329,Z3500⟩,⟨Z651,Z1513,Z2681,Z3806⟩,⟨Z961,(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128),Z3921⟩,⟨Z1158,(R u112 Z2057 112),(R u63 Z3137 63),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4035,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1218,(R u108 (R u98 Z2145 98) 108),(R Z3229 u128 128)⟩,⟨⟨(R Z405 u80 80),Z4143,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1403,(R u63 Z2396 63),Z3593⟩,⟨(R u16 Z729 16),(R u127 (R u95 Z1594 95) 127),Z2753,Z3854⟩,⟨(R u82 Z1011 82),Z1905,Z2966,Z3944⟩⟩,⟨⟨⟨Z161,Z4055,Z161,Z161⟩,Z1265,(R u112 (R u108 Z2254 108) 112),(R u63 Z3271 63)⟩,⟨Z518,Z1447,(R u34 (R u18 Z2560 18) 34),Z3651⟩,⟨(R u16 Z794 16),(R u34 (R Z1729 u2 2) 34),Z2794,Z3881⟩,⟨Z1072,Z1979,(R Z3012 u114 114),Z3963⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4078,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1316 82),Z2291,Z3439⟩,⟨Z621,Z1479,(R (R Z2646 u119 119) u123 123),Z3773⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1790,Z2859,Z3906⟩,⟨Z1129,Z2040,(R Z3094 u44 44),Z3982⟩⟩,⟨⟨⟨Z333,Z4112,Z333,Z333⟩,(R Z1363 u31 31),(R u112 Z2357 112),Z3538⟩,⟨Z657,Z1529,(R Z2694 u114 114),Z3816⟩,⟨Z967,Z1852,(R Z2911 u128 128),Z3925⟩,⟨(R u95 Z1166 95),Z2083,Z3177,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4040,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1226,(R u108 (R u98 Z2157 98) 108),(R u63 Z3235 63)⟩,⟨⟨(R u65 Z437 65),Z4156,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1413,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3602⟩,⟨(R Z750 u31 31),(R u127 (R u95 Z1599 95) 127),Z2763,Z3861⟩,⟨Z1025,(R u98 Z1937 98),Z2977,Z3949⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4062,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1277,(R u108 Z2258 108),Z3319⟩,⟨Z545,Z1455,Z2604,Z3684⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2804 u114 114),Z3885⟩,⟨(R u18 Z1081 18),Z1985,(R u63 Z3019 63),Z3967⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4087,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1332 82),Z2307,Z3465⟩,⟨Z628,Z1500,Z2656,Z3787⟩,⟨Z934,(R Z1795 u97 97),Z2880,Z3913⟩,⟨Z1142,(R u112 Z2045 112),(R u108 Z3117 108),Z3988⟩⟩,⟨⟨⟨Z343,(R Z4118 u43 43),Z343,Z343⟩,(R u95 Z1368 95),Z2362,Z3543⟩,⟨Z665,Z1539,Z2700,Z3827⟩,⟨(R u18 Z972 18),Z1881,Z2934,Z3930⟩,⟨Z1182,Z2094,Z3198,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4028,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1188,Z2106,Z3221⟩,⟨⟨Z349,(R Z4123 u43 43),Z349,Z349⟩,(R Z1391 u123 123),(R u112 Z2368 112),Z3575⟩,⟨(R Z720 u80 80),Z1546,Z2732,Z3833⟩,⟨(R u82 Z998 82),Z1892,Z2948,Z3937⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4047,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1236,(R u108 Z2200 108),(R u63 Z3242 63)⟩,⟨⟨(R u65 Z450 65),Z4161,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1433,Z2513,Z3616⟩,⟨(R u16 Z780 16),(R u95 Z1637 95),Z2781,Z3873⟩,⟨Z1053,(R u98 Z1948 98),Z2995,Z3956⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4068 u43 43),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1286,(R u112 (R u108 Z2266 108) 112),Z3331⟩,⟨Z556,(R Z1470 u31 31),Z2620,Z3737⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1770 u43 43),(R u63 Z2815 63),Z3898⟩,⟨(R u82 Z1108 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3036 63),Z3975⟩⟩,⟨⟨⟨Z314,Z4101,Z314,Z314⟩,Z1345,(R (R Z2325 u111 111) u125 125),Z3493⟩,⟨Z647,Z1507,Z2678,Z3801⟩,⟨Z950,(R u98 Z1828 98),Z2898,Z3918⟩,⟨(R Z1155 u31 31),Z2053,(R u63 Z3128 63),(R Z3996 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1192,(R Z2115 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z402,Z4130,Z402,Z402⟩,Z1400,Z2374,Z3582⟩,⟨Z724,(R u127 (R u95 Z1588 95) 127),(R (R Z2750 u119 119) u125 125),Z3840⟩,⟨(R u82 Z1008 82),(R Z1900 u97 97),(R (R Z2961 u123 123) u125 125),Z3941⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4051,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1256,(R u112 (R u108 Z2250 108) 112),(R u63 Z3266 63)⟩,⟨⟨(R Z509 u66 66),Z4165,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1441,(R (R Z2539 u97 97) u114 114),Z3639⟩,⟨(R u16 Z788 16),(R u34 (R u1 Z1666 1) 34),Z2788,Z3877⟩,⟨Z1065,Z1973,Z3003,Z3960⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4075,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1299 18),(R u108 Z2273 108),Z3339⟩,⟨(R u108 Z607 108),(R u95 Z1475 95),(R (R Z2642 u119 119) u123 123),Z3756⟩,⟨(R u82 Z906 82),Z1781,(R u63 Z2823 63),Z3902⟩,⟨(R u82 Z1119 82),Z2027,Z3084,Z3979⟩⟩,⟨⟨⟨Z320,Z4109,Z320,Z320⟩,Z1356,Z2335,Z3506⟩,⟨Z652,Z1515,Z2682,Z3809⟩,⟨Z962,(R u108 (R u98 Z1839 98) 108),(R (R Z2907 u119 119) u128 128),Z3922⟩,⟨(R u95 Z1160 95),Z2060,(R u63 Z3138 63),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1222,(R u98 Z2148 98),(R u63 Z3232 63)⟩,⟨⟨(R u1 Z417 1),Z4153,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1404,(R u63 Z2398 63),Z3594⟩,⟨Z735,(R u127 (R u95 Z1595 95) 127),Z2755,Z3858⟩,⟨(R u82 Z1012 82),(R u34 Z1911 34),Z2969,Z3945⟩⟩,⟨⟨⟨Z186,Z4059,Z186,Z186⟩,Z1268,(R u112 (R u108 Z2255 108) 112),(R u63 Z3273 63)⟩,⟨Z520,Z1452,(R u34 (R u18 Z2561 18) 34),Z3670⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),Z2795,Z3882⟩,⟨Z1074,Z1982,(R Z3013 u114 114),Z3964⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4079,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1319 82),Z2299,Z3462⟩,⟨Z622,(R u95 Z1484 95),Z2647,Z3774⟩,⟨Z917,Z1791,Z2866,(R Z3907 u43 43)⟩,⟨Z1130,Z2041,(R Z3096 u44 44),Z3983⟩⟩,⟨⟨⟨Z335,Z4113,Z335,Z335⟩,(R Z1364 u31 31),(R u112 Z2358 112),Z3539⟩,⟨Z659,Z1530,(R Z2696 u114 114),Z3817⟩,⟨Z969,Z1866,Z2912,Z3926⟩,⟨(R u95 Z1169 95),(R Z2086 u43 43),Z3190,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4042,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1228,(R u108 (R u98 Z2158 98) 108),(R u63 Z3237 63)⟩,⟨⟨(R u65 Z443 65),Z4157,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1414,Z2488,Z3603⟩,⟨(R u95 Z764 95),(R u95 Z1600 95),Z2767,Z3862⟩,⟨Z1027,(R u98 Z1938 98),Z2978,(R Z3950 u43 43)⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4063,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1280,(R u108 Z2259 108),Z3324⟩,⟨Z547,Z1456,Z2608,Z3686⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,(R Z2805 u114 114),Z3886⟩,⟨(R u18 Z1087 18),Z1997,(R u63 Z3023 63),Z3969⟩⟩,⟨⟨⟨Z300,Z4091,Z300,Z300⟩,(R u82 Z1334 82),Z2309,Z3467⟩,⟨Z630,Z1501,Z2657,Z3789⟩,⟨Z935,(R Z1796 u97 97),Z2881,Z3914⟩,⟨Z1145,(R u112 Z2046 112),(R (R Z3119 u123 123) u128 128),Z3989⟩⟩,⟨⟨⟨Z344,(R Z4119 u43 43),Z344,Z344⟩,(R u95 Z1373 95),Z2363,Z3553⟩,⟨Z669,Z1540,Z2721,Z3828⟩,⟨(R u18 Z981 18),Z1882,Z2935,Z3932⟩,⟨Z1184,Z2096,Z3199,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4029,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1189,Z2109,Z3222⟩,⟨⟨(R u16 Z361 16),Z4127,(R u16 Z361 16),(R u16 Z361 16)⟩,Z1394,(R u112 Z2369 112),Z3577⟩,⟨(R Z721 u80 80),Z1547,Z2736,Z3835⟩,⟨(R u82 Z999 82),Z1893,Z2958,Z3938⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1242,(R u108 Z2205 108),(R u63 Z3244 63)⟩,⟨⟨(R u65 Z452 65),Z4162,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1437,Z2525,Z3617⟩,⟨(R u16 Z782 16),Z1643,Z2782,Z3874⟩,⟨Z1058,(R u98 Z1949 98),Z2997,Z3957⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4069,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1288,(R u112 (R u108 Z2267 108) 112),Z3333⟩,⟨Z557,(R Z1471 u31 31),Z2623,Z3738⟩,⟨(R u82 Z901 82),Z1777,(R u63 Z2817 63),Z3899⟩,⟨(R u82 Z1109 82),(R (R Z2010 u111 111) u119 119),Z3071,Z3976⟩⟩,⟨⟨⟨Z316,(R Z4103 u43 43),Z316,Z316⟩,Z1349,(R (R Z2326 u111 111) u125 125),Z3495⟩,⟨Z648,Z1509,Z2679,Z3803⟩,⟨Z952,(R u98 Z1829 98),Z2901,Z3919⟩,⟨Z1156,(R u112 Z2054 112),(R u63 Z3135 63),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4033,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1202,(R u34 Z2122 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z403 u80 80),Z4131,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1401,Z2375,Z3589⟩,⟨(R u16 Z725 16),(R u127 (R u95 Z1589 95) 127),(R Z2751 u125 125),Z3841⟩,⟨(R u82 Z1009 82),(R Z1901 u97 97),(R (R Z2964 u123 123) u125 125),Z3942⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4053,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1259,(R u108 Z2252 108),(R u63 Z3268 63)⟩,⟨⟨Z512,Z4166,Z512,Z512⟩,Z1444,(R u34 (R u18 Z2551 18) 34),Z3641⟩,⟨(R u16 Z789 16),(R u34 (R u1 Z1668 1) 34),Z2789,Z3879⟩,⟨Z1069,Z1974,Z3004,Z3961⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4076,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1303 18),Z2276,Z3341⟩,⟨(R Z612 u80 80),(R u95 Z1476 95),(R Z2643 u119 119),Z3763⟩,⟨(R u82 Z907 82),Z1782,(R u63 Z2824 63),Z3903⟩,⟨(R u82 Z1120 82),Z2030,(R Z3092 u44 44),Z3980⟩⟩,⟨⟨⟨Z330,Z4110,Z330,Z330⟩,Z1357,Z2339,Z3517⟩,⟨Z653,Z1516,Z2691,Z3810⟩,⟨Z963,(R u108 (R u98 Z1840 98) 108),(R (R Z2909 u119 119) u128 128),Z3923⟩,⟨Z1161,Z2064,(R u63 Z3139 63),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4038,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1223,(R u98 Z2151 98),(R u63 Z3233 63)⟩,⟨⟨(R u1 Z420 1),Z4154,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1407,(R u63 Z2402 63),Z3595⟩,⟨Z739,(R u127 (R u95 Z1597 95) 127),Z2757,Z3859⟩,⟨Z1021,(R u98 Z1932 98),Z2972,Z3946⟩⟩,⟨⟨⟨Z187,Z4060,Z187,Z187⟩,Z1271,(R u112 (R u108 Z2256 108) 112),Z3317⟩,⟨Z524,Z1453,Z2594,Z3680⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),Z2799,Z3883⟩,⟨Z1076,Z1983,(R Z3015 u114 114),Z3965⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4081 u43 43),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1323 82),Z2300,Z3463⟩,⟨Z624,(R u95 Z1485 95),Z2652,Z3784⟩,⟨Z922,Z1792,Z2872,Z3908⟩,⟨Z1136,(R u112 Z2042 112),(R u108 Z3111 108),Z3984⟩⟩,⟨⟨⟨Z336,(R Z4114 u43 43),Z336,Z336⟩,(R Z1366 u31 31),(R u112 Z2359 112),Z3540⟩,⟨Z660,Z1536,(R Z2697 u114 114),Z3823⟩,⟨Z970,Z1874,Z2922,Z3928⟩,⟨(R u95 Z1172 95),Z2091,Z3195,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4044,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1229,(R u98 Z2160 98),(R u63 Z3238 63)⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1415,Z2499,Z3613⟩,⟨(R (R Z772 u80 80) u111 111),Z1606,Z2768,Z3864⟩,⟨Z1037,(R u98 Z1942 98),Z2991,Z3951⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4064,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1282,(R u112 (R u108 Z2261 108) 112),Z3325⟩,⟨Z548,Z1464,Z2615,Z3706⟩,⟨(R u82 (R u65 Z862 65) 82),Z1752,(R u63 Z2808 63),Z3895⟩,⟨(R u18 Z1094 18),(R (R Z2005 u111 111) u119 119),(R u63 Z3025 63),(R Z3970 u43 43)⟩⟩,⟨⟨⟨Z308,Z4093,Z308,Z308⟩,Z1341,Z2320,Z3488⟩,⟨Z632,Z1502,Z2664,Z3791⟩,⟨Z938,(R u34 Z1802 34),Z2883,Z3915⟩,⟨(R Z1151 u31 31),Z2047,(R u63 Z3125 63),Z3991⟩⟩,⟨⟨⟨Z345,(R Z4120 u43 43),Z345,Z345⟩,(R u95 Z1378 95),Z2364,Z3559⟩,⟨Z671,Z1541,Z2722,Z3829⟩,⟨(R u18 Z983 18),Z1886,Z2938,Z3934⟩,⟨Z1185,Z2097,Z3200,(R Z4023 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4030,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1190,(R Z2112 u97 97),Z3223⟩,⟨⟨(R u16 Z362 16),Z4128,(R u16 Z362 16),(R u16 Z362 16)⟩,Z1397,(R u112 Z2370 112),Z3578⟩,⟨Z722,(R u127 (R u95 Z1583 95) 127),(R (R Z2747 u119 119) u125 125),Z3837⟩,⟨(R u82 Z1000 82),Z1894,(R (R Z2959 u123 123) u125 125),Z3939⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4049,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1247,Z2211,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R Z484 u2 2),Z4163,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1438,(R (R Z2537 u97 97) u114 114),Z3619⟩,⟨(R u16 Z783 16),(R (R Z1658 u80 80) u128 128),Z2783,Z3875⟩,⟨Z1059,Z1955,Z2998,Z3958⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4073,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1290 18),(R u112 (R u108 Z2268 108) 112),Z3335⟩,⟨Z558,(R Z1473 u31 31),Z2630,Z3739⟩,⟨(R u82 Z902 82),Z1778,(R u63 Z2820 63),Z3900⟩,⟨(R u82 Z1113 82),Z2011,Z3075,Z3977⟩⟩,⟨⟨⟨Z317,Z4104,Z317,Z317⟩,Z1350,(R (R Z2328 u111 111) u125 125),Z3496⟩,⟨Z650,Z1510,Z2680,Z3805⟩,⟨Z953,(R u108 (R u98 Z1836 98) 108),Z2904,Z3920⟩,⟨(R u95 Z1157 95),(R u112 Z2055 112),(R u63 Z3136 63),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4034,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1217,(R u34 Z2125 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z404 u80 80),Z4132,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1402,Z2380,Z3591⟩,⟨(R u16 Z726 16),(R u127 (R u95 Z1592 95) 127),(R (R Z2752 u119 119) u125 125),Z3849⟩,⟨(R u82 Z1010 82),(R Z1903 u97 97),Z2965,Z3943⟩⟩,⟨⟨⟨Z139,(R Z4054 u43 43),Z139,Z139⟩,Z1260,(R u108 Z2253 108),(R u63 Z3269 63)⟩,⟨⟨Z515,Z4167,Z515,Z515⟩,Z1446,(R u34 (R u18 Z2557 18) 34),Z3644⟩,⟨(R u16 Z791 16),(R u34 (R u1 Z1669 1) 34),Z2793,Z3880⟩,⟨Z1070,Z1976,Z3010,Z3962⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4077,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1306 18),Z2289,Z3415⟩,⟨Z618,Z1478,(R (R Z2645 u119 119) u123 123),Z3765⟩,⟨(R u82 Z910 82),Z1789,(R u63 Z2826 63),Z3904⟩,⟨(R u82 Z1121 82),(R u112 Z2039 112),Z3093,Z3981⟩⟩,⟨⟨⟨Z331,Z4111,Z331,Z331⟩,Z1361,(R u112 Z2356 112),Z3536⟩,⟨Z654,Z1526,Z2692,Z3813⟩,⟨Z964,(R u98 Z1841 98),(R (R Z2910 u119 119) u128 128),Z3924⟩,⟨(R u95 Z1163 95),Z2070,(R u63 Z3140 63),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4039 u43 43),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1225,(R u108 (R u98 Z2154 98) 108),(R u63 Z3234 63)⟩,⟨⟨(R u1 Z423 1),Z4155,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1410,(R u112 (R u108 Z2472 108) 112),Z3596⟩,⟨Z742,(R u127 (R u95 Z1598 95) 127),Z2762,Z3860⟩,⟨Z1023,(R u98 Z1936 98),Z2975,Z3947⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4061,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1274,(R u108 Z2257 108),Z3318⟩,⟨Z529,Z1454,Z2598,Z3682⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),(R Z2802 u114 114),Z3884⟩,⟨(R u18 Z1077 18),Z1984,(R Z3017 u114 114),Z3966⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4083,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1329 82),Z2302,Z3464⟩,⟨Z626,(R Z1498 u125 125),Z2655,Z3786⟩,⟨Z926,(R Z1794 u97 97),Z2879,Z3912⟩,⟨Z1141,Z2043,Z3112,Z3986⟩⟩,⟨⟨⟨Z341,(R Z4116 u43 43),Z341,Z341⟩,(R Z1367 u31 31),Z2361,Z3542⟩,⟨Z664,Z1538,(R Z2699 u114 114),Z3826⟩,⟨(R u18 Z971 18),Z1880,Z2933,(R Z3929 u43 43)⟩,⟨(R Z1178 u119 119),Z2093,Z3197,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4045,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1231,(R u98 Z2163 98),(R u63 Z3239 63)⟩,⟨⟨(R u65 Z447 65),Z4159,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1429,Z2511,Z3614⟩,⟨(R u16 Z778 16),(R Z1628 u31 31),Z2776,Z3866⟩,⟨Z1038,(R u98 Z1943 98),Z2992,Z3953⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4065,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1283,(R u112 (R u108 Z2262 108) 112),Z3327⟩,⟨Z551,Z1465,Z2616,Z3733⟩,⟨(R u82 (R u65 Z864 65) 82),Z1765,(R u63 Z2811 63),Z3896⟩,⟨(R u82 Z1103 82),(R Z2006 u111 111),(R u63 Z3029 63),Z3971⟩⟩,⟨⟨⟨Z309,Z4095,Z309,Z309⟩,Z1343,(R (R Z2323 u111 111) u125 125),Z3489⟩,⟨Z634,Z1503,Z2665,Z3792⟩,⟨Z941,(R u98 Z1826 98),Z2884,Z3916⟩,⟨(R Z1153 u31 31),(R u112 Z2051 112),(R u63 Z3126 63),Z3994⟩⟩,⟨⟨⟨Z346,(R Z4121 u43 43),Z346,Z346⟩,(R u95 Z1379 95),Z2365,Z3572⟩,⟨Z703,Z1542,Z2724,Z3830⟩,⟨(R u18 Z985 18),Z1887,Z2946,Z3935⟩,⟨Z1186,Z2102,Z3201,Z4024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
