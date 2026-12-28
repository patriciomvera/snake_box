import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2076580 : Store4 := (node (node (node (node (node (lf 155655) (lf 1396146124410372118) (lf 16712106216) (lf 155655)) (node (lf 3691192343) (lf 1441187618913452080) (lf 3408193) (lf 3691192343)) (node (lf 88521223381137) (lf 136903761928345) (lf 83572547584016) (lf 88521223381137)) (node (lf 1360147563759878182) (lf 139104127639757) (lf 136354877866086) (lf 1360147563759878182))) (node (node (lf 92919001391241) (lf 1531963) (lf 3162371) (lf 92919001391241)) (node (lf 88520954929289) (lf 5436416071) (lf 3277139) (lf 88520954929289)) (node (lf 127005875314855) (lf 6241853521) (lf 131951596797976) (lf 127005875314855)) (node (lf 62126769446929) (lf 62129856913489) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 1187975) (lf 68723839311931) (lf 3490073) (lf 1187975)) (node (lf 85772310036618) (lf 5436416017) (lf 3162467) (lf 85772310036618)) (node (lf 15637815465) (lf 128108608643239) (lf 128654538260526) (lf 15637815465)) (node (lf 8855234388183685070992) (lf 1666395641519685682) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 5570453523) (lf 139100906021045) (lf 3457327) (lf 5570453523)) (node (lf 19193397274) (lf 14832836821) (lf 3375481) (lf 19193397274)) (node (lf 3288703019) (lf 1117020816129196200) (lf 138550948364346) (lf 3288703019)) (node (lf 1089973376486105234) (lf 134706483601589) (lf 1089973376486105234) (lf 1089973376486105234)))) (node (node (node (lf 1204363) (lf 12282282134) (lf 68727329235005) (lf 1204363)) (node (lf 3691175943) (lf 106115557105825) (lf 3547567) (lf 3691175943)) (node (lf 88521156264080) (lf 8389369941) (lf 105562780467216) (lf 88521156264080)) (node (lf 11745452199) (lf 132507057627309) (lf 136355146301546) (lf 11745452199))) (node (node (lf 2885902347) (lf 1414163272302936090) (lf 3350935) (lf 2885902347)) (node (lf 972865490711134356) (lf 15638143177) (lf 3490135) (lf 972865490711134356)) (node (lf 127005875298439) (lf 63229100089443) (lf 105563585773596) (lf 127005875298439)) (node (lf 106114751783081) (lf 13577312605488510992432) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 95667176423558) (lf 68723839311925) (lf 3440927) (lf 95667176423558)) (node (lf 51131384569883) (lf 7718215763) (lf 3375473) (lf 51131384569883)) (node (lf 10994736874783114616842) (lf 15503999142) (lf 1490998) (lf 10994736874783114616842)) (node (lf 11289920813158069854226) (lf 134156727894194) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 12013723795) (lf 106115557138589) (lf 3359031) (lf 12013723795)) (node (lf 2214830105) (lf 5973368855) (lf 3187075) (lf 2214830105)) (node (lf 12684992683) (lf 15839617250) (lf 131954281152576) (lf 12684992683)) (node (lf 4094107701) (lf 139104664330421) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 4764917767) (lf 35737953558553) (lf 1711436585126035516) (lf 4764917767)) (node (lf 100615582834823) (lf 12953452704) (lf 3260741) (lf 100615582834823)) (node (lf 1482921) (lf 8389369885) (lf 131951059927056) (lf 1482921)) (node (lf 35737416622121) (lf 7584211051) (lf 138554572243056) (lf 35737416622121))) (node (node (lf 1400971) (lf 102816351084699) (lf 3547567) (lf 1400971)) (node (lf 1269787) (lf 6241787981) (lf 3293533) (lf 1269787)) (node (lf 1384489) (lf 16242229475) (lf 131951865233436) (lf 1384489)) (node (lf 106114751766673) (lf 16175169768) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 10035389090458612408328) (lf 68723570810909) (lf 3178789) (lf 10035389090458612408328)) (node (lf 121508719763613) (lf 6241820755) (lf 3539313) (lf 121508719763613)) (node (lf 102816082649227) (lf 132506789404873) (lf 133053121708086) (lf 102816082649227)) (node (lf 102816485367955) (lf 68727597867123) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 14161436819) (lf 139101174472861) (lf 3211577) (lf 14161436819)) (node (lf 4362346521) (lf 1777753) (lf 3416479) (lf 4362346521)) (node (lf 15906250925) (lf 1941613) (lf 1884262) (lf 15906250925)) (node (lf 16443154611) (lf 1135043461982617780) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 11208417415) (lf 66524816023593) (lf 139104597409980) (lf 11208417415)) (node (lf 84628054144109948558278664) (lf 1745101) (lf 3211591) (lf 84628054144109948558278664)) (node (lf 56628540203047) (lf 138553297895628) (lf 100065759117336) (lf 56628540203047)) (node (lf 35737416605713) (lf 7449960495) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 112710479126669) (lf 102816283967642) (lf 3490065) (lf 112710479126669)) (node (lf 3959644179) (lf 15906480269) (lf 3440993) (lf 3959644179)) (node (lf 7046897705) (lf 61029942616135) (lf 100067235512366) (lf 7046897705)) (node (lf 132504104607913) (lf 1990771) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 5570207763) (lf 106115557187757) (lf 3309861) (lf 5570207763)) (node (lf 8117414157133615939724) (lf 6241820693) (lf 3506547) (lf 8117414157133615939724)) (node (lf 837765199746654346) (lf 136905372803273) (lf 1523770) (lf 837765199746654346)) (node (lf 133603213631667) (lf 139104933028083) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 99516339658901) (lf 9298010295745849426076) (lf 3522875) (lf 99516339658901)) (node (lf 532513) (lf 729113) (lf 3441023) (lf 532513)) (node (lf 61026184060967) (lf 68726792233005) (lf 2031736) (lf 61026184060967)) (node (lf 1499191) (lf 1693419988130267224) (lf 1499191) (lf 1499191))))) (node (node (node (node (lf 141838208024582) (lf 100617327796375) (lf 16712106200) (lf 141838208024582)) (node (lf 204823) (lf 1441187618913452064) (lf 3440961) (lf 204823)) (node (lf 106113677893785) (lf 136354006204616) (lf 85771570872336) (lf 106113677893785)) (node (lf 97318524510375) (lf 139104127639725) (lf 138553901154406) (lf 97318524510375))) (node (node (lf 110511187435657) (lf 33539064487963) (lf 3187075) (lf 110511187435657)) (node (lf 119307817394327) (lf 7047094345) (lf 3342675) (lf 119307817394327)) (node (lf 100617059360903) (lf 193520221224992) (lf 136349643374616) (lf 100617059360903)) (node (lf 106114751783085) (lf 62129856913457) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 1433745) (lf 68723570860077) (lf 3522841) (lf 1433745)) (node (lf 102264984453258) (lf 7583965201) (lf 3424615) (lf 102264984453258)) (node (lf 1044931881915957384) (lf 15571149026) (lf 131953073193006) (lf 1044931881915957384)) (node (lf 8855301943827363070096) (lf 1666395090623021106) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 10403094675) (lf 103916399599773) (lf 3506479) (lf 10403094675)) (node (lf 19193397270) (lf 16443449557) (lf 3424633) (lf 19193397270)) (node (lf 7315267629) (lf 1925227) (lf 1572928) (lf 7315267629)) (node (lf 1482805) (lf 139104933028053) (lf 1482805) (lf 1482805)))) (node (node (node (lf 9799024774) (lf 100617260679318) (lf 1711436585663037532) (lf 9799024774)) (node (lf 188423) (lf 12953551024) (lf 3178821) (lf 188423)) (node (lf 105563922071696) (lf 6241820701) (lf 1179664) (lf 105563922071696)) (node (lf 96768768688294) (lf 139104127393965) (lf 138554169589866) (lf 96768768688294))) (node (node (lf 10403029131) (lf 1414162721943142426) (lf 3449251) (lf 10403029131)) (node (lf 972861642219094152) (lf 14564270217) (lf 3539287) (lf 972861642219094152)) (node (lf 819750800968704134) (lf 194620672491619) (lf 1277980) (lf 819750800968704134)) (node (lf 132503030849705) (lf 13577312605488510795824) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 1187857) (lf 35738221912093) (lf 3473695) (lf 1187857)) (node (lf 88521223397525) (lf 1522279351851835410) (lf 3457393) (lf 88521223397525)) (node (lf 102816082665643) (lf 1908841) (lf 126456051843126) (lf 102816082665643)) (node (lf 102816619602099) (lf 134156727763122) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 14161207443) (lf 139101174472885) (lf 3424567) (lf 14161207443)) (node (lf 4362346525) (lf 188022394601542) (lf 3219847) (lf 4362346525)) (node (lf 11611234445) (lf 129758144512170) (lf 133053792796736) (lf 11611234445)) (node (lf 7852204085) (lf 1135043461982863540) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 4765048839) (lf 66524816023607) (lf 139104664527069) (lf 4765048839)) (node (lf 83573018345606) (lf 178126521466952) (lf 3293509) (lf 83573018345606)) (node (lf 1482925) (lf 12839492372788570325020) (lf 136349106503696) (lf 1482925)) (node (lf 35737416622097) (lf 7584211047) (lf 138555109113976) (lf 35737416622097))) (node (node (lf 11476885643) (lf 103366643826858) (lf 3383707) (lf 11476885643)) (node (lf 1946378259) (lf 7315529805) (lf 3318163) (lf 1946378259)) (node (lf 3825541159) (lf 16242262243) (lf 133051376877596) (lf 3825541159)) (node (lf 132504104607917) (lf 132506990739632) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 11879587985) (lf 68723570745373) (lf 3195173) (lf 11879587985)) (node (lf 6936696433977169445004) (lf 7852433491) (lf 3359091) (lf 6936696433977169445004)) (node (lf 129205167055019) (lf 132506789404841) (lf 136351656640566) (lf 129205167055019)) (node (lf 133603213615283) (lf 13724918087124272185396) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 10182981059645553156114) (lf 139100905971869) (lf 3277113) (lf 10182981059645553156114)) (node (lf 270361) (lf 729173) (lf 3359103) (lf 270361)) (node (lf 15906349229) (lf 68727060930667) (lf 1917034) (lf 15906349229)) (node (lf 16443220149) (lf 2039929) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 13745036271623) (lf 66524816023577) (lf 139104597278908) (lf 13745036271623)) (node (lf 84628054252200188107210772) (lf 14228750536) (lf 3211601) (lf 84628054252200188107210772)) (node (lf 100617059377319) (lf 121510263619740) (lf 105563317338136) (lf 100617059377319)) (node (lf 62126769446957) (lf 7449927727) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 918828891648401546) (lf 1548349) (lf 3178773) (lf 918828891648401546)) (node (lf 3959644171) (lf 7583965261) (lf 3490145) (lf 3959644171)) (node (lf 11879653543) (lf 61029808136231) (lf 105564793733166) (lf 11879653543)) (node (lf 132503030800529) (lf 64329148424243) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 5570224147) (lf 106115557187741) (lf 3326245) (lf 5570224147)) (node (lf 8117414155484147122316) (lf 14564368595) (lf 3309941) (lf 8117414155484147122316)) (node (lf 1053937981860438154) (lf 136905372803241) (lf 126456320278586) (lf 1053937981860438154)) (node (lf 133602945163411) (lf 136905641320661) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 117108525703317) (lf 9298023808193998979228) (lf 3277117) (lf 117108525703317)) (node (lf 35736342732817) (lf 8120901657) (lf 3473791) (lf 35736342732817)) (node (lf 1360113478899417126) (lf 139104396091627) (lf 2064508) (lf 1360113478899417126)) (node (lf 31339772698647) (lf 1693419988130136120) (lf 31339772698647) (lf 31339772698647))))) (node (node (node (node (lf 1138823) (lf 12282380454) (lf 16712007896) (lf 1138823)) (node (lf 3691192343) (lf 1441187618913386528) (lf 3506497) (lf 3691192343)) (node (lf 106113677893777) (lf 119311240331416) (lf 95667175669776) (lf 106113677893777)) (node (lf 11879702699) (lf 130307900154029) (lf 131957099724906) (lf 11879702699))) (node (node (lf 900812294115631238) (lf 1414163272303001642) (lf 3195139) (lf 900812294115631238)) (node (lf 119307817394325) (lf 5436416009) (lf 3359063) (lf 119307817394325)) (node (lf 127005875364007) (lf 193520221159456) (lf 100066027552796) (lf 127005875364007)) (node (lf 97318524526737) (lf 62129856716849) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 1433739) (lf 68723570860061) (lf 3359007) (lf 1433739)) (node (lf 1286173) (lf 12396716465226405969936) (lf 3457383) (lf 1286173)) (node (lf 1400875) (lf 127558852821158) (lf 102266795671606) (lf 1400875)) (node (lf 1466419) (lf 134706483716275) (lf 1466419) (lf 1466419))) (node (node (lf 12013707411) (lf 139100906021037) (lf 3522863) (lf 12013707411)) (node (lf 19193348118) (lf 14564368533) (lf 3449251) (lf 19193348118)) (node (lf 4094009357) (lf 61030211084387) (lf 126456722931776) (lf 4094009357)) (node (lf 3825639475) (lf 139104933028021) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 2617319431) (lf 35737953558581) (lf 1711436585663037500) (lf 2617319431)) (node (lf 450583) (lf 12953551008) (lf 3195205) (lf 450583)) (node (lf 160532187676712) (lf 8389369933) (lf 126453501706256) (lf 160532187676712)) (node (lf 1450033) (lf 1080994218401956012) (lf 133057014022256) (lf 1450033))) (node (node (lf 11476770955) (lf 103916399648939) (lf 3482023) (lf 11476770955)) (node (lf 972865490711134344) (lf 15638012041) (lf 3244381) (lf 972865490711134344)) (node (lf 1035923583082487942) (lf 133606435250403) (lf 126454307012636) (lf 1035923583082487942)) (node (lf 106114751783057) (lf 13577312605488242360368) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 10035244966473436856328) (lf 68723839311917) (lf 3490079) (lf 10035244966473436856328)) (node (lf 103914654638235) (lf 133604958691475) (lf 3482023) (lf 103914654638235)) (node (lf 129204361732267) (lf 66528037642343) (lf 128655075131446) (lf 129204361732267)) (node (lf 100617462112403) (lf 133605831098546) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 12013756563) (lf 106115557073053) (lf 3506487) (lf 12013756563)) (node (lf 270365) (lf 188022394601494) (lf 3375485) (lf 270365)) (node (lf 15906218155) (lf 15839617194) (lf 136352327729216) (lf 15906218155)) (node (lf 12685058227) (lf 1117027414004367540) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 1237127) (lf 66524279136281) (lf 139104664527037) (lf 1237127)) (node (lf 100065692762246) (lf 1679561) (lf 3342661) (lf 100065692762246)) (node (lf 12081004712) (lf 139103053717661) (lf 138548129792016) (lf 12081004712)) (node (lf 62126769446959) (lf 7584210991) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 112710479093899) (lf 103366643826842) (lf 3211529) (lf 112710479093899)) (node (lf 1946378251) (lf 6241755149) (lf 3375457) (lf 1946378251)) (node (lf 3825606697) (lf 1892455) (lf 136349911810076) (lf 3825606697)) (node (lf 132503030833297) (lf 16175169712) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 792721505079361672) (lf 95509714816837451367415836) (lf 3227941) (lf 792721505079361672)) (node (lf 8117288054694580748428) (lf 5704933397) (lf 3391859) (lf 8117288054694580748428)) (node (lf 129204361715851) (lf 136904835915977) (lf 138550679928886) (lf 129204361715851)) (node (lf 133602810945683) (lf 13724936101522781667380) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 86321931657363) (lf 139100905906333) (lf 3391803) (lf 86321931657363)) (node (lf 4362346513) (lf 729161) (lf 3383707) (lf 4362346513)) (node (lf 1433647) (lf 68727060930637) (lf 1966192) (lf 1433647)) (node (lf 16443154581) (lf 66528306077753) (lf 16443154581) (lf 16443154581)))) (node (node (node (lf 40133852274697) (lf 94300641405253634983526424) (lf 139104060407996) (lf 40133852274697)) (node (lf 84628054252200188107210760) (lf 6912811079) (lf 3244369) (lf 84628054252200188107210760)) (node (lf 127005338443943) (lf 138553297895580) (lf 1245208) (lf 127005338443943)) (node (lf 35737416572945) (lf 1974385) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 11745239179) (lf 35738222026797) (lf 3326229) (lf 11745239179)) (node (lf 102814874558611) (lf 5436448785) (lf 3514795) (lf 102814874558611)) (node (lf 11342766217) (lf 13208364209916567371846) (lf 1425454) (lf 11342766217)) (node (lf 132504104607889) (lf 1666395641519816786) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 3422773267) (lf 139101174472891) (lf 3244331) (lf 3422773267)) (node (lf 8117414157133615890572) (lf 14832804051) (lf 3342709) (lf 8117414157133615890572)) (node (lf 1053944578930204810) (lf 136904835670185) (lf 128655343566906) (lf 1053944578930204810)) (node (lf 133603213598867) (lf 136905641320629) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 954862087519248530) (lf 1581121) (lf 3350935) (lf 954862087519248530)) (node (lf 4362346525) (lf 8120901657) (lf 3506559) (lf 4362346525)) (node (lf 1360147563827028010) (lf 132507057873101) (lf 128658296356966) (lf 1360147563827028010)) (node (lf 1396146674501828630) (lf 1693419987324829752) (lf 1396146674501828630) (lf 1396146674501828630))))) (node (node (node (node (lf 1204359) (lf 12282380438) (lf 2072701) (lf 1204359)) (node (lf 188435) (lf 1441187618644951072) (lf 3522881) (lf 188435)) (node (lf 106113677861009) (lf 1810525) (lf 100065222246416) (lf 106113677861009)) (node (lf 11879702695) (lf 139104396091565) (lf 133056611369066) (lf 11879702695))) (node (node (lf 1138699) (lf 1414163272303001626) (lf 3326211) (lf 1138699)) (node (lf 720660063086346376) (lf 5973286921) (lf 3424599) (lf 720660063086346376)) (node (lf 127005338427527) (lf 193519952724000) (lf 102265050841116) (lf 127005338427527)) (node (lf 132503030849709) (lf 62129454063665) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 1433735) (lf 35738221977629) (lf 3408159) (lf 1433735)) (node (lf 33537051025421) (lf 1728595) (lf 3285391) (lf 33537051025421)) (node (lf 58827831894059) (lf 15571148966) (lf 105565330604086) (lf 58827831894059)) (node (lf 63225878470707) (lf 134156727894226) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 10403111059) (lf 139100906021021) (lf 3162419) (lf 10403111059)) (node (lf 1318945) (lf 16443482325) (lf 3539321) (lf 1318945)) (node (lf 11879686315) (lf 130307900334251) (lf 128655746220096) (lf 11879686315)) (node (lf 3557187605) (lf 136905641074869) (lf 3557187605) (lf 3557187605)))) (node (node (node (lf 4764803079) (lf 35737953558569) (lf 1711436585662906428) (lf 4764803079)) (node (lf 100615582834835) (lf 106115489988768) (lf 3227973) (lf 100615582834835)) (node (lf 1417385) (lf 6241755165) (lf 128652524994576) (lf 1417385)) (node (lf 35737416622125) (lf 1135037413930401964) (lf 136355548954736) (lf 35737416622125))) (node (node (lf 1269899) (lf 103916399648923) (lf 3514795) (lf 1269899)) (node (lf 972865490711117960) (lf 1679437) (lf 3277149) (lf 972865490711117960)) (node (lf 1035927981128999046) (lf 15705358563) (lf 128653330300956) (lf 1035927981128999046)) (node (lf 132504104607919) (lf 132507057856689) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 10035389090458612408332) (lf 68723839311901) (lf 3522847) (lf 10035389090458612408332)) (node (lf 121506840682651) (lf 14228807826) (lf 3506545) (lf 121506840682651)) (node (lf 129205167038635) (lf 136905372803303) (lf 131953610063926) (lf 129205167038635)) (node (lf 133602945179827) (lf 2007157) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 14161240211) (lf 139101174472877) (lf 3522871) (lf 14161240211)) (node (lf 2214797329) (lf 188022394503190) (lf 3391869) (lf 2214797329)) (node (lf 12685025453) (lf 15772434602) (lf 138551351017536) (lf 12685025453)) (node (lf 12148170901) (lf 1135041812513849524) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 1368199) (lf 66524816023605) (lf 139104597410012) (lf 1368199)) (node (lf 1253401) (lf 1745097) (lf 3162439) (lf 1253401)) (node (lf 1368103) (lf 139103053652125) (lf 85772107743256) (lf 1368103)) (node (lf 62125695688721) (lf 7449960551) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 95118293082253) (lf 103366643761306) (lf 3457297) (lf 95118293082253)) (node (lf 3959660571) (lf 15906611405) (lf 3408225) (lf 3959660571)) (node (lf 3825541129) (lf 61029942616163) (lf 138548935098396) (lf 3825541129)) (node (lf 106114751733905) (lf 16175136944) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 1812111379) (lf 106115557187765) (lf 3260709) (lf 1812111379)) (node (lf 8117414157133615939732) (lf 7852499029) (lf 3424627) (lf 8117414157133615939732)) (node (lf 129205167022219) (lf 136904835915945) (lf 105565599039546) (lf 129205167022219)) (node (lf 102816619585683) (lf 13724936103172250435636) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 99516071190675) (lf 9298023808194401697964) (lf 3506491) (lf 99516071190675)) (node (lf 270353) (lf 991321) (lf 3408255) (lf 270353)) (node (lf 61026184060971) (lf 68727060930605) (lf 1982578) (lf 61026184060971)) (node (lf 1098981675319574676) (lf 66528305946681) (lf 1098981675319574676) (lf 1098981675319574676)))) (node (node (node (lf 9740205152083657170950) (lf 94300641436780481642561560) (lf 3129454) (lf 9740205152083657170950)) (node (lf 119307280507029) (lf 1468229558448218118) (lf 3162451) (lf 119307280507029)) (node (lf 100616656707719) (lf 138553297830044) (lf 126454038577176) (lf 100616656707719)) (node (lf 62126769446953) (lf 62129856946225) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 1187979) (lf 35738222026781) (lf 3424537) (lf 1187979)) (node (lf 102814874558603) (lf 7583965257) (lf 3539297) (lf 102814874558603)) (node (lf 15637749927) (lf 13208364209916567371814) (lf 126455514972206) (lf 15637749927)) (node (lf 7084346957107568115856) (lf 1666395641519816754) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 5570256915) (lf 103916399665309) (lf 3359023) (lf 5570256915)) (node (lf 157232310468630) (lf 16443416787) (lf 3252619) (lf 157232310468630)) (node (lf 1417261) (lf 1080992019110232232) (lf 131953878499386) (lf 1417261)) (node (lf 1089971177462849682) (lf 139104664576181) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 1237015) (lf 35738222010417) (lf 3375425) (lf 1237015)) (node (lf 4362346521) (lf 136903762026649) (lf 3539327) (lf 4362346521)) (node (lf 1360147563827028006) (lf 132507057873069) (lf 131956831289446) (lf 1360147563827028006)) (node (lf 1396146674501730326) (lf 136905574121688) (lf 1396146674501730326) (lf 1396146674501730326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ee0cb81a10a75 0x14ec28281950a11 0x15fc1ca853e8a0b 0xe4c1cd85428a77) (w 0x13d4222453b8a76 0x11fa2cac47f0a7f 0x10c4243459789ea 0xa1c2178484890f)) (q (w 0x2c411a4599889a 0x167627284e28b37 0xcb41a1459f8906 0x168e27a845e8b43) (w 0x138e27184e50971 0xc9a2d2c3fb064e 0xd341fc45a781f2 0x16ae29f84b48b53))) (q (q (w 0x13cc20f45ad81c6 0x13d427045af8866 0x16ce27a84b48b63 0x12d42dac4f509e5) (w 0xc9c2dcc41f0b6f 0x15fc161850c8b77 0x16d62da84e08b7b 0x16c423445bf883e)) (q (w 0x13cc27a84c88b63 0x170e218844e8b83 0x8da21cc4bd0871 0x3840be80b1028a) (w 0x10ce219844508be 0x822222c1d9040d 0x132222fc0910246 0x65414345c58b46)))) (q (q (q (w 0x13f627e841e8b8f 0x113c20f843109fd 0x1184266844a889f 0x172e04782068b93) (w 0x15fa2e6c07f040d 0x5f22e7c391072e 0x77400545d1828e 0x114427484668ba7)) (q (w 0x166a0e4c10d0392 0x20407144678476 0x5b420c459b81e6 0x112407145d582d2) (w 0x17661bd83b08baf 0x38a2edc37b06d1 0x12da2eec2850b2a 0x12ea2efc4ef09e2))) (q (q (w 0x178e24285e1897a 0x1202215c42b08d5 0x11d2240c4ef09e2 0x1796223847589e2) (w 0x179e05e80bf0015 0x10a424a45e98ab2 0x107a2f5c45b0526 0x10b423044f989f2)) (q (w 0x17be27a84688bdb 0x11fa2f8c59f07f5 0x129a2f9c1ff0bde 0x17d622484a789ca) (w 0x13d425245f785de 0x17e62158448894b 0x13ea2fdc0670129 0x107c23085fd899a))))) (q (q (q (q (w 0x10c4232446182fe 0x17fe0d1828e88cb 0x154a300c1250415 0xe540bf460385ee) (w 0x181e25284b48c0b 0x1132304c4f109dd 0x4fc08a442f885e 0x11c42758452889b)) (q (w 0x68c08a4471821a 0x183624582928c17 0x10a6086842908b5 0x182a22dc3d90805) (w 0x59c119460b8352 0x1132307c2590516 0x1846201840507ba 0x184e11a80330465))) (q (q (w 0xa1230ac5a30969 0x54c0c546178bc6 0x186e0a9836c8c33 0x164230ec1af0515) (w 0xffa30fc583069e 0xd4c1a343ff87b2 0x13942eb4621823a 0x7b4102446b88d6)) (q (w 0x18962fb80e28c47 0x189e09286230c15 0x18a6120823f0a6d 0x107c142859709e5) (w 0x165e2cc80e289e7 0x8da10ec4710439 0x1f22ccc151005e 0x172407141ef83de)))) (q (q (q (w 0x4fc1db462b82fe 0xe5c1c985848c5b 0x113e22780e28c5f 0x18c604781d7040d) (w 0x150a216c42d0995 0x1502265c5850732 0x132e26583950722 0x15060b4817306d9)) (q (w 0x135a319c193050d 0x13d426944d789ca 0x152408c857089a7 0x5140e2823289eb) (w 0x18de27083fc8c6b 0x108231cc47f0505 0xbf41fd463b89d2 0x135627884d48c7b))) (q (q (w 0x92172c2e500f9 0x108400142ab8556 0x6bc1db44218846 0x7fc2d883fc8847) (w 0x11fc11d82828b63 0x84c291463f846a 0x9e414546418422 0x190e08781110372)) (q (w 0x1042218c43108f1 0x85431e447986e2 0x191e188840a8c8b 0xdaa324c213050d) (w 0x8ec20d464b86f6 0xb0c1d6464d879e 0x19461bd84168c9f 0x1072329c1c7044d)))))) (q (q (q (q (q (w 0xd441d8465586e2 0x17162e2817c8caf 0x127a32cc2e70839 0x97420d449f89d2) (w 0x150c0c985108cb7 0x19760ba81950a87 0x10422a1c5050a85 0xdcc1d5465f86e6)) (q (w 0x130e27284c28cc3 0x70a331c2450a51 0x17141d541c38226 0xc31d848a8b8b) (w 0x76411c448b8526 0x17ae2f5810c8c77 0xc8a332c2e3082d 0xa6418f46178c2e))) (q (q (w 0xb0c193431d863a 0x133e25e84ce863f 0x37a333c2e7078d 0x7641e646698106) (w 0x19b60e682068cd7 0x19be11385e501c1 0x16d620f85b507f5 0x16e4191467187a2)) (q (w 0x19ce2f282288b73 0xa0a235c46b03f9 0x17c41414675849e 0x19de15b838e8be3) (w 0xeda33cc1b90765 0x181c193467b869e 0x40c146460785de 0x6341a583b68cfb)))) (q (q (q (w 0x19fe10d828707fa 0xedc1d881710ced 0x7c40f982328cef 0x1a0e2d583268d03) (w 0x12ea342c0b701bd 0x7641e444bb899e 0x1a1e196836e899f 0x38a2fcc5f903f9)) (q (w 0x37a2fac2ed0bea 0x17dc06f46838d06 0x6dc14845f7811a 0x1a2e27b841e8d13) (w 0x19f208fc11f0411 0x13c427b468d84b6 0x125414944ef89de 0x13c6138867c892b))) (q (q (w 0x131620f85fd0989 0x7f419185b308d1 0x1206240841088d3 0x1042254c4bd0951) (w 0x13fa27bc41f09de 0x122423745b38862 0x107c0fe84ff08df 0x1a3e07f85b88bfb)) (q (w 0x13be20f84ef0819 0x382348c0e70521 0x6409646938b56 0x37a34ac205040e) (w 0x170420f4697811a 0x1a660de82908b83 0x101234dc06b040d 0x4841a2469d86ae))))) (q (q (q (q (w 0x123c149469f86ae 0x105e1ec8416891f 0x103a350c13f06bd 0x73c1e546a3879e) (w 0x124c14946a587ba 0xf340f883f08927 0xbc420146a7878e 0x16ce2d9841e8d53)) (q (w 0x7f2355c6a90b71 0x16cc11346ad811a 0x107c2db83248b67 0x1abe11d828a8b6f) (w 0xda2358c34f0761 0x2c411c46b3865a 0x81c00c82048d6b 0x7be03281ee8d6f))) (q (q (w 0x47a2a1c27d0a85 0x109c001411f8122 0xe2128002884f 0x432212c4510219) (w 0x1154086445188a6 0x115622b810c88a7 0xa4a086c4590219 0x12441494457891a)) (q (w 0x116627f841e8527 0x10fa20fc4fb083d 0x133421b443f89ca 0x110625e8440886f) (w 0x1302221c4890885 0x13a424b448989d2 0xe2758002891b 0x115a228c4eb08a1)))) (q (q (q (w 0x137c229445789d6 0x123e26f848e88a7 0xa4a22ac4c708a9 0x12cc2584293898e) (w 0x124e25984928923 0x109a21ec47d0879 0x8fc141442788fa 0x125e019815a88fb)) (q (w 0xeaa258c5af08fd 0x9e414644b38b82 0x130616e8666897b 0xb7e1e482df0799) (w 0xec41db8171071d 0x22c0438426898f 0x1204142408781c6 0x133603882ce8903))) (q (q (w 0xff226fc4b1050d 0xd2c272c2870b3e 0x13a61da83b1031a 0x19da275c37309ed) (w 0x63424044f7869e 0xd3c1d883b706e2 0x13ee12e841c8903 0x13fe27e842f01bd)) (q (w 0xed2258c4b10505 0xa2a2cfc41106e2 0x21417645c1831a 0x19de00b800a8ccf) (w 0x17d235cc1c50b99 0x3be17d808301de 0x1384141864d07f5 0x1aee25584a5090e))))))) (q (q (q (q (q (q (w 0x19fa277c37309dd 0x112429f859d08fe 0xddc1ba85ea8d7b 0x6cc12c828e86eb) (w 0x1afe05880de86ef 0x1072038c0710d35 0x3f430b469b83e6 0xc5418b829a8d83)) (q (w 0x1992361c41d062b 0x3fc141466585c2 0x1b1e126810c8d8b 0x1a9a364c1bd076d) (w 0x7ac1ea46a7865a 0x8221eac3f907fa 0x16c16546cb8242 0xc4a02dc2eb05de))) (q (q (w 0xa12175c48f095a 0x12b6126840d02c6 0x178e14185e30645 0x1b02366c25d046d) (w 0xaa42ec46c1847e 0x1b460e281fc8d9f 0x13ca369c0bf046d 0xfdc20746d58482)) (q (w 0x9640a7823687ef 0xa541a884c68daf 0x1b660ec8204898f 0x19362da864d0505) (w 0x526229845d0291 0x114e19285df0821 0xa6a22ec37d06d1 0xd541a146db86b2)))) (q (q (q (w 0xc0417f829a8dbb 0x1b860f883ee8dbf 0x1012371c34f0809 0x90414146e586b2) (w 0x1ba612082848dcf 0x1072375c3e50801 0x106a376c38304ca 0x77a377c3e504c2)) (q (w 0x1bc6119823700da 0x181e07980830c0d 0xef627c84d70779 0x1bce1c182750839) (w 0x26237ac35b0809 0xf74201409980e6 0x7640a782328def 0x1bee12084808df3))) (q (q (w 0x8d237ec08101bd 0x74c1e546ff83b2 0xe1c20c470187ba 0xf1c26683c88e07) (w 0x1c1612c828a899b 0xd7a383c1d90d29 0xfc00547098282 0xa6a020c0410e17)) (q (w 0xbe4333470d87c6 0x38405a80868ccf 0x1c460f982348e1f 0x12ec1d5471383e2) (w 0x1b3c33283028977 0xe8c143466586f6 0xf4420743a387fa 0x138e27183228d9f))))) (q (q (q (q (w 0x66e0cd819f0851 0x38a0cfc0b101c1 0x7940e44715811a 0x124c26d83d28393) (w 0x1c5e1a5834683cb 0x8e21a8c3510685 0xd3c1a1471983ba 0x1c762e180e28e37)) (q (w 0x136a38fc0e70519 0x10bc07044db8926 0x1c8e14c838c8e43 0xc9c1fe83a7050d) (w 0x16bc2f0859d08fe 0x17c21d3c4fd09f2 0x174c11a45f187a2 0x1c9e04180e28e4b))) (q (q (w 0x11aa394c3e50805 0xf7c20d472b8102 0x10c621882288e5b 0xfba397c1710831) (w 0x1cce200873185c6 0x12ee16184bb063d 0xeb239ac1f30801 0x2a39bc42d0696)) (q (w 0x8da39cc01900d6 0xc4430b473b82ae 0x86c2a9473d849e 0x1d060a982388e7f) (w 0x178a330c3910cc1 0x109a17ec2fd0436 0xa0a3a1c0b90176 0x103a3a2c2170492)))) (q (q (q (w 0x644212474783d6 0x6440864749831e 0xb6c1e3474b831e 0x6141b6474d85c6) (w 0xdba3a7c37d076a 0xf441fc47518662 0x1d5616d82ce8ea7 0x18923abc1ed0835)) (q (w 0x4741a246258106 0x1d6e0e982328eb3 0x8d21eac4db07a9 0x9a414644db83ba) (w 0x9b413481148ebb 0x1d8609f812e8ebf 0x1d8e0e983dd0791 0x8ca3b2c11d0315))) (q (q (w 0xc8a3b3c23700da 0xd3c1a34769896a 0x1db608b817e8ed7 0x7c40ef476f88ca) (w 0xd2c08b85b08ee3 0x2a3b9c3430692 0x1dde0348775802a 0x5f23bcc1a70769)) (q (w 0x17cc143477b88ca 0x1df609282088be7 0xa122f9c2110be5 0xd1a07dc23f01f6) (w 0xadc18d477f8552 0x1e0e20d84190f03 0x17aa3c2c1b30e09 0xca41df4787849a)))))) (q (q (q (q (q (w 0x1e2e1ac83b08f13 0x100c3a683d90999 0x1d34266478d87b2 0x1e4604682ec8f1f) (w 0xc8a3c9c0f70a11 0xdfc1b547958622 0x1e66046846a8f2f 0x19da3c7c78f0805)) (q (w 0x1d9c33bc18b005e 0x1e760a5879b846e 0x1e7e20c82e707d9 0x24410547a1883a) (w 0x138c1fd420b8246 0x8e40b4823489c7 0xe0c3cf86ec8f47 0x994378479f84ca))) (q (q (w 0x1e9e16e82ce8f4b 0x1de232cc65907d9 0xe0c1b547a9870e 0x19641f547ab829a) (w 0x19661bd83b287d7 0x1eb629583110af5 0x29a3d7c3d90831 0xa32172c0ad05ca)) (q (w 0xadc1c647b184ae 0x106c20c8153071b 0x1ed60a9836e8f67 0xf2a3dbc3cb0ad5) (w 0x106a3dcc4db00de 0x8121c6c419071a 0x1e5a3ddc2090eee 0xaa435047bd829a)))) (q (q (q (w 0x10123dfc4010806 0xfbc17182970d42 0xcc11a46a18f7e 0x1f060f881f30d02) (w 0x1f0e0b681710315 0xea23e2c03102b9 0x97414547c7869a 0xdec34d86508f93)) (q (w 0x1a6e1a783b28ca3 0x1f2e1f282610831 0xd123e6c35b0801 0xc1c20e47cf86ae) (w 0x1f4e12c82368fa3 0x148e17b82f90a45 0xa2a3eac1a90521 0x62a3ebc1a304de))) (q (q (w 0x1a40f047d98062 0xed23edc209040a 0xae401d47dd82e6 0x35c06e841d0056) (w 0x3761ad83b68057 0x1bf2259c1a10965 0x101429140e981d2 0xe4c2df46fd85e2)) (q (w 0x19541d545bf8b52 0x6e40d981148757 0x1f7e1f3829a8cab 0x17423f0c079015d) (w 0x1b7c3f045d18732 0xa5414c83048fc3 0x1e4e07c87928fc7 0x181a3cfc1130f3d))))) (q (q (q (q (w 0x3f439e460785f2 0x1cf60ee87b881fb 0xf2207fc0ff05f9 0xcfa17ec2df07e2) (w 0x9ac145433f8652 0x1f640b6815c8f73 0xa541c7415d8316 0x784003812c871f)) (q (w 0x1f9e0b987788fcb 0xd823f4c0150411 0x4943df4361871e 0x1304266438f8412) (w 0x7360e682048983 0x1fae20081f1040d 0x3023f6c3870769 0x5741da47ef80ce))) (q (q (w 0x1fc600a809282bb 0x4223f9c0cf0211 0x95c08a47f58086 0x19c11a425984b2) (w 0x125e24b82348fef 0xa2a3fcc37b09f5 0xd9c1d947fb8372 0x1ff61bd83b48767)) (q (w 0x1c0e1c383eb0e05 0x1ffe383813b0db1 0x1c12400c1cb0229 0xf442c648038346) (w 0x60c14548058b22 0x115622a847a900f 0x11ee2a883d10aa5 0x1e6a404c1a90515)))) (q (q (q (w 0x1bc1e6480b82a6 0x2d40598426901b 0x203e0178238884f 0x8da408c33106d5) (w 0x8da409c80104c6 0x204c11c48158476 0x6c40db88009027 0x20660ec8232902f)) (q (w 0x81a40dc0670471 0x20760ec86d90032 0x125240fc801040d 0x1c8c1f648218336) (w 0x3021f6c38d0f42 0x5c3f44723805e 0x7640e583ee9047 0x16640b787d8904b))) (q (q (w 0xd861b083b6904f 0x2002414c1250409 0x20ae10382090242 0x101410480a30125) (w 0xa3440081410276 0x1b3a416c2350516 0x10122efc3230bbe 0x20be1ad87338e66)) (q (w 0x20c60dc8353076d 0x1012419c1a90ec9 0xd5c39948358e62 0x20ce0a98832906f) (w 0x85417d80850b61 0x20e60e381fc8b63 0x17aa267c711099d 0x59409b82a705e6)))))))) (q (q (q (q (q (q (q (w 0xa1c2d38325056a 0x12d40278051050a 0x112c29f843708fe 0x59608d820880a3) (w 0x1002153c14b0ecd 0x15f215ac419075e 0x14aa1d7c39b0732 0x1c460708437816e)) (q (w 0x45215ac2b50515 0x6cc3fd82b507ca 0x11942e842b58516 0x9ac13781148ba3) (w 0x19e241dc2b50ff7 0xad41ad8401082a 0xf6420042b59076 0xd6c0dc83b69077))) (q (q (w 0x20fe12e8418907b 0x1462420c017025d 0x5f2421c08d0106 0x4642c046158c2a) (w 0x174422c48458aa6 0x17462b985590732 0x3a2423c08d03fd 0x84436240e9816e)) (q (w 0x4cc0f5810c8d8b 0x1f043fb800a9093 0x814103801903e6 0xe418c401983e2) (w 0x13f2425c0d701a6 0x64c2cb47218e42 0xc8c1e786a8909b 0x14142b446a9881e)))) (q (q (q (w 0x84c26f45058cba 0x213e0ec83ca8cbb 0x382147c1b1051d 0xc8a428c47f0a7e) (w 0xc2424946938d26 0x66e0cd84dc90a7 0x215618683090929 0x66e0f5819b07a5)) (q (w 0x1f6a429c30d10a5 0x49c1a448578772 0x21660928348824f 0x203a42dc1d10469) (w 0xfd4206480f82a2 0x1dec22c485d8752 0x217e04880a88ef7 0x16bc27683f70b71))) (q (q (w 0x10821fbc5af0c72 0xd3c20044218176 0xcb408e87ce8c73 0x10c621884588f9f) (w 0x12c2277c39109dd 0xdf41b6486181f2 0xf3416f82ce90c7 0xb7e134867c859f)) (q (w 0x19be12280b70cdd 0x1872432c1af0cf5 0xaec410486783da 0x8fc42882849043) (w 0x10c0854851816e 0x1d8600b876090d3 0x12ca169c2d307ad 0x1b7c20243d78586))))) (q (q (q (q (w 0x106a435c35b0967 0xdf4358486d87b2 0x7ee0fd80e290df 0xcaa05cc0b90841) (w 0x1aca210c4250912 0xdec358487186f6 0xefc16983c290e7 0x10a424484dd0656)) (q (w 0xcb43c642d3884a 0x218c01881588657 0x17240be43c38636 0x59c0b8836c8913) (w 0xedc1c486da8f1b 0x1db410446db876a 0x177423f807f0b46 0x18242cf45a3850a))) (q (q (w 0x89402e81c88b3f 0x1f643bb405d8452 0x726092877d040a 0x46c3b6c7d90f75) (w 0x1eee18385b88eef 0x116c41d82a90e11 0x21b415483148e13 0x1ff23ecc45b1076)) (q (w 0x195c3614875831a 0xd5418084048caf 0x21e608d87da90ef 0x14da43dc07904ed) (w 0x15f229bc53307a2 0xfea2e7c5cf0c5e 0x21f627082830812 0x170c43fc7150a91)))) (q (q (q (w 0x18fa440c323097e 0x1c543cc853f038a 0x18fe2b185490426 0x2f4441c0470015) (w 0x15e431f8885817e 0x83c0cc810c8c7f 0x6661418285041a 0x924214819d00a1)) (q (w 0x21544298199049a 0x14fc25a847f064a 0x2f400541998e2a 0x222617b8578910f) (w 0x18fe08580e70c7d 0x222e23f853f0e29 0x222c2b181930c91 0x1e1a324c5790a92))) (q (q (w 0x177415e820d041e 0x66604681990b2e 0x39c31f86490a79 0x1e1e2e187148c7f) (w 0x594409814b1001 0x38c058807f040e 0x208c005488d81c2 0x22463188045111f)) (q (w 0x8240a2811702f5 0x8ec058807f046e 0x170c14280e101c6 0xa7a0bdc48708ca) (w 0x11642ee80110736 0xfe41e8840900b6 0x115c1a584a10932 0x15d416083b70526)))))) (q (q (q (q (q (w 0xc7c193830d0612 0x12ac25f84e70646 0x224429e819302f6 0x64c0bd40118ac6) (w 0x15ec00885788943 0x17a40c188128023 0x6ac400820b040a 0x88418f8575034e)) (q (w 0x17a60a886d28417 0x2232369c07f01c5 0x82e10584bf0b86 0x5c422c8811075d) (w 0x8240df812902ce 0x14f440e8091023e 0x1d1410c86c69023 0x14fc23f8287050a))) (q (q (w 0x20440058027010e 0x18c42bc885510a6 0x9e29e818d02f6 0x21e0df81671025) (w 0xc8c19382c1004d 0x14f40c6817b097e 0x158c2bd80110416 0x18fc013c8890023)) (q (w 0xc8a105c0e70216 0x18fe1fd82830812 0x14fc2ce847f096a 0x138431f46c78892) (w 0x11b42f785e108fe 0x84c36387148c7f 0x145407385070d8f 0x142a3a2c2f70a12)))) (q (q (q (w 0x1d14289420b8416 0x204c0b580da8e8b 0x324141481184c6 0x178423f86970646) (w 0x204e23685ef085e 0x8d411c816904f5 0x22463c384be911b 0x10c10548938646)) (q (w 0x225e1888892912b 0x15b4294854705ee 0x167c2a748998ade 0xc8c0c68195096e) (w 0x1494188824f01fa 0x15ec17b86c705ee 0x124c15984108b3f 0xc9433a820d0e96))) (q (q (w 0x182423f84b5050a 0xbcc38a84470a7e 0xc44127889705ea 0x167c2c985350aa6) (w 0x39c44c88950a7a 0x2a29ac20b0202 0xf622f8631007a 0x8da2cfc07f0d7d)) (q (w 0x47c13d800b0062 0xeda018c111021e 0x223426786758682 0x14c40ec86d90e0e) (w 0x185c36781950a66 0xd9427e44cf8a7a 0x53c1df840b0a5e 0x76440085330a6e))))) (q (q (q (q (w 0x8ec11b8235038a 0x17842698609099e 0x133e19184b5096e 0x60607185c90301) (w 0x1eb42674531828a 0x1a4a018c6310062 0xbdc267c0b10f5a 0xc8c0bd84be8a67)) (q (w 0xc40c687ad05ee 0xbdc01e853d0a66 0x14ce1cc85b88063 0x2a29bc6d3040d) (w 0x43c08f827b0e76 0xdfc0a7836c8b93 0x161c2e488010d27 0x18c40ec81cb0b1a))) (q (q (w 0x1b3c299819f0a6e 0x12fc25b85c30c12 0x93c07e8323032a 0xf429e80310622) (w 0xb1c427403185ee 0x223403f801905da 0x16ba07ec1d9040e 0x150413d45878732)) (q (w 0x1afe0ab82370b93 0x2004094814f0ea1 0x2c048811f0412 0x72c2c3858b0d7e) (w 0x170c25280fd0a6e 0x18c419184bf096a 0xbdc01e87ad0a7a 0x15e417b84cf0062)))) (q (q (q (w 0x1eda018c10101ce 0x8ec17686cf058e 0x223411a807f03e6 0x108201ec56f040e) (w 0x9441b28139066e 0xefc1fc85b904a6 0xf44367864707f6 0x134c0e281d90ad6)) (q (w 0x167425b8609096a 0x3f618883230972 0x3f4103859f0079 0x12d425284bf0b86) (w 0xbdc19184b70c12 0x15b42b785290622 0x40407385350062 0x1eb419140318416))) (q (q (w 0x111c30486a8807b 0x43207ec53f096a 0x4e6206816310a6 0xc9c17782a103ca) (w 0x58e0468309061a 0xbd420183cf0271 0x8340b181e585e2 0xa1409a80fd0a92)) (q (w 0x1824253847f096a 0x21fc22384490a7e 0xcec14f416387e6 0x1834100848d0026) (w 0xbbc15081390776 0xc2418683270f22 0x4d410681e5011a 0x12d427e82850a92))))))) (q (q (q (q (q (q (w 0x182421584a708fe 0x112429f842f01fa 0x4e60b1887f088e 0xa0c23f853f10fd) (w 0x8d411d81398272 0x7960c985dc82c7 0xeba105c3a90ae9 0x113a128c4cb0e36)) (q (w 0x39c09c4253811a 0xed402385428623 0x2342a44337831a 0xc4618880308753) (w 0xd6c2e781530a75 0x1262206c4050d3a 0x4c19d829f08a2 0xbc417783270542))) (q (q (w 0x129c25a8201081a 0x1c54224853f0856 0x23411b80e7089e 0x108608a81c50262) (w 0x103429f82f10ed1 0x1146046844f0e2a 0x142a210c4210061 0xc9c15083090332)) (q (w 0x129c25a82ef0646 0x23438a84490a7e 0xae400583370333 0x100c016803b05e2) (w 0x1e40f881d101b6 0x40401880e70842 0x8ec11b8249049a 0xf14128844e83a3)))) (q (q (q (w 0x29403a840303be 0x53c0b5853d01b6 0x2340e881130296 0x8dc073803102c6) (w 0x58e2a483110476 0x6340c986770a79 0xc9c160885482d7 0x10a417881d18646)) (q (w 0x142c08a8131081a 0x132c34d83ae8623 0x5b40b3814f0a7a 0x93412483110296) (w 0x14fc25a82330272 0x23405884ff0d2e 0x5e40c5853c8273 0x102a124c117031a))) (q (q (w 0x215424a83250566 0xf4c159c2f505e6 0x10a426e81d105e6 0x924142824d0a16) (w 0x7f41dc8133041a 0x71411881df0402 0x2f41f984ff0272 0x11fc21584470c12)) (q (w 0x1a5c224853f096a 0x66209cc08d0162 0x804201824905e2 0x4040e2823103e2) (w 0x1a5c224842b011a 0xa1a0ccc0e70162 0x7420cec20f033a 0x142c0ce84290566))))) (q (q (q (q (w 0x6640fb83cf095a 0x334065810109fe 0x12d423f84470c12 0x39c05886970a7e) (w 0x39c09c81e3011a 0x58c2a480cd0202 0xe6c29e40cb8062 0x4e61cc853c819b)) (q (w 0x58e04685f90d2d 0x15ea0ccc45504a9 0xe6c22c40cb8196 0x14f4094857102f6) (w 0x24422f816b0412 0x142c11886310016 0x244005412981ce 0x2fc094820702d7))) (q (q (w 0x200205fc6310202 0x294104813f1022 0x29620184010146 0x4a608f88110229) (w 0xb611b802d01b5 0x1fc0c585430bb9 0x4fc0a0835b0412 0x8ec131822d1002)) (q (w 0x1014094800b005a 0x294412873100f6 0x40407381d90396 0x1134202402d8c62) (w 0x81412f82630146 0x2fc0168235040e 0xdb2016c0cb0062 0x1b406040a5870a)))) (q (q (q (w 0x15242e18696817f 0x2fa065c323097e 0x6ec06e40bf805e 0x67603787548253) (w 0x1c520fbc1950b21 0x1eb4295824f01fa 0x1524018802d01ce 0x1aac27686a28063)) (q (w 0x5bc34d42498b5e 0xc42bd425582e6 0xace31880408063 0x158c01680310216) (w 0x18e43438770805b 0xc62b985710aea 0xc4608a84510a91 0xcde116828b02ce))) (q (q (w 0x8ec1c2c0fd01c5 0x18e42b843d3846e 0x44c0f881c1081b 0x8b419b828b0222) (w 0xea429e839b07a6 0x67c3e940bf817e 0xa2c0a0811502ce 0xf3c0f8840f0476)) (q (w 0x10bc17884050806 0x16bc27e85b909da 0x2fe3d6857b017e 0x1b411785990181) (w 0xcde1c88574845f 0x8ec1458185046d 0x39c117871501fa 0x1eb42bd81030a92)))))) (q (q (q (q (q (w 0x39c0818107017e 0x15e417b8892817f 0xf4e2a487ad045f 0xc8a207c0e7045d) (w 0x1eb4207442185ee 0xf4a207c5490206 0x2fc207444d81ce 0x3040038048817f)) (q (w 0x8ec11a82330066 0xbc4202861f01fa 0x13f4191839b072a 0x1c5429f842f096a) (w 0x1263d685490a7a 0x8ec11981850515 0x15ec073871501fa 0x2fc02487ad0a92))) (q (q (w 0x1260738103020e 0x113205fc2f10b71 0x2002024c1030092 0x15d4202878506b6) (w 0xc9419182c305e2 0xcc4116836e881f 0x200408f8837105a 0x72c0ec86310dae)) (q (w 0x15d44328570889b 0x161c1c883970a7a 0x16bc0cf844d0ae6 0x103c25f84b50b86) (w 0x59c3e9419f8a16 0x39c0cf440f8e0a 0x1f0408a419f820e 0x1014201813f0016)))) (q (q (q (w 0x81430780a30122 0x67c048c631040e 0xb402481030f5a 0x11364448322833f) (w 0x14ec11d84790cf1 0x4ec09f811b0516 0x82420788011056 0x38c070807f0162)) (q (w 0x12dc2e185af0c12 0x1eb422684bf096a 0x16b4191440f8af6 0x81c03f888908a3) (w 0x39c0cf840f0f5a 0xb601680490206 0x132c1d783c50c71 0x1dec128833304a2))) (q (q (w 0x52c0a7853d0326 0xd5c1a34049828a 0x1240e98310833f 0xc4617888808093) (w 0xc4420182e70dc1 0x158c28583070092 0x344067823701ce 0x174a024c02d0216)) (q (w 0x192429e8151008e 0x344067823701ce 0x1156024802d0216 0x1e6423cc2130af1) (w 0x153224cc56301ce 0x54c1df840b06ca 0x12dc29e84d30c12 0xc8c2dc8649096a))))) (q (q (q (q (w 0x12642a8860308f6 0x71418380e708aa 0x42c06880cf046e 0x11a21b2c049005a) (w 0x164c04682f70426 0x1241b2856f0aaa 0x39c0168307038a 0xc72024c0490e8a)) (q (w 0x12601680490202 0xd9606880cf0469 0xb402483bf863a 0x102e17388248093) (w 0x142c29984a10acd 0x53c29e8323097e 0x82409f88010296 0x100c20082f10146))) (q (q (w 0x124205830701ce 0x33c06882370202 0x4428540d1805a 0x2224080804901ce) (w 0xefc016831d01a2 0x40c18e4011805a 0xc12008c02d0022 0x100c20082e10552)) (q (w 0xd6c1ab853a805b 0x3461ca85748093 0xb86320873f0a31 0x19ea18ec14f0f2d) (w 0xe6c0688571036a 0x3440ca84f2877f 0x77a205c53d0aea 0x2f406786ef10da)))) (q (q (q (w 0x57c08a445584ce 0x6640be804907ca 0x83c2f684050806 0x1c543cc81e90896) (w 0x142c04681e50326 0x714203853d0a92 0x66601f80c082fb 0x4403684550216)) (q (w 0x8dc0a2817c88d3 0x39c06282670202 0x113a0bec2f10442 0x2aa23dc53d077e) (w 0xf8c0ef81ef00d2 0x1ca4010840308b6 0x1524046847a8933 0xba41e0855088f7))) (q (q (w 0x1a2c22784d5011a 0x9442ea83d9079e 0x17540a783d90666 0x71429e8237022a) (w 0x11540be856285d3 0x99423482e882fb 0x5f40858499022a 0xbc4008872901ce)) (q (w 0xba616882ea82fb 0xb0415e87910646 0x14fc02884a7096a 0x1c543cc81e90892) (w 0x142c046819303ca 0x39c06281010a92 0xf060e284070a7a 0x5b422ac7bb0839))))))))) (q (q (q (q (q (q (q (q (w 0x452256c53d077e 0x1eba24cc7290932 0x224a25bc86d0f02 0x56c1c0841d060e) (w 0x15240ef80090dbe 0x1bbc3c087ca83bf 0x126417f84b703be 0x17720efc237095a)) (q (w 0x4540948575032a 0x8ec13282610933 0x14f42a4808d03be 0xccc128845483bf) (w 0x94629e814f02da 0x39c1e081df0215 0x158c0be84690022 0x10141ae829a82fb))) (q (q (w 0x56c08a83810dbe 0x107420d816d07c6 0xd9411986130dde 0x8405541df84ce) (w 0xf0423d81148783 0x184c060806700c6 0x11561788729046a 0x13fc0ca808d0a9d)) (q (w 0x4a434e853b09e6 0x1ca429e80b1022a 0x2aa234c2650476 0x14004809500fa) (w 0x1054198836902b6 0x84201869d07c6 0x116c2348239022a 0xbc4394845504ca)))) (q (q (q (w 0xf64128407d8ac6 0xf0408a82398baa 0x18c03382330e52 0x19e11a86130182) (w 0xe0420e83070195 0x19c36f823902b6 0x8d430980b10466 0x1524046849880cf)) (q (w 0x984132823b0a7a 0x1f403380e70ac6 0x440be81df0216 0x132c105406781ce) (w 0x10743768371070e 0xb0c1da857480fb 0x33c2098325010e 0x39c087807d060e))) (q (q (w 0x15d203ec50b04ce 0x20041ad80490c9e 0x5ec25f84d100fa 0x39c2b1850b0326) (w 0x10141a584030a7a 0x21e0bd845880fb 0x99c1c3878b0d85 0x33e03f844e8197)) (q (w 0xbc403ec10100f9 0x1bca0bec0670022 0x116419184cb060e 0x39c0bd41df897e) (w 0x5ec302856882f7 0x39c28281df08ca 0x1182065c0cb0a7a 0xedc29e85050a76))))) (q (q (q (q (w 0x2004415813f0276 0x28c10481170196 0x440be810100fa 0x184c005407d80ce) (w 0x1f40bdc6b70197 0x19c318801104ce 0x21e0ca808680fb 0x53e0a7838306d9)) (q (w 0x21c2ba81b50fd9 0x15d20bec53d077e 0x20040948049010e 0x101429e856302fa) (w 0x102c2b1408785e2 0x12b40cc823682fb 0x16e406484fe8333 0xf04024840b00fe))) (q (q (w 0x18c40cc88010252 0xf8c0f784050a56 0x4a40be40c98806 0x5f611d82651002) (w 0xa6a064c5630192 0x16e4183841d0716 0x17aa0ccc53d077e 0xaec12582470616)) (q (w 0x102c2dd85b9057e 0x4c409480d10aea 0x14ac29e81991002 0x32418082ff02fa) (w 0x21c08580e70ac6 0x1f4085801101ce 0x99408a407d80ce 0x4fc0058613010f)))) (q (q (q (w 0x1adc0518729080a 0x18c403e8207040a 0x1e62033c01100ce 0x15e42a485630426) (w 0x92c086407d81ce 0x171c1428219042e 0x19c03e40c9832a 0xdec2b9407d838a)) (q (w 0x1162098c39901a2 0x14f428581310942 0x163c1bd858882fb 0x14441bd850e8333) (w 0x99c0be87a083bf 0x15a41bd856683df 0x158a105c3950732 0x7be073810103de))) (q (q (w 0xec41a9879f0229 0x34409885710ae6 0xb1211cc39b0732 0x124c22b80c90936) (w 0x106c1e783f90546 0x1674183830b061e 0x13e42dc85bb090e 0x15e417b80c988b2)) (q (w 0x200408f870a84a3 0x75c073825104ca 0x7640e582390096 0x158c008852b0a7a) (w 0x7640e581ef0216 0x1f6033801100fa 0x1dca0f7c2f70975 0x163c04682f70426)))))) (q (q (q (q (q (w 0xe54105853b0a9e 0x144c1eb81988417 0xb0c2a7419986e2 0xbdc32e85bb0a0e) (w 0x7bc2b441998332 0x82c0cc856d0a12 0xd8c1bd83670a0a 0x184c1b8816d02b6)) (q (w 0xd94133841d0466 0x66629e80e70202 0x15d417b821309d1 0x15e42a485630262) (w 0x1c5c1fe41ef872a 0x4642b8878709ce 0x84c4098847022e 0x15242b1852b05ee))) (q (q (w 0x39c0cc820b8af2 0x1f400880670a7a 0x99c0be841c8333 0x5f6073810106ca) (w 0xd04005815706d5 0x176431882050d6e 0x4c406885710ae6 0x102a11cc39b0732)) (q (w 0x94629e80c90476 0x6341db813f0409 0x8ec13084f3022a 0x14ac29e80c904a2) (w 0x14f406482650096 0x42c11c804b0a56 0x15e42b182f702fa 0x44033853d01ce)))) (q (q (q (w 0x13fa033c19900fa 0x125c119407d80fe 0x51430a83248193 0x5f620e8237060e) (w 0xfb20ccc7150aa5 0x5fa0abc23702ae 0x11942e1863303f6 0xfda0fdc193090e)) (q (w 0x10cc23f4239849e 0xc2c24a4251850e 0x1dbc104430b861e 0x14ac11c857a861f) (w 0x6ec31682088473 0x90404681e486cb 0x15642a4850b0af6 0xdaa1c1c53d06d7))) (q (q (w 0xdae033853d01ce 0x4c406886b10ae1 0xf5e29e83c18736 0xf5c129c2530a91) (w 0xdae1b580e707af 0x15ec06886fb0ae1 0xfb629e839b0ab2 0xa12205c24f0901)) (q (w 0x11d423f822902ee 0x384114c4470a7e 0x18a4124857a8827 0x10ce3d683ed0ab2) (w 0x157c2ad88730ab9 0x115e05b84fe88ab 0x15642a4852b011a 0x10cc29e83c108c3))))) (q (q (q (q (w 0x39c1b581010867 0x84c426436b80ce 0x152404685790a16 0xdac29e80e708cb) (w 0x82e105853c88d3 0x11ee17b82130bc5 0xdac23481010415 0x1152105c56301ce)) (q (w 0xdae1ca839b0732 0x113c22c807f061d 0x11560338558861f 0x91c12581330439) (w 0x1214142828702fe 0xd3c2b8421d88c6 0x15ca231c39b01a2 0xe641cd85710b42))) (q (q (w 0x28c17f87eb07de 0x14f423184050802 0x14340ef86b085ff 0xf0417f41df8a22) (w 0x64c18742ff8a7a 0x11a629e83ef8a16 0xfba240c1930a15 0x82c29e80e705fe)) (q (w 0xf043d683ec85ff 0x173434243ed8a7a 0x19bc24ac0fd038a 0x1eb4314852b0af6) (w 0x1a540e285b2892f 0x6542ba867b0252 0x2dc2d1853d031a 0x126629e852b047e)))) (q (q (q (w 0x39c17f810107da 0xbfe22a820b00ce 0x6fa24dc1210fb5 0x9042bd44ad8282) (w 0x1d0c17b81d0896f 0x3842bc850b0af6 0x11fc242853f0bc2 0x12dc2ee82850116)) (q (w 0x10dc11444818902 0x120408086290e22 0x8e42bc422981ce 0x8a424081010f5a) (w 0xd0432c422981ce 0x7c41b481bf040a 0x10641f581110226 0x9cc24d8114837f))) (q (q (w 0x15cc43881bf04ea 0xe6c06881310ae2 0x82c08581bf8732 0x14f417f84550452) (w 0x194408a406780ce 0xed41a98307036a 0x15cc17b85d90d82 0x14ac06881310ae2)) (q (w 0x14f41cc839b0af2 0x34409883b48473 0x40411c83eb831a 0xbfc22a822900ce) (w 0xa8402d40678a7a 0x12ee428852a896f 0xdec2b981470861 0x15d411f80b7076a))))))) (q (q (q (q (q (q (w 0x51e0ca818d0a56 0x19c1f781010976 0x14f407384550452 0x1142033c2ff0416) (w 0x10a4104830b00fe 0x91c1258219022e 0x406142828702fe 0x1b7a033c0670ac5)) (q (w 0x10140bfc6b106fa 0x34423185710ae6 0x82e29e83990736 0x32e0ec881d0195) (w 0xc3a114c0f904a5 0xdf60c982ff81f2 0xfbe0c980f90b45 0x82c114837d0a15))) (q (q (w 0x3e423244318a7a 0x9e07c802688ab 0x119622681310fa1 0x128425f802704ce) (w 0x10c422a80f90a7a 0x1152013c50b0a7a 0x9c285853d06fa 0xbcc19140278862)) (q (w 0xaf4160830b0926 0x83c0288429021a 0x213425f82470496 0xea438a81fb03ca) (w 0x64c07c852b0a92 0x142c013853d0416 0x7a028c53d08aa 0x13421a82c1026e)))) (q (q (q (w 0x2d40458003009e 0x38c12880b3018e 0x10e4217823b01c2 0x14ac105821d07de) (w 0x64c0fc80f9012e 0x1192001c3f30a7a 0x11fc14281010476 0x1c3c225853f0bda)) (q (w 0x1eb42d382c10616 0x14ac2bc844d05ee 0x7e29e819301f2 0x3e429e84a1097e) (w 0x9c028850b0006 0x8cc3b380308007 0xec408a836704be 0x15c42b981290686))) (q (q (w 0xe541df80d108c6 0x211a013c3990736 0x165c22481790856 0xc607c808d0e2a) (w 0x452013c0270a79 0x8a2026c7fd036a 0x102c2bd4027804e 0x14ac06885710f5a)) (q (w 0x113c29e839b0782 0xc01380f9011a 0x18fc42340278a92 0x7bc17b82130af6) (w 0x13e07c853d0af2 0x23422784790061 0x9c2a480f90a7a 0xfe01f888e804f))))) (q (q (q (q (w 0x14607c80b10e41 0xe00182b3004d 0x9e00280070181 0xe0a059c1f10229) (w 0x1c06140b581f2 0xefc29e40c7800a 0x123c24e4101822a 0xabc16882a1058a)) (q (w 0x1b7c2fb87910b4e 0x2a417885490622 0x12d4094810100f2 0x384224853f094e) (w 0x3e403380c70bf6 0x2d402583950162 0x14429e800301a2 0x19ec1bf83ae80a3))) (q (q (w 0x100a063c1b5076a 0x1f8436f80230fbe 0x35427b83ae8203 0x564080803910c6) (w 0x45403c80410012 0x14f40688129018e 0x1440018067016a 0x13cc12481f680a3)) (q (w 0x35406983070476 0xdc07c804100ea 0x1d40b980d2816b 0x2d40da8041076a) (w 0x14411440b5806e 0x14407c83d680a3 0x40418b841a80a3 0x252063c3e504e6)))) (q (q (q (w 0x1b9414d4015802a 0x21ec06a40d38dbe 0x1b7c057412981b2 0x45406a80210072) (w 0x344234402180ea 0x2ba01cc0f90a7a 0x34c14b807b004a 0x1b7c37a80af8dbe)) (q (w 0x30e01780c2826f 0xc620dac06d0b95 0x6d406141e585ce 0x6d602880030187) (w 0x34c057807b10bd 0xebc18740af8dbe 0x1ac40c6816710c6 0x2bc14c83890db6))) (q (q (w 0x43c01c80f90a7a 0x4dc08f80ae83ef 0xed425683b0815f 0xadc15c8128826f) (w 0xe40fb80af026e 0xa6c01180548073 0x35406c807b02de 0x1b7c20181e5006e)) (q (w 0x14f406880b48047 0x1d4425816f0db6 0x8e0118299007e 0x35a01bc35d0229) (w 0xdc14d807b05ce 0x1b7c13b84050806 0x7b413b403f8202 0x1d4047884b040e)))))) (q (q (q (q (q (w 0x8c01f82990082 0xc03381b50072 0x80c056402380a2 0xa6c43b82ad0d2a) (w 0x1b7c202840307c6 0xc5c1c5841c8073 0xe43ed403f84ea 0x43c13a803f0fb2)) (q (w 0xdc38640398226 0x1b7c39484050806 0x116c09f87da806f 0x9cc0154041880a) (w 0x10408a402b80f2 0x78409f883a80ab 0x35404f82070412 0x45408f800b006a))) (q (q (w 0x29a01ac31700aa 0x23c08a8209027a 0xac061803500ea 0xae01c8037062e) (w 0xc5c06180210069 0xac01c80c7006e 0x14400180670046 0x8407c84328043)) (q (w 0x125c2ac40238006 0x3ec295402b81f2 0x64c388853f08fe 0xe6c1cc836b03be) (w 0xd607c853d072a 0xde11f837d0a05 0x156401b83ef0a15 0xfb201ac53d006a)))) (q (q (q (w 0x12642ac403781f2 0xac07c8035006e 0x8600180210046 0x177410982410b25) (w 0x152407c808d0062 0x5e402740238a7a 0x14f42ac85490046 0xdec27440238452)) (q (w 0x14f40f780228057 0x1772011c22901f2 0x3e4018c57b0482 0xa8c3a9805a806b) (w 0x1d0c25188550542 0x16742f085a701c2 0x1214184853f094a 0x1ba430b847f0906))) (q (q (w 0xbdc07c857b0482 0xd62bc80350116 0x9fc02e83bb0449 0x129c1fe83f905da) (w 0x111c22484750b3a 0xde17b80f901c6 0x45201cc0f90825 0xe405c874903c6)) (q (w 0x15ec2b9824106fe 0x1fc04583650732 0xedc1da834b006e 0x6340c7819102ee) (w 0x15642408579006a 0x7e407c853d01a2 0xde0df853c806b 0x6ec02682730cad))))) (q (q (q (q (w 0x3442b885730ffa 0xdc1cc839b0262 0x12d400f40378a7a 0x8e428587110a7e) (w 0x8c01a8559006e 0xfac07c80030042 0x84011853d006a 0x1b542bd401f8006)) (q (w 0x12dc429403581f2 0x109408683d1093e 0x85c25484e107f2 0x16bc2dd834b0612) (w 0xedc1fb886109fa 0x3e42bd85750482 0x6540c7819105ee 0x15642bc8035031a))) (q (q (w 0xde17f853c806b 0xb5c3a584910625 0xac41fc83fd03d6 0x16e42d785bb09c2) (w 0x15d406283b70696 0xdc0c68195028e 0xbdc07c853d080e 0x7c01a85590af2)) (q (w 0xc01080230a7a 0x7e13286f88007 0x86103808f059d 0x10bc103807f01c9) (w 0x8e2d984fd038a 0xd627f86b90b65 0x8d201bc45d01a5 0xe61e682cf00de)))) (q (q (q (w 0x87a001c0030ac5 0x714100404d88e2 0x1461ee8400809f 0x14a2027c04f0465) (w 0x59c08a405581da 0x176137870280b7 0x19e07680f70a05 0x1d6089826b0719)) (q (w 0x1e60f681f30791 0x1b2c1a980a10285 0x41c34c407b8242 0x27e07686848117) (w 0xc9418383ab0ae9 0x112c29f842d096a 0x1ec41bb81148143 0x2be0838689015b))) (q (q (w 0x171205ac1070d11 0x1b340be814506e2 0x28407080b10aea 0x1adc047800a8143) (w 0x2cc20c40b9840e 0x39c35540b386f6 0x18e41d7827903e6 0x14f413c81f307a6)) (q (w 0xc08187ad01ce 0x1fec00182910fba 0xebc05f40c38006 0x7cc1e986390806) (w 0x1d7c3d6806704f2 0x6f40b7853d0ff6 0x142a05fc0030186 0x31e2db80c38586)))))))) (q (q (q (q (q (q (q (w 0x15cc2bd84ed0cbd 0x1d7c3d685750b5e 0x2fc26587fb0476 0x174429e40bf8006) (w 0xe642b940d5831a 0x2fc06a828a81af 0x19c12940bf8006 0x36614581bd01ab)) (q (w 0x5c420e8307018d 0xa3407381070382 0x132c001828b0aea 0x45416f83c2818f) (w 0x106417387fd0366 0x3961bd87fb083a 0xb7c07dc26d0229 0xc04580d50203))) (q (q (w 0x7cc20683d2821b 0xe6c080806704f2 0x394045853d021a 0x40600180bf0a82) (w 0x436080867d0005 0xdc069886f0661 0x103408a83e707ba 0xa2c03381b307a6)) (q (w 0x43406c839b0116 0x14f405f80e50202 0x3dc11740378006 0x70205fc5490a16) (w 0xa3414581070f1a 0xb7c07d867c81a7 0x27a07dc00301b3 0x10bc2ac852b0752)))) (q (q (q (w 0x34407d810189fa 0x19a01bc0370a7a 0xc1c14585b9037a 0x7c40cc841b05ee) (w 0x6cc32a80670192 0x13f4145842f037a 0x3ee34682b504ba 0x2bc3fc8307017d)) (q (w 0xc01b82b501f6 0x9205fc53d01ae 0x17ec18d80ab052a 0x8d41f481f5004e) (w 0x53c0598419022a 0x2bc3fc837b0cca 0x2fc34682b504ba 0x31a013c0370006))) (q (q (w 0x9c001803704ba 0x2bc12e80d2815f 0x9e01b8003004e 0x2be12c80110519) (w 0x9e0018037004e 0x40201bc0110159 0x141a05fc00309e2 0x13f4161842f0e2a)) (q (w 0x282063c0670b76 0x662050c50b0586 0x13f4063842f05ee 0x2842ba40c78aea) (w 0x6340dc825d00ce 0x13c429e80bf0f92 0x2860018027016a 0x2fe1ca82b50ae9))))) (q (q (q (q (w 0x15cc06881b90ff9 0x28429e80d78732 0x9e2050c003004e 0xa2c08180118022) (w 0x4440dc80fb8522 0xb0c2dd4101821e 0x15d4285810781ee 0xa440a0840505e2)) (q (w 0x40406a80b50206 0xbdc08340d5816a 0x15d42bc81078a16 0x9c05a810101aa) (w 0x34206ac0a10006 0x9c29e80d50202 0x16e2013c0a10006 0x63418740a185ee))) (q (q (w 0x22c033853d01ab 0x9c27887fb0516 0x184c06041018006 0x2cc318810d846a) (w 0x1fec14581b301ca 0x4041cc857309e2 0x2ce00180270a7a 0x39c06ac0d50515)) (q (w 0x132c29e87fb051a 0x9c3fd80b301a6 0x2dc01140b38006 0x1f2427885590a56) (w 0xeba011c28b0476 0xa4403d80230ffa 0x2cc01381b90a7a 0x16ac38840238006)))) (q (q (q (w 0x142c069c31f00f7 0x10417885590aea 0x822020c0670222 0x50409d84050146) (w 0x10412e87c9051a 0x34a020c0b509e2 0x15d42bc850b05ee 0x1f2069c0670ab2)) (q (w 0x4ec0ab82090162 0x9743e4800b0196 0x44402080d30c62 0x2d4033811f021e) (w 0x9c05980d109e2 0x8e29e80230006 0x15ec12280fd0e21 0x22c03385590a56))) (q (q (w 0x1e1440080908083 0x10606c8041015a 0x19c2ac807b0899 0x22c020803700f7) (w 0xc01380d90f5a 0x3b429540378046 0x1f600180d90083 0x15ec33782450929)) (q (w 0x1f4048c5590a56 0xc01380d90f5a 0xc01180af0046 0x15e406880a080fb) (w 0xc06c87ad0082 0xde03e80370046 0x14ec28580f7089d 0x10620083c50d3e)))))) (q (q (q (q (q (w 0x15d42bc80d1020d 0x8143ed807f0082 0x6e40a0813b0412 0x444081868d0522) (w 0x1b6425e4041816a 0x100410487310146 0x4440a0813b080a 0x44148407d821e)) (q (w 0x43c088807d0516 0x814207807a8023 0x43c08880fb0276 0x4405a80670f5a) (w 0xc01380370082 0x106a001c53d0046 0x8e1f28011805a 0x9e07c80f30a35))) (q (q (w 0xba201bc27101a9 0xc8c16080418562 0x38c29f84b5064e 0x1ee041850b01de) (w 0xde138871f006d 0x4841ab883b0fb5 0x14ac22b855880fb 0x284041851c8143)) (q (w 0x184c3f782068143 0xa340848817046a 0xdc050825d0516 0x145a050c1750006) (w 0x284056c0f301da 0xde0ba8003006e 0x422050c0d70ff5 0x344146828b037a)))) (q (q (q (w 0x5d400180370142 0x101c03d85788143 0x14740ba80030a46 0xa3408281750006) (w 0x1fb203dc271018a 0x1ec05040af8366 0x9c438f8037017e 0x1aca01bc5630142)) (q (w 0x27a03dc68702da 0x1564295809f8106 0xc25f85c30a3a 0xf601e80a182ea) (w 0x170c059c7270a39 0x5d400184bf016b 0x400d8098817f 0xe6c14f82ee8003))) (q (q (w 0x12340f1800108b2 0x183421f84a7022a 0xc2422485c30366 0x15d421e82b10582) (w 0x744193832301c6 0x142c17c8083063e 0x41405f857b0a3a 0x39c0ba8003018a)) (q (w 0x242000c28b051a 0x14c084401b8f5a 0xc146828b0002 0x208c049400182ea) (w 0x4ec104820500d2 0x5d400180010516 0x24600180b28003 0xd041b784cb0b71))))) (q (q (q (q (w 0x100c200863905e2 0xc8a04cc7ad02ea 0x56404c85230142 0x1a5435b80930012) (w 0x7cc31187ad040e 0xc089826903da 0x6a04cc00102ea 0x264000811504da)) (q (w 0x454136803c8037 0xc04c801b0a46 0x412c800102ea 0x6c3af80ac8037) (w 0x6e00081750006 0xf60db81050521 0x4841a985a10fb5 0xe6406885710ae6))) (q (q (w 0x1474041844f0736 0x96c0ba80030222 0x1142000c01b0002 0xc28e808305f2) (w 0x600087ad02ea 0x26607b80f30a01 0x6c00080ad007a 0xdc2b181750006)) (q (w 0x6e1f383048003 0xf5201bc105051d 0x44c02e40a185ae 0x44424d833080bb) (w 0xde1368036817f 0x18da065c111105d 0x1cbc1c640d38b5e 0x35e1a680d281ab)))) (q (q (q (w 0x138415d82bf0141 0x16bc2dd85b90b7e 0xb7c08a40a1869a 0x5c40e040d980ce) (w 0x3ee047866c81cb 0x1f6a080c6a10fb5 0x1f1a083c6950fca 0x1454287851106e6)) (q (w 0x16144028788823f 0x1a1429541298b1a 0x4de2de86608263 0x1482000c27d0001) (w 0xd54182414385f2 0x17615a805c828f 0x20da0a7c0690fed 0xad406541578222))) (q (q (w 0x47e317811e8197 0x1f20bbc32d078d 0x4a42bf407d8222 0x5b408a41298b1e) (w 0x5f60eb800a82db 0x160a0c7c0690125 0xed20c8c58b072e 0x6bc148419386c2)) (q (w 0x35a0d9c53d0333 0x9b42ff40d78726 0x15741cb855a836b 0x14b41cb852e8373) (w 0x15c41cb85728377 0x7060888878837f 0x9b40e8c1a30515 0x91405b822683bf))))))) (q (q (q (q (q (q (w 0x157c1c9855a816f 0x78e3e2818a83c3 0x8ca07bc0f7063d 0x79640082050306) (w 0x47e1a6864f023d 0x47c2c181370af9 0x4de1b785ce823f 0x12e4243859d0745)) (q (w 0xe8427241ef897e 0xe9c0f78327074a 0x15607c805483df 0x29e05482ab014d) (w 0x62a0fac21b0c79 0xdfc3bc41f78236 0x16bc23f864c83f3 0x80e0f8875683f7))) (q (q (w 0x158a036c06d1019 0x8543b9420b81f2 0x8a63ea8114843b 0x40c117c2df036a) (w 0x91617082868473 0x91e0e9814b0229 0x8d2124c5e90e49 0x221a123c237048e)) (q (w 0x94640c86ff0066 0x9220cfc11d033d 0x1e6a124c5e9110e 0xa1c141818d0476) (w 0x1bfc019881884db 0xd3c1c388348067 0x207a139c69b0c72 0x75c3ba427582ca)))) (q (q (q (w 0x9e63b0818a84ef 0x24a147c48901c5 0x122a14ac0050012 0x122a02fc2d100be) (w 0x19ea02bc2d900ae 0x2a14bc6b102e2 0xaae0238299808a 0x18f2156c1d71035)) (q (w 0xa5c08a42af87a2 0xade09885588567 0x17ca15cc1a70f39 0x9b215dc08101e2) (w 0x7140b1426d82a6 0xaf6078866882c7 0x121c2e1828308ce 0x7b41e540f181e2))) (q (q (w 0x79414542c183e6 0x95c0f2c8031012 0xb460218002858b 0xae216cc0030609) (w 0x1b7c01642e984aa 0x1e401c42ff88b6 0x21040c5403983a6 0xc263b38722860b)) (q (w 0xf2a187c1530c95 0xc4639e81d30f4e 0x3840718089084d 0xc5e0c683b68113) (w 0xc661198153065d 0xc6e23f84e10cfd 0x21a192c0eb08f9 0x75c441408784c2))))) (q (q (q (q (w 0xbc13b435d808a 0x1ce4197866a805f 0x5440a986d9024a 0x9de1d482ee82a3) (w 0x3a405bc5e5016d 0x5541b740e9838e 0xd86252866682ab 0x24a1b2c82302f9)) (q (w 0x1e242b9436b8006 0x6542b743718aee 0x1141b541958b22 0x161b2800503ae) (w 0x200c0ebc0010a79 0x40f2853c86cb 0x4540d481f68003 0x411681d70396))) (q (q (w 0x46c08a400186ca 0x53c00541cb858a 0x183c0e581d683cb 0x452000c001040a) (w 0x6a43bb41cb8fae 0x9bc13581f7822a 0x9be3f48298845b 0x4543dc8187039a)) (q (w 0x61e3eb822d1012 0x8b62e1839308b1 0x39c14881ad00cd 0x7260d181c8858b) (w 0xed4388822d0ae9 0x77c14582c502e6 0x68c2ac81c90ae2 0x47c09441c98002)))) (q (q (q (w 0x107c27c842d09ae 0x6b40c1836f0b9e 0xcc40c38579031a 0x7b40e7838f0516) (w 0x1df40e2886703e2 0xeb208fc209040e 0x10b42ba834d0186 0xe4c2ba4129883e)) (q (w 0x15e42b881290307 0x4a60d681af031a 0x50c37e8737083d 0x16dc2dd87ad05be) (w 0x6342ba83930186 0x50e07381ad035e 0x1ca41f280a30021 0x61c0a18570830f))) (q (q (w 0x50e08f82890252 0x14fc25a87950a55 0x15642bd82f70262 0x9a4000857901ce) (w 0x1fc0a187b90516 0x28c3fa4001823e 0x9a408f80010806 0x60a1828b03e6)) (q (w 0x734051c45f0531 0x1fc2098c001024a 0x49408f8131039a 0x1efc09440018002) (w 0xa3431181f30c4e 0x5d400081b30522 0x40e481f68003 0x9ac011400183ae)))))) (q (q (q (q (q (w 0x47e1ee86388047 0x4a617c808505dd 0x1a1206ac3d901a9 0x1410440b7816e) (w 0xab40b4814e800b 0x50e08987a48263 0x8120b4c2f70b51 0xcc0f24005800a)) (q (w 0x61e08982728067 0x106a0d9c2f709c5 0x9ac3964087810e 0x13541b885708393) (w 0x77e101811483af 0x16d20dac1030369 0x99c12441e5842a 0x10dc339871083db))) (q (q (w 0x8b60a6830483ef 0x105a133c2e307e1 0x1b9a139c86d02e6 0xd9c13c42898426) (w 0x1b6213cc3b5076e 0x5041d842ad8236 0x42c17242c5876a 0x95c39e810c85c7)) (q (w 0x93c2b042e583a6 0x19a127c6290a4e 0xaaa1b2c09905be 0xdba1b5c77d011e) (w 0x15921b4c36902da 0x2a1b8c5690726 0x152a1b9c0fb08be 0x6ac06e4377811a)))) (q (q (q (w 0xdfe1ee878e86fb 0x89401481610291 0x6ac3bb4029844e 0x157c1c8855c8293) (w 0x53e0a7810c82c3 0x1562112c309046d 0xbec18d4227886e 0xc6e35786528613)) (q (w 0x158a1c1c44708ea 0x121c3c51d0422 0x7d428e43898242 0x10ea0fac5630af2) (w 0x74039829f091a 0x26c04e82d503ce 0x3bc2248061087e 0x27200ec2fb01c6))) (q (q (w 0x74224800f087e 0xbec040872b01c6 0xbdc2dd400f842a 0x1861828002803b) (w 0x1d0202bc2a500ad 0x95c3ad40738ba6 0x3be38487c88103 0x1a2a0f3c3d905fd)) (q (w 0x12a417641d783ae 0xb3c0358444853f 0x70a152c1d90cd6 0x121c43e41c38222) (w 0x114a167c4ab094a 0x187216ac39f074a 0xbdc3ca42fb84b2 0x65e0cb828e85ff))))) (q (q (q (q (w 0x10021c5c25d0519 0x1a021ccc1530d02 0x4fc0f1439f82a6 0xc1c0fd413f821e) (w 0x4ec0a0834683f7 0xd761ae8828868f 0xeda1d0c0010ac5 0xb741e5413f827e)) (q (w 0x3d436a42dd85ce 0x1d7408a40f58342 0x1eca01bc03d006e 0x68c08a808107be) (w 0x9743e481af0352 0x2063b382aa807b 0x6bc12e838d02a6 0x6840c286808343))) (q (q (w 0x97414581a9022a 0x6840a581428343 0xa2a01ec001007a 0x65c28541a182ce) (w 0x9740d041978aea 0x13ec072828a8343 0xa173c10f04ba 0x1fcc17343a3807a)) (q (w 0xf43e480af0362 0xe8c0d087d30716 0xe3419580ee8343 0xad40d0825d07b2) (w 0xd1c29d85b881df 0xc1c15a840505e2 0x4543e48141007a 0x97414680e70342)))) (w 0x173c3e50363 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1581239),(1,1425561),(2,12550856870),(7,299612319735147573609870073873),(8,1139547611298496664),(10,12215050386),(12,134702725259445),(13,9187582049926497345688),(14,66527836110880),(15,9335147005211651268781),(16,1094498966547349657),(17,1139547607875887256),(19,12886147105),(20,6368939076971017257972522568499240),(21,626470506329548899088008151072),(22,136905574031512),(23,842273747645980823),(24,9297451779564207603734),(25,8965964399369407094918),(26,6752003759926015164442),(27,106113610784913),(28,133605830910133),(30,139101174456495),(31,139101979648157),(32,4575211410680483217436),(36,1121524411998216303),(38,36270136028414079079350296),(39,93698687838172068329078806),(40,136905507012789),(42,12886179873),(43,230281330858954635311359008774),(45,98967926169768),(46,1139543762806513837),(47,28110587807869520008265734),(48,8486322025807008301209),(51,10470162465),(54,133605830647955),(56,14161469587),(57,73450914353572713774268550),(58,9335151511563211907253),(60,133605830926517),(61,133606435250349),(62,9335174024610325127337),(64,103366643802282),(67,1139544860908806312),(68,1842129481448554525),(69,132504104411281),(72,19194560544),(76,10201727009),(79,157234122432537),(80,307045703955184266751240765472),(81,100617059246226),(82,129206374998186),(83,50780788071051228687237254),(86,10470228001),(87,139104395731117),(89,19194380320),(90,29059383328),(91,4611951758295341178902),(92,100617260572810),(95,1089995916877160617),(97,9664602193),(99,74962256073003293169532960),(100,8633923006042299809964),(101,1121529364297031849),(102,11677851751),(103,10134339616),(104,16107036719),(105,544996035031400504),(106,76473745663680669208248497),(107,544997684231733304),(108,7121217923957040218145),(110,136905372336297),(114,8855504605810728960144),(116,4612203964823819755545),(119,1139547611231428795),(120,15975722638823687389209),(122,4612194985662782857233),(123,193521630511121),(125,100617461899411),(126,10589552563342149124128),(127,544986136809275417),(128,623997044361407791257596911796),(131,73148498426729119549341864),(134,846779546229506194),(143,1121529914053157045),(147,127008761045127),(148,188021186420761),(152,842273747243294867),(155,1080990369574109295),(156,11677851755),(159,8892384588107202551977),(161,9335142475223409205418),(163,9187528014428691398808),(164,132503433502889),(167,846779546229506199),(168,8965959893570219761815),(170,129207784300683),(171,1135044011537260713),(174,8892384588107202551974),(176,1080992565912526906),(177,806175123316146202),(178,100617059377302),(180,1693419988130340967),(181,824242854582960266),(182,130304208887976),(187,1099011915513651410),(189,846779546565230738),(190,842273747645841542),(191,9187564045425673183385),(192,4058495388490882351126),(193,16107036775),(195,9187568552323835101357),(199,98416492470406),(200,1135035764393869423),(201,623996742093032377854448730280),(202,9298239982621621100591),(203,72540862334592779186077718),(204,132504104591520),(205,297140974715081595626671513649),(206,14564352155),(207,136904701239465),(208,139101174456493),(216,9335174019113236783284),(217,544999332760715296),(218,869290946961055897),(220,1053968769125048378),(221,1053968767111782428),(223,15705358447),(224,1089973376687399081),(225,1080969475833340048),(228,1139544311153041589),(229,1139516820677845160),(230,100617462005907),(232,106115489980589),(235,8929278100439850401842),(239,1139531664017686696),(240,1080990366889271354),(241,8633913992795529773222),(242,4464634543873532026905),(243,1139547611231658188),(246,9335146978822566682758),(247,4464621020978478514208),(250,1693489812219297908),(251,702594531178397728),(252,132506923163821),(253,626434233943148340995812687904),(257,139102986346675),(261,1572897),(270,69823804556050088671256598),(274,103366643761308),(275,12483526683),(276,869293695874465952),(278,71032878224385271357874344),(279,869290946088640665),(284,106114617417881),(290,96723215973969593341706272),(291,8965964399368870363290),(292,8965964399368870273158),(295,1135009371148263485),(296,8965964399369407144070),(297,12214714400),(298,1121528813870096557),(300,106115557187752),(307,1135043461982658740),(310,96722736381154319414001696),(311,100617059352722),(313,1139547611231649965),(314,842273747377684630),(315,188028702883910),(316,72846451637448772345528495),(324,96718677800160054364004384),(327,4058499894839557226518),(329,220457719136328),(330,10201784459),(331,136905372786861),(332,11745247366),(335,235851150409750),(338,133605830910135),(339,846779546028318867),(341,1433746),(342,1094477526070583465),(343,13872514559911175585817),(345,1121528813870022824),(346,139104932995265),(347,1288131758478589974),(348,1085470876840091821),(349,292764215570382873),(350,157234525061145),(352,133604757184693),(354,16175169705),(359,849264650346164774728439889952),(360,1253521),(361,61479310120983581885907971940762877992),(362,37783101327067960268169248),(364,119311240331438),(366,133605495578802),(367,106115020071065),(368,1116992773347090489),(369,475423382503541968087664427144),(370,9003105588795135139996),(371,9335174032309255413947),(372,9187564043223696793773),(373,4575211411229903487004),(381,1085473625619161256),(382,9298276039463032750258),(383,1585335796431585309),(386,8486322025807343861928),(388,15201202550771682639897),(389,224306613780509),(391,9335137998015013806255),(392,9003105604188365086901),(394,139103053611165),(395,16175136817),(396,8486524694388450672815),(397,94907798075657602397036570),(398,1085496717980688557),(399,1585329197147226129),(402,1441187618846343197),(411,16107036779),(415,108203104102101054196080678),(424,132506655146185),(430,127006143865007),(432,227054654513177),(434,106115019964449),(436,129207784341672),(437,127005875363993),(440,1080990367291924544),(441,824258249356419210),(442,37783101318056363772248104),(443,126456051843095),(446,136905372328105),(447,136905506963637),(449,86747548793258855467769882),(450,9187041549242339688470),(451,105563317280823),(452,127006143865001),(453,139101174456480),(455,9187577558970112794774),(460,9187537022175688433839),(463,1103511113872875695),(464,1499200),(468,1490967),(471,128658296397871),(473,8892389116999019921579),(478,522480786076352594),(511,1139547611231748312),(528,193522167414816),(529,132506721984687),(533,3449143),(535,3514655),(539,10469466139),(543,3449113),(544,3514649),(545,3547417),(550,193530690240544),(551,7382237206),(558,132506923581645),(559,100617059246215),(560,837769596718923808),(565,252231819058216982),(567,3547447),(570,3416379),(573,4464526432741584461856),(579,3547457),(585,222656742391880),(591,3187027),(594,3383639),(595,3449175),(596,3514711),(600,495431697165647904),(601,136904768585881),(608,134156727894237),(609,3449191),(610,2941038),(611,1135039612953878729),(614,134156727894228),(621,1094478076094660755),(623,495431696897146912),(628,72846488039968136470396960),(629,4612194985665601699900),(631,563013732679901244),(633,495431697165582368),(634,126456051392551),(636,3440750),(637,1139540462862344379),(638,3506286),(639,60475287224342),(657,16644243545),(664,6309281895008751058966),(669,131956831797359),(671,3383583),(672,15772131501),(714,2629919),(717,19193585689),(718,3449209),(722,4464634531778367258656),(725,2892063),(726,23689691158),(727,3383406),(728,544992733207773209),(730,544999333968937016),(732,60479314264096),(733,60479045763104),(735,544999334170386520),(736,12953550897),(737,3547423),(740,9298217464627847397532),(743,131957100691567),(745,1094477525801844870),(746,139104596893867),(747,28185985046),(748,139104396075240),(749,139104396075234),(751,37783396492987540009615392),(752,3514721),(755,102814874558598),(757,3099395317540793450536),(759,3383607),(760,309521584070535900715876286496),(761,19647073926779507122053142),(762,48384014811158),(763,396355253806825498),(766,495426749027729430),(768,1040432131183337622),(771,5369282585),(772,3416445),(773,106114953126063),(774,213310893555784),(776,1121529912374952103),(779,3394597262067920928800),(780,1058448728581857446),(781,129758144192687),(782,132504104698031),(784,132506654728361),(785,103916131229862),(786,48383209504793),(789,4058499894839288791062),(792,102816619372691),(794,103366642786347),(796,136905574195431),(797,1094477526070542490),(801,9298244486775166017692),(802,1693419988129865753),(808,1139543212648267957),(813,1139544860908855483),(817,7084252354570109820987),(819,188021991727129),(820,157232310468633),(824,4612231017211601027128),(825,1292566082363932698),(826,1085494519024451751),(829,136905372786864),(833,396360749821411350),(834,1288061931168702486),(837,3407982),(838,106115422724249),(839,495446542451744793),(840,12953452577),(841,132506923262125),(843,157233854021658),(848,76171514204273412018700455),(850,1121529911972389045),(851,76171477315286115515269330),(854,170428060852274),(858,102816283967515),(861,849303339624973870246088081440),(862,86749319432977109074837529),(866,1441187618913443865),(868,132506721984657),(872,1396214294534086678),(874,4612181450124486377504),(876,133603213631654),(878,136904701657289),(879,136903761952921),(881,136905372786904),(883,11806479192865622130720),(884,11806479192865622065184),(885,139104932921525),(887,1139547609687875765),(888,8929070911221921120426),(890,136905372663977),(891,136905506881717),(892,8966176069101918019757),(896,1121529911972421813),(905,134702725243034),(906,19193585696),(908,1094477525197996179),(909,136905372786914),(910,29058400278),(916,139104932790453),(921,1135044011537268916),(922,136904768463029),(926,1099011912359174291),(928,1058448728716075162),(931,14020088496554242416693),(934,133605831155925),(935,132506923409583),(938,14564352146),(940,1044962122311000233),(943,106115557032093),(945,1121529913046163637),(946,1040428282691272873),(949,136905372786854),(950,100617126535334),(952,1103514961828012178),(953,69823804556050088738611222),(956,132506990272685),(958,127005875363990),(959,127008157278374),(961,1139544860371943580),(963,29058588704),(966,15772033197),(968,188022394601527),(969,12886081569),(972,30790016974880),(977,102816283992218),(980,139104395583661),(981,1139539913509036205),(982,16912711773),(986,129207784399023),(990,1085496717980590253),(991,1121530463741853863),(993,130303873360038),(996,139101174456496),(998,136905574195369),(999,9187573052624927580329),(1002,106114617516192),(1007,1121531011081502901),(1009,14564303000),(1011,132503836156077),(1013,1121523862846480534),(1015,85772310077578),(1016,10201784466),(1022,139104396075184),(1023,8966153550553756868782),(1025,106115422871725),(1027,869298093920968871),(1029,1058449279075877039),(1031,102816284008587),(1034,102815746965565),(1036,1094478076094898346),(1038,133603213631623),(1040,34155253821948813988233265),(1041,1499271),(1043,842269349196906635),(1044,127005875388591),(1048,132506654875817),(1049,8671010152272834715817),(1052,11437499272096421175318),(1053,139104933011688),(1054,136905372475561),(1055,1139544861982597307),(1057,12215058455),(1058,9150620988537844391975),(1060,1819518574713471015),(1067,837770148085809267),(1068,127008761110703),(1069,846779546430816403),(1070,63145794036039231774494875204129857584),(1073,132506923409578),(1074,1121528813870129327),(1076,105564861636764),(1077,1121528812057993369),(1082,139104396075057),(1087,19194626080),(1089,11745247370),(1090,102816082534555),(1092,2031705),(1093,21542395936),(1094,76169411027718040785748122),(1096,23689879584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1f24146805301c9 0x20fc01e81b10222 0x39615a825d05ce 0xa340738145032d) (w 0x14f412e86ef0de2 0xd1415a853b0002 0xf406483671086 0x3bc00086f109f6)) (q (w 0x6dc09d814104ba 0x39437781150f92 0x36c08440c98342 0x1940ad83810076) (w 0x3243b882310012 0x1bc414687c9036e 0x196c27d86ef022a 0x97400080ef01ca))) (q (q (w 0x11aa004c1a1007a 0x147a01dc28f0c6a 0xec4228119042a 0xee00085c10c56) (w 0x11240a2842b009d 0x4641cd80e30302 0x97401d8548809f 0x210c29d838b01ce)) (q (w 0x4004803d0a7a 0x19600088428077 0x16c41a586c90a15 0xf401d853d0232) (w 0x9740de828a8193 0x144c064850c81b7 0xee01d800901b6 0x1604007c00f0c49)))) (q (q (q (w 0x12c08480c5009e 0x14f4073825d0076 0xf400485230716 0x13c28f403b80ca) (w 0x14f4073825d0076 0xee032803d0716 0xec025c0010a91 0x13e02987c88077)) (q (w 0x14742bc800f0a15 0xec19a8109018a 0x148c02780e70096 0xc7c28540098012) (w 0x974004828c801f 0x15da004c03d0006 0xe0c06f403b879a 0x12e06a8576807b))) (q (q (w 0x1d2027c1c708d5 0x10bc38a405387be 0x1d638c857680cb 0x85c10c837510b9) (w 0xdc04c40c98502 0x5da01bc0e7015a 0xa2056c6a707c2 0xa609a81c7041a)) (q (w 0x15da06ac32d06fd 0x74c2bb40db839e 0x3960ea857681c7 0x15da077c3dd0aed) (w 0xf7c2bb411987c2 0x56e1e48576826b 0x15da0c0c3cb0aed 0x174c2bb4197865a))))) (q (q (q (q (w 0x6c61dc83328343 0x15da0dec3c50aed 0xb342bb41cf87b2 0x7560ec857683a7) (w 0x15da0ecc3db0aed 0x76c2bb41dd83ba 0x85e308857683b7 0x15da10cc3b90661)) (q (w 0x13342bb42318d4a 0xa0637b857684bb 0x15da147c74d0aed 0xee435042cd8ec6) (w 0xc7e26d857685cf 0x15da195c73d0aed 0x1ffc2bb42fd85fa 0xcc640e8576865b))) (q (q (w 0x15da199c8190aed 0xee40ab43458db2 0xd1e41d857682af 0x15da1bac7010aed) (w 0x1f3c2bb437f8df2 0xe0e1dc86f08703 0x15da010c0210aed 0x1ec2bb407980f2)) (q (w 0x4061dc810080f7 0x15da083c3b9020d 0xee402e417782ee 0x2fe1dc80be80bb) (w 0x15da0e0c3b90381 0x9242bb406d80da 0x94612885768493 0x15da123c2470aed)))) (q (q (q (w 0xee4065401f803e 0x61e1dc81868197 0x15da1c5c63b0aed 0xe42bb438d87fe) (w 0x5460a885768073 0x15da028c0510aed 0xb042bb43118622 0x47e08f85768583)) (q (w 0x1cca1d1c4c10aed 0xcc2bb43a78772 0x50e1dc81428067 0x15da139c2730aed) (w 0x7242bb41ed83da 0xb9617285768393 0x15da156c2ad0aed 0xee40eb41e783ce))) (q (q (w 0x1ce039857683af 0x15da152c2a50aed 0x14c2bb42dd85ba 0x2b6056857680a7) (w 0x15ca06ac0d50aed 0xe442a74337866e 0xd3419f43ab8a9a 0xeb615f8820869b)) (q (w 0x14921d8c0f30a31 0x8bc2a340ed81da 0x3b4073800301f2 0x8be0cb83a281db) (w 0x152a076c0ed0761 0xe4c29c87b5032e 0xec62a783950756 0x15e21dcc1970f69)))))) (q (q (q (q (q (w 0xde420843bf803a 0xd961b2879286f3 0xe321e0c2d10f25 0xbdc06b435586aa) (w 0xb2416b83bc871b 0xa8c14e833c877b 0x15e410a8670853b 0xe640d8433d8af6)) (q (w 0x8f416943438686 0xb4e2f08322847b 0x15ba1ccc2130505 0x13aa1e1c24f0cc6) (w 0xbdc0f743c58722 0x1ac3f843c78426 0xa0b5c06b02d6 0x5ae0b58295008a))) (q (q (w 0x93e1e1824f0aad 0xf0e2ba83930ae1 0x560b5806b0029 0x4ba035c1b50229) (w 0x37600080dd0cf6 0xe62097c3cf0301 0x71411a823b1116 0x11c124416b8d5a)) (q (w 0x11fc141823b046b 0x66a0b5c16b0bde 0xf1425884f305ae 0x1a120cdc39109de) (w 0x3ac04683250b2a 0x26c02b809c81d7 0x88c35640578562 0x92610886c5057a)))) (q (q (q (w 0x1aa15ec04703d9 0xecc3ac432585be 0xa1a1a9c3530eca 0x202a143c21310ea) (w 0xa3c12e43b384b2 0xa3e0d8885884bb 0x216a1e2c06d0181 0xd5c1d343c984be)) (q (w 0x37c2ca828286af 0xf2e19885e68507 0x824142802f1029 0x38429f847f040a) (w 0xe840a9818b031a 0x148c347402f824a 0x1d7c138815681c3 0x10dc1c985710516))) (q (q (w 0x452138c03d0aea 0x65c06a836f029a 0x43c11643cd8702 0x51413481f6845b) (w 0x8ec0008305022a 0x19cc15b41f78516 0xa6a110c221086e 0xd643aa81d383a6)) (q (w 0x3bc39a82c10806 0x15c41c0853c8517 0x15d41c980d1066e 0x5043b6887e8537) (w 0x5060878405042e 0xbc42dd80430185 0xa6c27e842f0282 0x13f42178091073a))))) (q (q (q (q (w 0x17ca048c39d0536 0x152427a8085062e 0x1562061c51d0ac6 0xedc0c6832d0daa) (w 0xe6c06183470af6 0x20f42b1835b0ae2 0xc29e80910aea 0x1dfc0ec82d88187)) (q (w 0xedc37a87cd0276 0x2442ba80c306b6 0x246048857506fa 0x24407387d50415) (w 0xa440db80988187 0x39c0618003004e 0x29419740918122 0x9cc1d185d503ce))) (q (q (w 0x4d40bb4099839e 0x69c2ba40a5815a 0x15c40df8393045a 0x97c1318114815b) (w 0x7e41b840c384a2 0x50617c83268277 0xd320bbc3cb0715 0x5c0f141b78722)) (q (w 0x76613c832e839f 0x1d5202bc21500ad 0x1c6140823100e2 0x15ba0f3c4c5067d) (w 0x65207cc00101f2 0x14fc23f8285076a 0x2c4103807f01be 0x98c0b9816f111a)))) (q (q (q (w 0x42b781d50226 0x60206fc23b0a7a 0x48408a81f3002a 0x4860ea8345040e) (w 0xe6c13d853102ed 0x4b403f85830222 0xcc41038121022e 0x40ea80df068a)) (q (w 0xcc10340df8a7a 0x37c019c1d50662 0xe2c05884fe81bf 0x754103807f02a2) (w 0xb042e4412181be 0x64408d80150186 0xcc410380331052 0x406f8121068a))) (q (q (w 0x1642019c0f903aa 0x6441c8813910ca 0xeec14f40df8b16 0x2140f285fd09fa) (w 0x10bc2cd40f9842a 0x7f2096c4fd0243 0x54610983fb0776 0x5ce0b3816f046d)) (q (w 0x1f20bbc4770635 0x1e4a03ec3570712 0x6b406c81a50346 0xc07387d50d22) (w 0x65612d880a81b3 0x11cc12183790525 0x1d1a026c21f009a 0xbcc17a804d03d2))))))) (q (q (q (q (q (q (w 0x80421083230266 0x182421584b51072 0x71c22384490a7e 0x4ce0e38798809b) (w 0xf3c23786d10301 0x69619181b3097e 0x121c20d823b0731 0xc9c2d284bf079e)) (q (w 0x7961e6853c8367 0xbe428e41e9872a 0x806389840283e7 0xbaa10bc39f0805) (w 0x3841e8809f0562 0x15e42ac82c90542 0xbbc2b185bb03ea 0x12a421781f305da))) (q (q (w 0x20c2d784e109fa 0x3e42a4409f8002 0x27e0f9809f0af2 0x407680f90af1) (w 0x27e0f9809f004e 0x38627e842f0165 0x4004833d01d9 0x7cc04f80e1004e)) (q (w 0x3860fd85b8813f 0x4e2076c5ad0281 0xdec0d8857310b2 0x7bc2ba80f989d2) (w 0x6fa0a0c3a10436 0x86c0f785750056 0x50600081410ac6 0x15642bd82410be1)))) (q (q (q (w 0x5042b181f30436 0x27c2bc800103e6 0x3e60f980f88283 0x6fc2b8830f0199) (w 0x7bc2ba80f90432 0x27c1d081f30436 0x139a066c1410af2 0x86c2bd82af016a)) (q (w 0x40668563016b 0x1dcc0df40cd8af2 0x15242ba802b0362 0x7cc17080b503de) (w 0x8542a440b59086 0x1524099855881f3 0xabc3c384e68267 0x158c00485490af6))) (q (q (w 0x27c05a80f90266 0x27e0798579019a 0xaa05ac083089d 0x1af4059402b8436) (w 0xe8410d81ef0aea 0xc22059c1f30af2 0x102425840cd8b5e 0x4ce10d85b90b6a)) (q (w 0x2ce00080270165 0x38406681ef0b21 0x16416540cd8266 0x7cc42182ed0136) (w 0x127c27e84a90882 0x16d415182d70c1a 0x16ec15880f901a6 0x2cc04f81f30b72))))) (q (q (q (q (w 0x65c10e40598af2 0x65c3b9409b810a 0x10fc009805681a7 0x3fc05d81ff0252) (w 0x1a5c2f784a50906 0x1af418486e70482 0x15d4076802b0af6 0x7bc42185490ab2)) (q (w 0x2cc17081f30af2 0x10fc02b80fe8057 0x4a424180130446 0x2ec12481ff03fa) (w 0xc2434b85ef094a 0x156419b80ed0d7a 0x1640f988430a92 0xac2bc80b305c2))) (q (q (w 0x12d416383608057 0x16c2070c323034a 0x15a076c3390676 0x2740ff8323001a) (w 0x2ec221846f096a 0x17dc30384ab094a 0x3b42b8400d8252 0x15242ac800d01a6)) (q (w 0x15e40f9884301f2 0x3602c80b3013e 0x1dcc211834102b9 0x15cc0df8139035e) (w 0x3e42a48563066e 0x2cc0f988430af2 0x36006802b00b2 0xb840f980cd0af1)))) (q (q (q (w 0x5e429e402b8166 0x11b4122826d03fe 0xb842a98121090a 0x1914163812e80af) (w 0x3c425584e70cce 0x15c2a48799038a 0xb84006809f1086 0x152202bc02b0166)) (q (w 0x1af434b40598166 0xa84044830a813b 0xaf4094852b0d7a 0x22618381b30d76) (w 0x1eb40b580b10139 0xcdc2b981390112 0x210c2bc805901c2 0xb84006809f03e6))) (q (q (w 0xae01580570166 0x2cc02bc12d0a91 0x10c0ca810880b3 0x14f42ba8199035e) (w 0x26c2b8839b0726 0x15242bc809f03e6 0x221412340898166 0x4e441887ad04b2)) (q (w 0xcdc2b981bf01c2 0x85404280090112 0x1642bc85490ac6 0x27c0f9800d0056) (w 0x3628e80f30166 0x10ac253815105d9 0x166224802b8b3a 0x1df441480690fe1)))))) (q (q (q (q (q (w 0xa540ac836e80d3 0xd7c10381250682 0xaa432882030c46 0xf94375802d0022) (w 0x4600681150e52 0xb63be818f1051 0x3433d818d0061 0x208c016853d01a2)) (q (w 0x7340c4836e8063 0x11410c88230016 0x45400885590062 0x21605a80830742) (w 0x22629e839b0ae1 0x442ac8031010a 0x4605a83a10106 0xb4018c1390ae5))) (q (q (w 0x208c05a8011037e 0xebc2ed83a68023 0x1f429e853b0092 0x4408880bf0382) (w 0x15ca008c00d016a 0x4e4068834f0bb2 0x12600680690a7a 0x86408387ab037d)) (q (w 0x12608781130092 0x1a41a780d10a79 0x44c05a8049074e 0x6fa042c00d0022) (w 0x86408081070f7a 0x2d40068049010a 0x46008810f0226 0x6fc2b887bd0305)))) (q (q (q (w 0x1ec03480308093 0x340488071022a 0x15c40fc81828063 0x2440388115037e) (w 0xc40448031001a 0x13a008c0b50022 0x158c2a485590422 0xb1c2fa40318106)) (q (w 0x3bc31c8336809f 0x8440fe408581aa 0xb1c0c081c50a92 0x7cc21584a705da) (w 0x158c2eb800d01de 0x26e00880310106 0x2760b081e90abd 0x45414b807b066d))) (q (q (w 0x27e006807b8122 0x45404f80ad0111 0x4401880910136 0x15d2008c00d016a) (w 0x14f41ca80190c72 0x660068823005a 0x3400c807d0229 0xb609880928033)) (q (w 0xc61ca82970ae9 0x3400c80690a7a 0x1a63da81be8033 0x2d400c80890432) (w 0xe1c13640198022 0x1c5429f847f0ac6 0x1f600c80110a92 0x6e31c801b0dc5))))) (q (q (q (q (w 0x1f41a1834f066d 0x1f600880b5001a 0x1f4049c19f0229 0x1dac006407d801a) (w 0x158c18b82ba8137 0xd3c2a4809b022e 0x14f40688019001a 0x2d203ec07d016a)) (q (w 0x1f410c801100d2 0x1a605a807d0112 0x98c3d683850af5 0x52c0a183830476) (w 0x1f60898843001a 0x9540c381670705 0x44c05a800d01a2 0xebc10c831c8137))) (q (q (w 0x1f429e809b0a76 0x6400880b500d2 0x180401681148033 0x2440ea80711046) (w 0x51c200402d801a 0x19a4058820105b6 0xb1c17684ab0b86 0x340f980ef06ea)) (q (w 0x5bc11940699086 0x52c413818b0342 0x26e16a861680fb 0x45417483cd066d) (w 0x4405a802d00d2 0xb600680190122 0x4e415281970ae5 0x1a40188114813f)))) (q (q (q (w 0x2d4016853d013e 0x3400c80910022 0xcc04d8574805b 0x4ec0fc87ad0476) (w 0x454061837f003e 0xa940388823065e 0x7e006809103e6 0xcbc3a0819d042d)) (q (w 0xc60718375059a 0x2c4119821102c5 0x5cc0b783710762 0x4540a58305034e) (w 0x4405a801f0062 0xb400680190122 0x7cc0278374803f 0x452018c083001a))) (q (q (w 0x14ec1d780310d26 0x2d4016801f0a7a 0x3400c80910022 0x660d3822c8023) (w 0x15a008c0270021 0x3200fc0110002 0x182c13840238046 0x152406885590a7a)) (q (w 0x3415a80090046 0x4aa013c0011086 0x6c371877f002e 0x340ab800110ca) (w 0x142c44880f6802f 0x14ac3af828d020a 0x6e000854901d2 0x15640a982570101)))))))) (q (q (q (q (q (q (q (w 0x3442ba801b0a7a 0x55c0f98017066e 0x7c013857b001a 0x9c42ac40178022) (w 0x34429e81a31006 0x152400b8115052e 0x7c006802702ae 0x5e00880011086)) (q (w 0x79200dc2970019 0x45400d833701a2 0x3400b8091010a 0xb4c0bb4017803e) (w 0x1eb42ac84370a92 0x18740d7826904ae 0x60c000802303e6 0x442b8839b0a7a))) (q (q (w 0x45200dc017003e 0x15c41cd853d0092 0x8e10c800d107a 0x4540d482710a91) (w 0x86400687b503c2 0x14ec2e780011086 0x68c11640278046 0x8c2e7853b004e)) (q (w 0x7c008801b0002 0x1874044401b802e 0x1f8c154835f0516 0x34048828100a2) (w 0x9e00080ac8047 0x5c01181150112 0x340488011003e 0x68c182400d8036)))) (q (q (q (w 0x42e7853b029a 0x3401b8010802f 0x1df4001400d8a3a 0x113c03f83a9001a) (w 0x6e02c87148023 0x7e006836b0005 0x8e41c827f0051 0x42014c2d10019)) (q (w 0x5f435a40118416 0x215c0238153005e 0xc092804506e6 0x34001828f001a) (w 0x158c046801a805b 0xb42bc82f70a92 0x158c01585788037 0xb61b5800c8057))) (q (q (w 0x120c14482870af5 0x23401585790ac6 0xbe0d583528057 0xae444802b0a91) (w 0x15e42b183c70ae9 0x5fc37140318a92 0x1e340c54033801a 0x15040494037829a)) (q (w 0x15640a982170706 0x934189404f85e2 0x17ac14284af0496 0x83c15883a50526) (w 0xb241508575041a 0x158c1368323064e 0x11fc25a879104ee 0x1c54224853f094e))))) (q (q (q (q (w 0xb402785590a92 0xc008801b0066 0xb42a44033801a 0x1ba411e8284805b) (w 0x20e4011820d041e 0x1214236847709b2 0x2340e3856300ca 0xfcc19a8175005a)) (q (w 0xc00d803306c6 0x1c6c19b4023801a 0x4400d80230362 0x6e05e83c88023) (w 0x1f7a008c20b0021 0x454259840306b2 0x8e006886b0dbe 0x3400580fb0229))) (q (q (w 0x554006845f0382 0xc00882190f7a 0xac2ac402d801a 0x1ef422e8023005a) (w 0x3400180110432 0x86400680030f6a 0x5341b7402b8022 0x1ed40e08368805b)) (q (w 0xce0aa800d06e6 0x15d41d48393089d 0x86401580330ae2 0xae00680030022) (w 0xcfc0c683f509bd 0x15e42b1857303ae 0x77c0e281170326 0x13e426182070412)))) (q (q (q (w 0x16e4183844f00fe 0xc0e085711112 0xce0158011001a 0x45c1a5833f0ae5) (w 0x113c03f82090fd6 0x13e426181150066 0x3400181c10ae2 0x440df80110056)) (q (w 0x442b840338056 0x15e0f38572809f 0x1f0c08b83b70696 0x3400181a70ef2) (w 0x12402780330056 0x86400680030066 0x1f9c15c40338022 0x13e04782988093))) (q (q (w 0x34001804704ea 0xcc00680030092 0x1660d5813e8067 0x1532019c03304a5) (w 0x1961bb808d072e 0xac00881bf0065 0x15e40db85728067 0x7c408b8575071e)) (q (w 0x113c03f82070412 0x70427c84c3022a 0x173c2b8800d0006 0x1a6008802b0066) (w 0x215c1a5811700ad 0x15c41788889080a 0x4401580330b9e 0x6da02bc0690226)))))) (q (q (q (q (q (w 0x15d41c685bf1092 0xca41de829d0926 0xac427c84c30ae6 0x75a040c5b90b76) (w 0xe3c10383cf038a 0x1fc040c0810af2 0x1a40af8057089e 0x173c00680030ae2)) (q (w 0x15e008802b0066 0x3400180cf04e9 0x75c0e2817a80d3 0x18c417383cf04ca) (w 0xbdc2bc80050806 0x44c2e7800d05e2 0x1fc0408570800b 0x1a40af8005089e))) (q (q (w 0x173c006800300ae 0x1601580110066 0xcc02bc5cf04a5 0x82c00880050056) (w 0x142c07a8558800b 0xf42ac40118af6 0xecc11385490752 0x3411c81af005e)) (q (w 0x892015c0050002 0x20cc11c811504ae 0x1400681531006 0xbc439488888067) (w 0x15ec25a8115001e 0x14fc0d481a3035a 0x14ac15b803d016e 0x15640e383a9044e)))) (q (q (q (w 0x8e400280010a92 0x1400680330aea 0x1ac033400f8056 0x3407387d506ca) (w 0x3e002800f0052 0x15642bd804d0d2d 0xae3d685490752 0x9f404b861d04d6)) (q (w 0x3411c82270002 0x1740154033800a 0x25c1138033022a 0x3411c800104fa) (w 0x188417d8621000a 0xcdc129402b800a 0xac002800f0002 0xae08e8348801f))) (q (q (w 0x1400680d9001d 0x1562007c00d0006 0x187411d83a90442 0xdbc0a280010472) (w 0xc0078219000a 0x3740c94033801a 0x187413581cf03c6 0xc0d781110226)) (q (w 0x5b41da403d801a 0xc0d7800100c2 0xf402c804d801a 0xc002800f0066) (w 0x22c0064033801a 0x174033803280bb 0x3400180050472 0x41d484fe8067))))) (q (q (q (q (w 0x152a02ec227000a 0x4da033c54f0726 0x111c23a822b028a 0x7840338697038e) (w 0x14000822700ba 0xce019800f0432 0x1760da81030451 0xc00282390065)) (q (w 0x3640064033801a 0x16e42ef819080d3 0x187411d857905ee 0x1eb417d80cb0f6a) (w 0x1400482190472 0x15a035c00d0006 0x3400182190f6a 0x3c034803300d6))) (q (q (w 0x812002c0050002 0x3e002812501b6 0x3aa019c005023d 0x152429585790426) (w 0x8ec025824e80af 0x78c23f818d050a 0x100434b83410a7e 0x354019854904ba)) (q (w 0x156402b828101de 0x340018113001e 0x3e00282270ac6 0x158c025c0570ab1) (w 0x7c230807b003e 0x28a007c005001e 0x1ee006806b81f6 0xbf403fc1db0015)))) (q (q (q (w 0x1ea41978047008a 0x140a4811503f2 0x8fc1e180348103 0x156404082270a56) (w 0x82041c00d0006 0x7e4197804500fe 0x3400180050043 0x14ac11f803480ff)) (q (w 0x6f402280b8806b 0x173c01680370f7e 0x156401a800d000a 0x208c048811500fe) (w 0xc002807b0106 0xcba01ac227001a 0x100412e835f0e9e 0xa0407783010dbe))) (q (q (w 0x4442ac805700f7 0x3c01a800d0006 0x12a02bc0050ac6 0x12e2b1800f006a) (w 0x660f080190371 0x1940dd823f0441 0xc030822d028a 0xdb42e74065801a)) (q (w 0x1940d3805b02e2 0x12c04881150032 0x3c01a846100ae 0x142b1800d0006) (w 0x340358002801f 0xafc1d680c8806b 0x35c0f582d70812 0x5a400e84210142))))))) (q (q (q (q (q (q (w 0x15c42bc88890aea 0x11fc25a84c909c2 0x20434585af0c12 0xc002801f006a) (w 0x23c137401d801a 0x12e00681650236 0xdc091804f0019 0x76c14c404f8b9e)) (q (w 0xdc0918005040e 0xc01bc04f0b9e 0x740258115001a 0x3400180350102) (w 0xa00ec563003e 0x454411800d0042 0xd600280710122 0x15d404c82d10021))) (q (q (w 0x24408a800d006a 0x1400f801d00e2 0x3401080368023 0x442b14021800a) (w 0x24403881150042 0xc00f801d1046 0x2a008c005001a 0x1174093835103a6)) (q (w 0x140cb80a502aa 0xbc0d581e2803b 0x45200fc115023a 0x860cb802d0056) (w 0x82015c0050756 0x4c02f4021800a 0x1e440ff83270542 0x2ec2f785e105de)))) (q (q (q (w 0x11fc24282cf061a 0x904144847b0506 0x1ff402c40138426 0xb63d481150356) (w 0x152c2a980670141 0x10841508040805f 0x12fc1778791064e 0x2224009871d0956)) (q (w 0x15241d485590af2 0x4400780c50ac6 0xcc14b801e8027 0x7c04e844e803f) (w 0x234002800d0006 0x7640c28862803f 0x3bc011825d065e 0x8e00281130502))) (q (q (w 0x8c08a8019089d 0x151404680050122 0x640f0844e8033 0xc2a2808d003e) (w 0xcc1594019801a 0x70a00fc0050122 0x10041a081e305a2 0xa0407780d504ba)) (q (w 0xc002801f0226 0x1b7c1aa4023801a 0x34139803f062a 0x9040cd4033800a) (w 0x158c2ba857b0ae6 0x8c08a80210066 0xfcc0068003003e 0x4400980190122))))) (q (q (q (q (w 0xa007c005001e 0x14048800d00f6 0xea4056844e8033 0x2440078019022a) (w 0x3400180110026 0x3e00683c1000a 0x740f1867500f1 0x44c00281af0c3a)) (q (w 0x72409a822e8023 0xd22009c00500a6 0x65c03c836f100e 0x442308337000a) (w 0x4006800305be 0x16ac17f4011801e 0x14ac2bc857b0d2e 0x2bc11380010a92))) (q (q (w 0xc11c8621022a 0x66008800f001a 0x84000833708c1 0x3400180110032) (w 0xc008805d001e 0x1e2008c00f001a 0xf403083b506ce 0xc00281af0c3a)) (q (w 0x660888001001a 0x1e0c16e80e50555 0x140e4826b026a 0x8e00682df0006) (w 0x1a5c29f84b50899 0x8c3d6846100ce 0x3416f82270032 0x3c03480110002)))) (q (q (q (w 0x13401686428033 0x4400680030472 0x4600c800f00d2 0x1a0c16180290a15) (w 0x1a41d488890aea 0x3c00082270022 0x34001801900ba 0x4c0e54011801e)) (q (w 0x6600280848027 0x37c34b823b01f9 0x454010802b03a2 0x89c23087ad0032) (w 0x7c00980690002 0x3c00880050122 0x32009c00d0006 0x7dc2ac4019864a))) (q (q (w 0x118400981af004e 0x1404880190002 0x3c034800d0006 0xc041af401f8022) (w 0x5c08a828100a2 0x40098461003e 0x44048801900d2 0x34001800f000a)) (q (w 0x4d418880868003 0x892007c00504c2 0x3c08a814b04ca 0x22242dc40118c42) (w 0xc0c43480a88027 0x18c1958119098e 0x1884123810d029e 0x4008801d01c6)))))) (q (q (q (q (q (w 0x5e0068003000a 0xb0416387910a91 0xc8c25a84a5002e 0x1eb402a835d1112) (w 0xc00080050022 0x12408a4011801a 0x3400186210022 0xcdc00940118002)) (q (w 0xee4088800f0f5a 0x3400180050002 0x5e08580a6801f 0x1400083b9066d) (w 0x31c00cc00d0006 0x34001800106ba 0x4601480550022 0x44000825f0469))) (q (q (w 0x760068003000a 0x7408a82630571 0x3400180010c42 0x98c11a40118022) (w 0x7e0028115003b 0x4401487930061 0x4006800306ba 0x5e02180168023)) (q (w 0x543aa800700ee 0x24400083750502 0x340018011000a 0x3040318016802b) (w 0x6f43d1880f0fde 0x11c03e83410802 0x540028091022a 0x4008800d0006)))) (q (q (q (w 0x140368074802f 0x25401282e28043 0x24408a814b0042 0x40068003000a) (w 0x11c00b86dd05a2 0x4001835d002a 0xa0200ac011001a 0x141ba801b0eaa)) (q (w 0x3400e8002802f 0x400a8017022a 0x4600280110122 0x60403780450181) (w 0x38c197839f0e82 0xcba00ac0050072 0x1415283330a82 0xa9c06040178296))) (q (q (w 0x114182817302de 0x5408a814b002e 0x6e00282ac802f 0x9ec03784150301) (w 0x2c03981a10c36 0xcbc0a98047044a 0x1140878015000a 0x105417e401d802e)) (q (w 0x77418f815b058a 0x1402280470016 0x3444180028043 0xb1c3c8802e8047) (w 0x12a41908575080e 0xefc00982fd0076 0x173c01181dd09fa 0x743da83c50042))))) (q (q (q (w 0x5400b801b008a 0x34001800500aa 0xa00dc0110002 0x5e000800d002e) (w 0x44002801b0122 0x38c12f83188037 0x7c00ec0050072 0xc00080110036)) (q (w 0x179c039401f801a 0xa010c32f008e 0xbf2011c00d0556 0x8c00381dd03da) (w 0x7c04880450042 0x4400d801d000a 0x1e00680030002 0xb9430e80ef001d))) (q (q (w 0x34001800504ae 0x3e00380690002 0x24431080190025 0xc401800f022a) (w 0x1eb40348005001a 0x3e00080070012 0x3c008c68d0019 0x2aa007c001000e)) (q (w 0x18c09e818104ce 0x1d0430c87ef00de 0x2c0d082fd065e 0x5404881a9008e) (w 0x140078045002e 0x400380110012 0xd0006 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h45 h59 h61 h64 h92 h99 h101 h103 h104 h119
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u111 := (R (R (R u103 (R (R Z2005 u99 99) u101 101) 103) u104 104) u119 119)
  have u71 := (R (R (R u103 (R (R Z2007 u99 99) u101 101) 103) u104 104) u119 119)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u95 := (R u127 (R u111 Z3262 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u7 := (R u71 Z300 71)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have u15 := (R (R (R Z3971 u45 45) u79 79) u109 109)
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u43 := (R (R (R Z4114 u45 45) u107 107) u109 109)
  have u48 := (R (R (R Z4124 u45 45) u109 109) u112 112)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1367 u31 31) u59 59),(R (R (R Z3119 u92 92) u123 123) u128 128),(R u1 Z9 1)⟩,⟨(R u15 Z518 15),(R (R Z1628 u31 31) u64 64),Z3615,(R u15 Z518 15)⟩,⟨Z814,Z2269,Z3895,Z814⟩,⟨(R (R Z1155 u7 7) u31 31),Z2787,Z4156,(R (R Z1155 u7 7) u31 31)⟩⟩,⟨⟨Z184,Z1447,Z3317,Z184⟩,⟨Z596,(R u34 Z1800 34),Z3703,Z596⟩,⟨Z952,(R u48 Z2446 48),Z3936,Z952⟩,⟨Z1202,Z2865,Z1202,Z1202⟩⟩,⟨⟨(R u103 (R u71 Z333 71) 103),Z1504,Z3437,(R u103 (R u71 Z333 71) 103)⟩,⟨(R (R Z666 u79 79) u109 109),(R u48 Z2029 48),Z3765,(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1009 82),Z2624,Z4029,(R u82 Z1009 82)⟩,⟨Z1231,(R (R Z2935 u59 59) u61 61),Z1231,Z1231⟩⟩,⟨⟨(R u1 Z426 1),Z1533,Z3540,(R u1 Z426 1)⟩,⟨(R (R (R u15 (R Z748 u7 7) 15) u31 31) u47 47),(R u98 Z2154 98),Z3858,(R (R (R u15 (R Z748 u7 7) 15) u31 31) u47 47)⟩,⟨(R u18 Z1077 18),(R Z2697 u114 114),Z4064,(R u18 Z1077 18)⟩,⟨(R Z1286 u81 81),Z3001,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z3196,(R u65 Z28 65)⟩,⟨(R u15 Z529 15),Z1646,Z3620,(R u15 Z529 15)⟩,⟨(R (R Z825 u79 79) u112 112),(R u48 Z2341 48),Z3903,(R (R Z825 u79 79) u112 112)⟩,⟨(R u71 Z1167 71),Z2795,Z4160,(R u71 Z1167 71)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1471 u31 31) u61 61),Z3328,(R u1 Z211 1)⟩,⟨(R Z614 u92 92),(R u98 Z1839 98),Z3722,(R Z614 u92 92)⟩,⟨Z963,Z2499,Z3946,Z963⟩,⟨Z1213,(R Z2881 u64 64),Z1213,Z1213⟩⟩,⟨⟨(R (R u71 Z347 71) u79 79),Z1513,Z3463,(R (R u71 Z347 71) u79 79)⟩,⟨Z681,(R u43 Z2067 43),Z3826,Z681⟩,⟨(R Z1046 u17 17),(R (R (R Z2646 u99 99) u119 119) u123 123),(R (R Z4040 u45 45) u109 109),(R Z1046 u17 17)⟩,⟨(R Z1259 u17 17),(R (R Z2960 u123 123) u125 125),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨(R u65 Z446 65),Z1538,Z3572,(R u65 Z446 65)⟩,⟨(R u15 Z778 15),(R u43 Z2174 43),Z3866,(R u15 Z778 15)⟩,⟨(R u82 Z1107 82),(R (R (R Z2747 u101 101) u119 119) u125 125),Z4075,(R u82 Z1107 82)⟩,⟨(R u18 Z1299 18),Z3010,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1400,(R (R Z3201 u61 61) u64 64),(R u1 Z103 1)⟩,⟨Z546,(R (R (R Z1657 u92 92) u95 95) u128 128),Z3637,Z546⟩,⟨(R u82 Z907 82),(R u48 Z2345 48),Z3914,(R u82 Z907 82)⟩,⟨Z1187,(R u63 Z2808 63),Z4164,Z1187⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1490,Z3339,(R u71 (R u65 Z232 65) 71)⟩,⟨Z618,(R u34 Z1916 34),Z3747,Z618⟩,⟨Z970,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3957,Z970⟩,⟨Z1222,(R (R (R Z2906 u104 104) u119 119) u128 128),Z1222,Z1222⟩⟩,⟨⟨(R Z378 u7 7),Z1519,Z3488,(R Z378 u7 7)⟩,⟨Z713,(R u34 Z2122 34),Z3832,Z713⟩,⟨Z1063,Z2679,Z4047,Z1063⟩,⟨Z1267,Z2966,Z1267,Z1267⟩⟩,⟨⟨(R u65 Z452 65),Z1542,Z3582,(R u65 Z452 65)⟩,⟨(R u15 Z783 15),Z2223,Z3875,(R u15 Z783 15)⟩,⟨(R u82 Z1115 82),Z2753,(R (R Z4127 u45 45) u109 109),(R u82 Z1115 82)⟩,⟨(R u82 Z1323 82),(R Z3017 u114 114),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1412,(R (R Z3225 u125 125) u128 128),(R u65 Z128 65)⟩,⟨Z587,(R u98 Z1739 98),Z3644,Z587⟩,⟨Z935,(R (R Z2376 u109 109) u112 112),Z3923,Z935⟩,⟨Z1196,(R u63 Z2821 63),Z1196,Z1196⟩⟩,⟨⟨Z288,(R (R Z1499 u95 95) u125 125),Z3397,Z288⟩,⟨(R u15 Z630 15),(R u98 Z1950 98),Z3760,(R u15 Z630 15)⟩,⟨(R u18 Z985 18),Z2600,Z4017,(R u18 Z985 18)⟩,⟨Z1226,Z2912,Z1226,Z1226⟩⟩,⟨⟨(R u1 Z415 1),Z1528,Z3495,(R u1 Z415 1)⟩,⟨Z721,(R u34 Z2135 34),Z3840,Z721⟩,⟨(R Z1070 u81 81),Z2690,(R (R Z4055 u45 45) u109 109),(R Z1070 u81 81)⟩,⟨Z1274,Z2992,Z1274,Z1274⟩⟩,⟨⟨Z497,Z1551,Z3596,Z497⟩,⟨(R u48 (R u15 Z787 15) 48),(R u48 (R u43 Z2230 43) 48),Z3883,(R u48 (R u15 Z787 15) 48)⟩,⟨Z1136,Z2773,(R (R Z4131 u45 45) u109 109),Z1136⟩,⟨Z1341,(R (R Z3092 u59 59) u64 64),Z1341,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1381,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u43 (R u15 Z519 15) 43),(R (R Z1629 u31 31) u64 64),Z3616,(R u43 (R u15 Z519 15) 43)⟩,⟨Z815,(R (R Z2270 u107 107) u112 112),Z3896,Z815⟩,⟨Z1156,Z2788,Z4157,Z1156⟩⟩,⟨⟨Z185,Z1453,Z3318,Z185⟩,⟨Z598,(R u34 Z1811 34),Z3706,Z598⟩,⟨Z960,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3938,Z960⟩,⟨Z1210,Z2866,Z1210,Z1210⟩⟩,⟨⟨(R u103 (R u71 Z336 71) 103),Z1509,Z3439,(R u103 (R u71 Z336 71) 103)⟩,⟨(R (R Z670 u79 79) u109 109),(R u48 Z2031 48),Z3787,(R (R Z670 u79 79) u109 109)⟩,⟨(R Z1021 u92 92),(R (R (R Z2641 u99 99) u119 119) u123 123),Z4030,(R Z1021 u92 92)⟩,⟨Z1234,(R (R Z2938 u59 59) u61 61),Z1234,Z1234⟩⟩,⟨⟨(R u65 Z437 65),Z1534,Z3542,(R u65 Z437 65)⟩,⟨(R (R (R u15 (R Z749 u7 7) 15) u31 31) u47 47),(R u98 Z2157 98),Z3860,(R (R (R u15 (R Z749 u7 7) 15) u31 31) u47 47)⟩,⟨(R u18 Z1089 18),Z2700,(R (R Z4069 u45 45) u109 109),(R u18 Z1089 18)⟩,⟨Z1288,Z3003,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1393 u95 95) u123 123),(R (R Z3198 u61 61) u64 64),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u43 (R u15 Z530 15) 43),(R (R (R Z1654 u92 92) u95 95) u128 128),Z3632,(R u43 (R u15 Z530 15) 43)⟩,⟨(R (R Z827 u79 79) u112 112),(R u48 Z2342 48),(R (R Z3908 u45 45) u109 109),(R (R Z827 u79 79) u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2799,Z4161,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1473 u31 31) u61 61),Z3333,(R u65 Z225 65)⟩,⟨(R Z615 u92 92),(R u98 Z1840 98),Z3724,(R Z615 u92 92)⟩,⟨(R Z964 u81 81),(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z3951 u45 45) u109 109),(R Z964 u81 81)⟩,⟨Z1215,(R Z2883 u64 64),Z1215,Z1215⟩⟩,⟨⟨Z353,Z1514,Z3464,Z353⟩,⟨Z698,(R (R Z2089 u33 33) u45 45),Z3829,Z698⟩,⟨Z1051,Z2647,Z4044,Z1051⟩,⟨Z1262,(R (R Z2961 u123 123) u125 125),Z1262,Z1262⟩⟩,⟨⟨(R u65 Z447 65),Z1539,Z3575,(R u65 Z447 65)⟩,⟨(R u15 Z780 15),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3868,(R u15 Z780 15)⟩,⟨(R u82 Z1108 82),(R (R Z2748 u119 119) u125 125),Z4076,(R u82 Z1108 82)⟩,⟨(R u18 Z1303 18),(R Z3013 u114 114),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1401,Z3220,(R u1 Z104 1)⟩,⟨(R (R Z560 u79 79) u107 107),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3639,(R (R Z560 u79 79) u107 107)⟩,⟨(R u82 Z910 82),(R Z2354 u45 45),Z3916,(R u82 Z910 82)⟩,⟨Z1190,(R u63 Z2811 63),Z4167,Z1190⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1495 u95 95) u125 125),Z3341,(R u65 Z237 65)⟩,⟨(R u15 Z619 15),(R u34 Z1917 34),Z3756,(R u15 Z619 15)⟩,⟨(R u18 Z972 18),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3958,(R u18 Z972 18)⟩,⟨Z1223,(R (R Z2907 u119 119) u128 128),Z1223,Z1223⟩⟩,⟨⟨(R u71 Z387 71),Z1520,Z3489,(R u71 Z387 71)⟩,⟨Z718,(R u34 Z2125 34),Z3833,Z718⟩,⟨Z1064,Z2680,Z4048,Z1064⟩,⟨Z1268,(R Z2989 u50 50),Z1268,Z1268⟩⟩,⟨⟨(R Z484 u2 2),Z1545,Z3585,(R Z484 u2 2)⟩,⟨(R u48 (R u15 Z784 15) 48),(R u48 (R u43 Z2224 43) 48),Z3880,(R u48 (R u15 Z784 15) 48)⟩,⟨(R u82 Z1120 82),Z2755,(R (R Z4128 u45 45) u109 109),(R u82 Z1120 82)⟩,⟨(R u82 Z1332 82),Z3071,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨Z146,Z1413,(R (R Z3226 u125 125) u128 128),Z146⟩,⟨Z588,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3690,Z588⟩,⟨Z948,(R (R Z2377 u109 109) u112 112),Z3925,Z948⟩,⟨Z1197,(R u63 Z2824 63),Z1197,Z1197⟩⟩,⟨⟨(R Z296 u66 66),Z1500,Z3412,(R Z296 u66 66)⟩,⟨(R u15 Z632 15),(R u48 Z2025 48),Z3762,(R u15 Z632 15)⟩,⟨(R u82 Z997 82),Z2613,Z4019,(R u82 Z997 82)⟩,⟨Z1227,Z2922,Z1227,Z1227⟩⟩,⟨⟨(R u1 Z421 1),Z1529,Z3496,(R u1 Z421 1)⟩,⟨Z722,(R u98 Z2145 98),Z3848,Z722⟩,⟨(R Z1072 u81 81),Z2691,Z4059,(R Z1072 u81 81)⟩,⟨Z1277,Z2994,Z1277,Z1277⟩⟩,⟨⟨Z498,Z1552,Z3602,Z498⟩,⟨Z791,(R u43 Z2233 43),Z3884,Z791⟩,⟨(R (R Z1150 u7 7) u31 31),Z2781,(R (R Z4132 u45 45) u109 109),(R (R Z1150 u7 7) u31 31)⟩,⟨Z1349,(R (R Z3094 u59 59) u64 64),Z1349,Z1349⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z3122 u92 92) u123 123) u128 128),(R u65 Z24 65)⟩,⟨(R u43 Z522 43),(R (R Z1630 u31 31) u64 64),Z3618,(R u43 Z522 43)⟩,⟨Z817,(R (R Z2271 u107 107) u112 112),Z3900,Z817⟩,⟨(R u71 Z1158 71),Z2789,Z4158,(R u71 Z1158 71)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1469 u31 31) u61 61),Z3319,(R Z190 u66 66)⟩,⟨Z604,(R u34 Z1812 34),Z3716,Z604⟩,⟨Z961,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3944,Z961⟩,⟨Z1211,Z2869,Z1211,Z1211⟩⟩,⟨⟨(R u103 (R u71 Z342 71) 103),Z1510,Z3460,(R u103 (R u71 Z342 71) 103)⟩,⟨Z671,(R Z2034 u39 39),Z3789,Z671⟩,⟨Z1023,(R (R Z2642 u119 119) u123 123),Z4034,Z1023⟩,⟨Z1235,Z2947,Z1235,Z1235⟩⟩,⟨⟨(R u65 Z440 65),Z1535,Z3543,(R u65 Z440 65)⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R u98 Z2158 98),Z3861,(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47)⟩,⟨(R u18 Z1093 18),Z2701,Z4073,(R u18 Z1093 18)⟩,⟨(R u18 Z1290 18),Z3004,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1395,(R (R Z3199 u61 61) u64 64),(R u1 Z91 1)⟩,⟨(R u43 (R u15 Z531 15) 43),(R (R (R Z1655 u92 92) u95 95) u128 128),Z3633,(R u43 (R u15 Z531 15) 43)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u48 Z2343 48),Z3912,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1182,(R Z2802 u114 114),Z4162,Z1182⟩⟩,⟨⟨(R u65 Z226 65),Z1478,Z3335,(R u65 Z226 65)⟩,⟨(R Z616 u92 92),(R u98 Z1841 98),Z3745,(R Z616 u92 92)⟩,⟨(R Z966 u81 81),Z2525,Z3955,(R Z966 u81 81)⟩,⟨Z1216,(R Z2884 u64 64),Z1216,Z1216⟩⟩,⟨⟨(R Z374 u7 7),Z1515,Z3465,(R Z374 u7 7)⟩,⟨Z700,Z2100,Z3830,Z700⟩,⟨Z1053,Z2652,Z4045,Z1053⟩,⟨Z1264,(R (R Z2964 u123 123) u125 125),Z1264,Z1264⟩⟩,⟨⟨(R u65 Z449 65),Z1540,Z3578,(R u65 Z449 65)⟩,⟨(R u48 (R u15 Z781 15) 48),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3873,(R u48 (R u15 Z781 15) 48)⟩,⟨(R u82 Z1109 82),(R (R (R Z2750 u101 101) u119 119) u125 125),Z4077,(R u82 Z1109 82)⟩,⟨(R u82 Z1319 82),(R Z3015 u114 114),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1404,Z3221,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 Z1735 98),Z3641,(R (R Z564 u79 79) u107 107)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2374,Z3917,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1191,(R u63 Z2815 63),Z1191,Z1191⟩⟩,⟨⟨Z282,(R (R Z1496 u95 95) u125 125),Z3352,Z282⟩,⟨(R u15 Z620 15),(R u34 Z1923 34),Z3758,(R u15 Z620 15)⟩,⟨(R u18 Z981 18),Z2594,Z3959,(R u18 Z981 18)⟩,⟨Z1224,(R (R (R Z2909 u104 104) u119 119) u128 128),Z1224,Z1224⟩⟩,⟨⟨(R Z405 u104 104),Z1525,Z3491,(R Z405 u104 104)⟩,⟨Z719,(R u34 Z2126 34),Z3835,Z719⟩,⟨Z1065,Z2681,Z4049,Z1065⟩,⟨Z1271,(R Z2990 u50 50),Z1271,Z1271⟩⟩,⟨⟨Z486,Z1546,Z3591,Z486⟩,⟨(R u15 Z785 15),(R u48 (R u43 Z2228 43) 48),Z3881,(R u15 Z785 15)⟩,⟨Z1129,Z2767,(R (R Z4129 u45 45) u109 109),Z1129⟩,⟨(R u82 Z1334 82),Z3086,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨Z159,Z1418,(R (R Z3227 u125 125) u128 128),Z159⟩,⟨Z590,(R u43 Z1754 43),Z3691,Z590⟩,⟨Z950,(R (R Z2378 u109 109) u112 112),(R (R Z3930 u45 45) u109 109),Z950⟩,⟨Z1199,Z2859,Z1199,Z1199⟩⟩,⟨⟨(R u71 Z329 71),Z1502,Z3420,(R u71 Z329 71)⟩,⟨Z650,(R u48 Z2026 48),Z3763,Z650⟩,⟨(R u82 Z999 82),(R Z2615 u59 59),(R (R Z4024 u45 45) u109 109),(R u82 Z999 82)⟩,⟨Z1228,(R (R Z2933 u59 59) u61 61),Z1228,Z1228⟩⟩,⟨⟨(R u1 Z423 1),Z1530,Z3521,(R u1 Z423 1)⟩,⟨Z723,(R u98 Z2148 98),Z3849,Z723⟩,⟨(R Z1074 u81 81),Z2693,Z4060,(R Z1074 u81 81)⟩,⟨Z1280,Z2995,Z1280,Z1280⟩⟩,⟨⟨(R Z510 u66 66),Z1606,Z3613,(R Z510 u66 66)⟩,⟨(R u48 Z793 48),(R u48 Z2242 48),Z3885,(R u48 Z793 48)⟩,⟨(R (R Z1153 u7 7) u31 31),Z2782,Z4153,(R (R Z1153 u7 7) u31 31)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z3096 u59 59) u64 64),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1390 u92 92) u95 95) u123 123),Z3177,(R u65 Z25 65)⟩,⟨(R u43 (R u15 Z525 15) 43),(R (R Z1631 u31 31) u64 64),Z3619,(R u43 (R u15 Z525 15) 43)⟩,⟨Z820,Z2329,Z3901,Z820⟩,⟨(R u71 Z1161 71),Z2794,Z4159,(R u71 Z1161 71)⟩⟩,⟨⟨Z194,(R (R Z1470 u31 31) u61 61),Z3327,Z194⟩,⟨(R Z612 u92 92),(R u34 Z1814 34),Z3719,(R Z612 u92 92)⟩,⟨Z962,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3945,Z962⟩,⟨Z1212,Z2878,Z1212,Z1212⟩⟩,⟨⟨(R u103 (R u71 Z345 71) 103),Z1512,Z3462,(R u103 (R u71 Z345 71) 103)⟩,⟨Z679,Z2064,Z3823,Z679⟩,⟨Z1038,(R (R (R Z2645 u99 99) u119 119) u123 123),Z4035,Z1038⟩,⟨Z1248,(R (R Z2959 u123 123) u125 125),Z1248,Z1248⟩⟩,⟨⟨(R u65 Z443 65),Z1536,Z3553,(R u65 Z443 65)⟩,⟨Z777,(R u98 Z2160 98),Z3864,Z777⟩,⟨(R u82 Z1103 82),Z2733,Z4074,(R u82 Z1103 82)⟩,⟨(R u18 Z1296 18),Z3007,(R u18 Z1296 18),(R u18 Z1296 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1399,(R (R Z3200 u61 61) u64 64),(R u1 Z92 1)⟩,⟨Z541,(R (R Z1656 u95 95) u128 128),Z3635,Z541⟩,⟨(R u82 Z906 82),(R u48 Z2344 48),Z3913,(R u82 Z906 82)⟩,⟨Z1184,(R Z2804 u114 114),Z4163,Z1184⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1479,Z3337,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z617 u92 92),Z1905,Z3746,(R Z617 u92 92)⟩,⟨(R Z967 u81 81),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3956,(R Z967 u81 81)⟩,⟨Z1217,Z2898,Z1217,Z1217⟩⟩,⟨⟨(R Z377 u7 7),Z1516,Z3467,(R Z377 u7 7)⟩,⟨Z701,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3831,Z701⟩,⟨Z1058,Z2678,Z4046,Z1058⟩,⟨Z1265,Z2965,Z1265,Z1265⟩⟩,⟨⟨(R u65 Z450 65),Z1541,Z3579,(R u65 Z450 65)⟩,⟨(R u15 Z782 15),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3874,(R u15 Z782 15)⟩,⟨(R u82 Z1113 82),(R (R (R Z2752 u101 101) u119 119) u125 125),Z4078,(R u82 Z1113 82)⟩,⟨(R u82 Z1322 82),(R Z3016 u114 114),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1407,(R (R Z3224 u125 125) u128 128),(R u71 (R u65 Z126 65) 71)⟩,⟨Z565,(R u98 Z1736 98),Z3642,Z565⟩,⟨Z917,Z2375,Z3918,Z917⟩,⟨Z1192,(R u63 Z2817 63),Z1192,Z1192⟩⟩,⟨⟨Z287,(R (R Z1497 u95 95) u125 125),Z3395,Z287⟩,⟨(R u15 Z621 15),(R u98 Z1948 98),Z3759,(R u15 Z621 15)⟩,⟨(R u18 Z984 18),Z2595,Z3960,(R u18 Z984 18)⟩,⟨Z1225,(R (R (R Z2910 u104 104) u119 119) u128 128),Z1225,Z1225⟩⟩,⟨⟨(R u1 Z411 1),Z1527,Z3493,(R u1 Z411 1)⟩,⟨Z720,(R u34 Z2134 34),Z3837,Z720⟩,⟨Z1069,Z2682,Z4050,Z1069⟩,⟨Z1273,(R Z2991 u50 50),Z1273,Z1273⟩⟩,⟨⟨Z488,Z1548,Z3595,Z488⟩,⟨(R u48 (R u15 Z786 15) 48),(R u48 (R u43 Z2229 43) 48),Z3882,(R u48 (R u15 Z786 15) 48)⟩,⟨Z1133,Z2768,(R (R Z4130 u45 45) u109 109),Z1133⟩,⟨(R Z1337 u92 92),Z3087,(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z1420,(R (R u63 (R (R (R (R Z3247 u31 31) u47 47) u59 59) u61 61) 63) u64 64),(R Z165 u2 2)⟩,⟨Z595,(R (R Z1769 u33 33) u39 39),Z3697,Z595⟩,⟨Z951,(R (R Z2379 u109 109) u112 112),Z3934,Z951⟩,⟨Z1200,Z2863,Z1200,Z1200⟩⟩,⟨⟨(R u103 (R u71 Z330 71) 103),Z1503,Z3434,(R u103 (R u71 Z330 71) 103)⟩,⟨Z652,(R u48 Z2028 48),Z3764,Z652⟩,⟨(R u82 Z1000 82),(R Z2616 u59 59),Z4028,(R u82 Z1000 82)⟩,⟨Z1229,(R (R Z2934 u59 59) u61 61),Z1229,Z1229⟩⟩,⟨⟨(R u1 Z424 1),Z1532,Z3536,(R u1 Z424 1)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z2151 98),Z3854,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1076,(R Z2696 u114 114),Z4061,Z1076⟩,⟨(R Z1285 u81 81),Z2998,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z512,Z1617,Z3614,Z512⟩,⟨(R u48 Z796 48),Z2265,Z3886,(R u48 Z796 48)⟩,⟨(R (R Z1154 u7 7) u31 31),Z2783,Z4154,(R (R Z1154 u7 7) u31 31)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z3118 u123 123) u128 128),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
