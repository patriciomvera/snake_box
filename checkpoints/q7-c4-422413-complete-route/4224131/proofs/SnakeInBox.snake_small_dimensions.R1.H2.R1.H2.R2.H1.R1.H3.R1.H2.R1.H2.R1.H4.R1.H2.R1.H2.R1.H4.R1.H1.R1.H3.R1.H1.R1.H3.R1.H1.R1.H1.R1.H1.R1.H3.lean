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
private def s1640691 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 102816283967642) (lf 3162467) (lf 9518817198302440800262)) (node (lf 119307817394327) (lf 14832836821) (lf 1597603) (lf 119307817394327)) (node (lf 1876141) (lf 1630361895557480490) (lf 1876064) (lf 1876141)) (node (lf 106114751783085) (lf 139104597409980) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 40133852274697) (lf 139101174472877) (lf 3539315) (lf 40133852274697)) (node (lf 88521223397525) (lf 1558296054712647706) (lf 105565330604086) (lf 88521223397525)) (node (lf 8486322021408760414342) (lf 8855504637150434525356) (lf 131957099724906) (lf 8486322021408760414342)) (node (lf 63225610018867) (lf 3350935) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 95667176423558) (lf 680003) (lf 10200793112) (lf 95667176423558)) (node (lf 53328528793629) (lf 8634112179769926238370) (lf 13087801408) (lf 53328528793629)) (node (lf 58827026554891) (lf 134156727894226) (lf 58827026554891) (lf 58827026554891)) (node (lf 8929061901273685835922) (lf 3326245) (lf 8929061901273685835922) (lf 8929061901273685835922))) (node (node (lf 99516339626131) (lf 15638012041) (lf 131951865233436) (lf 99516339626131)) (node (lf 106113677861009) (lf 127558852821158) (lf 15704342595) (lf 106113677861009)) (node (lf 15906349229) (lf 9298276040563618513076) (lf 15906349229) (lf 15906349229)) (node (lf 12282380454) (lf 3522875) (lf 12282380454) (lf 12282380454)))) (node (node (node (lf 1597575) (lf 33539064504349) (lf 3211625) (lf 1597575)) (node (lf 972861642219094152) (lf 16443416725) (lf 15704809578) (lf 972861642219094152)) (node (lf 30239724216359) (lf 15772434602) (lf 16241279072) (lf 30239724216359)) (node (lf 132503030849681) (lf 1024121) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 1138699) (lf 7084401006900703232156) (lf 3187075) (lf 1138699)) (node (lf 8117414157133615939732) (lf 53332555816989) (lf 15369420854) (lf 8117414157133615939732)) (node (lf 7046897705) (lf 16175169768) (lf 136355548954736) (lf 7046897705)) (node (lf 102816619602099) (lf 3547567) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 5570224147) (lf 11953940565911115726914) (lf 10201284632) (lf 5570224147)) (node (lf 35736342749201) (lf 860261) (lf 12885729344) (lf 35736342749201)) (node (lf 129205167055019) (lf 2007157) (lf 129205167055019) (lf 129205167055019)) (node (lf 7852204085) (lf 3506479) (lf 7852204085) (lf 7852204085))) (node (node (lf 30238650343447) (lf 15906611405) (lf 12885426206) (lf 30238650343447)) (node (lf 811043) (lf 108807751488355205353373736) (lf 16644595832) (lf 811043)) (node (lf 166029477404714) (lf 8121131065) (lf 166029477404714) (lf 166029477404714)) (node (lf 31339772715033) (lf 3293509) (lf 31339772715033) (lf 31339772715033)))) (node (node (node (lf 1335443) (lf 106115557187741) (lf 3457387) (lf 1335443)) (node (lf 32437673631771) (lf 66526963769431) (lf 16912769148) (lf 32437673631771)) (node (lf 56628540137479) (lf 132507057873101) (lf 16108003440) (lf 56628540137479)) (node (lf 106114751733905) (lf 991345) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 11476885643) (lf 11806208974138999439392) (lf 85771570872336) (lf 11476885643)) (node (lf 1288047087694594070) (lf 139103053652125) (lf 105565599039546) (lf 1288047087694594070)) (node (lf 15637815465) (lf 1990771) (lf 138555109113976) (lf 15637815465)) (node (lf 102816619585683) (lf 3408159) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 12013707411) (lf 1745101) (lf 136349643374616) (lf 12013707411)) (node (lf 35736342732817) (lf 1908965) (lf 131954281152576) (lf 35736342732817)) (node (lf 8633913990596238000266) (lf 136905641320661) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1098981675319574676) (lf 3473719) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 100615582834835) (lf 63228026216531) (lf 16107044894) (lf 100615582834835)) (node (lf 1859747) (lf 136904835915977) (lf 16107044950) (lf 1859747)) (node (lf 11879702699) (lf 16712106216) (lf 11879702699) (lf 11879702699)) (node (lf 1414163272303001642) (lf 3490135) (lf 1414163272303001642) (lf 1414163272303001642)))) (node (node (node (lf 4764917767) (lf 139100906021021) (lf 3391859) (lf 4764917767)) (node (lf 102814874558611) (lf 136903762026649) (lf 15369355310) (lf 102814874558611)) (node (lf 127005875314855) (lf 139104396091597) (lf 16913309820) (lf 127005875314855)) (node (lf 7084346957107568115856) (lf 925761) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 918828891648401546) (lf 106115489988768) (lf 9664462864) (lf 918828891648401546)) (node (lf 1318945) (lf 1859683) (lf 131953878499386) (lf 1318945)) (node (lf 58827026571307) (lf 1666395090623021106) (lf 58827026571307) (lf 58827026571307)) (node (lf 6863008549520194945170) (lf 3522847) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 14161240211) (lf 56630687899719) (lf 105563585773596) (lf 14161240211)) (node (lf 53330676293649) (lf 1612345848116297766) (lf 786499) (lf 53330676293649)) (node (lf 12684992683) (lf 139104933028021) (lf 12684992683) (lf 12684992683)) (node (lf 1396146674501828630) (lf 3391803) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 1253401) (lf 7852433491) (lf 12215148598) (lf 1253401)) (node (lf 1417385) (lf 136904835670185) (lf 16107044954) (lf 1417385)) (node (lf 26941189365777) (lf 2072701) (lf 26941189365777) (lf 26941189365777)) (node (lf 103916399648939) (lf 3490139) (lf 103916399648939) (lf 103916399648939))))) (node (node (node (node (lf 1138823) (lf 1548349) (lf 3424615) (lf 1138823)) (node (lf 119307817394325) (lf 16443449557) (lf 786467) (lf 119307817394325)) (node (lf 1876149) (lf 15839617250) (lf 15435874400) (lf 1876149)) (node (lf 132503030849709) (lf 139104597278908) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 92919001391241) (lf 139101174472861) (lf 3309941) (lf 92919001391241)) (node (lf 121506840682651) (lf 1558296054712582170) (lf 13087719478) (lf 121506840682651)) (node (lf 1384489) (lf 9298240007367613317292) (lf 136355146301546) (lf 1384489)) (node (lf 32439284424723) (lf 3449251) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 1187857) (lf 811075) (lf 100065759117336) (lf 1187857)) (node (lf 18144022437905) (lf 8929260084949279064226) (lf 12885606464) (lf 18144022437905)) (node (lf 58827831861259) (lf 134156727894194) (lf 58827831861259) (lf 58827831861259)) (node (lf 1482805) (lf 3408175) (lf 1482805) (lf 1482805))) (node (node (lf 99516339658901) (lf 58829979607051) (lf 136349911810076) (lf 99516339658901)) (node (lf 88521156264080) (lf 15571148966) (lf 15705071722) (lf 88521156264080)) (node (lf 15906218125) (lf 9150688575524852891828) (lf 15906218125) (lf 15906218125)) (node (lf 12282380438) (lf 3522881) (lf 12282380438) (lf 12282380438)))) (node (node (node (lf 1204363) (lf 68723570860061) (lf 3309929) (lf 1204363)) (node (lf 972865490711134344) (lf 1540279456911474710) (lf 16107462768) (lf 972865490711134344)) (node (lf 30239724199943) (lf 1941613) (lf 16643981408) (lf 30239724199943)) (node (lf 106114751766673) (lf 1024113) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 9814001136677395988491) (lf 9298023808194401697948) (lf 3219847) (lf 9814001136677395988491)) (node (lf 8117414157133615939724) (lf 68725718605853) (lf 131953610063926) (lf 8117414157133615939724)) (node (lf 11879653543) (lf 132506990739632) (lf 138554572243056) (lf 11879653543)) (node (lf 100617462112403) (lf 3457291) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 5570453523) (lf 1679555) (lf 10201333784) (lf 5570453523)) (node (lf 53328528793617) (lf 893029) (lf 15369502784) (lf 53328528793617)) (node (lf 129205167022219) (lf 68727597867123) (lf 129205167022219) (lf 129205167022219)) (node (lf 12685058227) (lf 3522863) (lf 12685058227) (lf 12685058227))) (node (node (lf 47830836387863) (lf 15906480269) (lf 704542) (lf 47830836387863)) (node (lf 1368227) (lf 136905372803303) (lf 16912449603) (lf 1368227)) (node (lf 166029477404710) (lf 8121032761) (lf 166029477404710) (lf 166029477404710)) (node (lf 66524279136281) (lf 3162439) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 1597587) (lf 139101174472891) (lf 3539307) (lf 1597587)) (node (lf 50029859676187) (lf 53332287348761) (lf 105564793733166) (lf 50029859676187)) (node (lf 100617059377319) (lf 132507057873069) (lf 16242221170) (lf 100617059377319)) (node (lf 132504104607913) (lf 991329) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 15944059559947) (lf 106115557105825) (lf 9663922192) (lf 15944059559947)) (node (lf 157232310509594) (lf 121510263619740) (lf 13087752250) (lf 157232310509594)) (node (lf 15637749897) (lf 1666395641519816786) (lf 15637749897) (lf 15637749897)) (node (lf 133603213631667) (lf 3440927) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 10403111059) (lf 1876173) (lf 138548666662936) (lf 10403111059)) (node (lf 53328528777233) (lf 1941733) (lf 133053792796736) (lf 53328528777233)) (node (lf 1417261) (lf 136905641320629) (lf 1417261) (lf 1417261)) (node (lf 1499191) (lf 3506487) (lf 1499191) (lf 1499191))) (node (node (lf 100615582834823) (lf 50033618214931) (lf 16643981342) (lf 100615582834823)) (node (lf 10773348927599370633250) (lf 136904835915945) (lf 16643981398) (lf 10773348927599370633250)) (node (lf 11879702695) (lf 16712106200) (lf 11879702695) (lf 11879702695)) (node (lf 1414163272303001626) (lf 3539287) (lf 1414163272303001626) (lf 1414163272303001626)))) (node (node (node (lf 1237127) (lf 106115557138589) (lf 3424627) (lf 1237127)) (node (lf 85772310036618) (lf 136903761928345) (lf 131953073193006) (lf 85772310036618)) (node (lf 100617059360903) (lf 139104396091565) (lf 131956831289446) (lf 100617059360903)) (node (lf 8855234388183685070992) (lf 794689) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 1433745) (lf 12953452704) (lf 136349106503696) (lf 1433745)) (node (lf 18144022470681) (lf 63229100089443) (lf 136351925076026) (lf 18144022470681)) (node (lf 58827831877675) (lf 134706483716307) (lf 58827831877675) (lf 58827831877675)) (node (lf 8929061901273753084066) (lf 3178789) (lf 8929061901273753084066) (lf 8929061901273753084066))) (node (node (lf 14161436819) (lf 12027736542807803314182) (lf 10469720092) (lf 14161436819)) (node (lf 88521223381137) (lf 1612345298024710182) (lf 1597536) (lf 88521223381137)) (node (lf 15906218155) (lf 136905641074869) (lf 15906218155) (lf 15906218155)) (node (lf 1396146674501730326) (lf 3440955) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 84628054252200188107210772) (lf 5704933397) (lf 12483584058) (lf 84628054252200188107210772)) (node (lf 1482921) (lf 8855486620552901755048) (lf 16643981402) (lf 1482921)) (node (lf 26941189333009) (lf 139104664527069) (lf 26941189333009) (lf 26941189333009)) (node (lf 103366643826858) (lf 3539291) (lf 103366643826858) (lf 103366643826858))))) (node (node (node (node (lf 1204359) (lf 35738222026805) (lf 3457383) (lf 1204359)) (node (lf 720660063086346376) (lf 14564368533) (lf 1335392) (lf 720660063086346376)) (node (lf 1026919682631073954) (lf 129758144512170) (lf 15704342624) (lf 1026919682631073954)) (node (lf 106114751783081) (lf 139104060407996) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 110511187435657) (lf 139100905971869) (lf 3342709) (lf 110511187435657)) (node (lf 121508719763613) (lf 1810525) (lf 12214517814) (lf 121508719763613)) (node (lf 3825606697) (lf 1974385) (lf 138554169589866) (lf 3825606697)) (node (lf 63225878470707) (lf 3482023) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 11879587985) (lf 1728707) (lf 105563317338136) (lf 11879587985)) (node (lf 35736342749209) (lf 8929278099347788546210) (lf 12885639232) (lf 35736342749209)) (node (lf 102816082665643) (lf 134156727763122) (lf 102816082665643) (lf 102816082665643)) (node (lf 3825639475) (lf 3440943) (lf 3825639475) (lf 3825639475))) (node (node (lf 117108525703317) (lf 1679437) (lf 138548935098396) (lf 117108525703317)) (node (lf 105563922071696) (lf 15503999142) (lf 16107724912) (lf 105563922071696)) (node (lf 1433647) (lf 9298262528114529304756) (lf 1433647) (lf 1433647)) (node (lf 12282282134) (lf 3547567) (lf 12282282134) (lf 12282282134)))) (node (node (node (lf 1335435) (lf 106115557187765) (lf 3391851) (lf 1335435)) (node (lf 972865490711117960) (lf 1540279456911376406) (lf 16241680498) (lf 972865490711117960)) (node (lf 56628540203047) (lf 110016824881924623227781164) (lf 16912449632) (lf 56628540203047)) (node (lf 132504104607917) (lf 1024097) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 1269899) (lf 9298023808194401632412) (lf 3416479) (lf 1269899)) (node (lf 8117414155484147122316) (lf 68725987057693) (lf 136351656640566) (lf 8117414155484147122316)) (node (lf 11342766217) (lf 16175169712) (lf 136355683172466) (lf 11342766217)) (node (lf 133602945179827) (lf 3178773) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 10134659219) (lf 1679561) (lf 126454038577176) (lf 10134659219)) (node (lf 53330676293663) (lf 958565) (lf 126456722931776) (lf 53330676293663)) (node (lf 6862972516324592599178) (lf 112434676557187076642734132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16443154611) (lf 3408183) (lf 16443154611) (lf 16443154611))) (node (node (lf 47832447000599) (lf 1728595) (lf 786462) (lf 47832447000599)) (node (lf 1400995) (lf 132506789404873) (lf 16913031292) (lf 1400995)) (node (lf 166029410254886) (lf 136905641238745) (lf 166029410254886) (lf 166029410254886)) (node (lf 94300641436780481642561560) (lf 3408215) (lf 94300641436780481642561560) (lf 94300641436780481642561560)))) (node (node (node (lf 873787397950750854) (lf 139100906021045) (lf 3342701) (lf 873787397950750854)) (node (lf 50031738724379) (lf 66526426882073) (lf 13087653934) (lf 50031738724379)) (node (lf 127005338443943) (lf 139104127639757) (lf 16644874360) (lf 127005338443943)) (node (lf 132503030800529) (lf 991297) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 24740957921293) (lf 12953551024) (lf 105562780467216) (lf 24740957921293)) (node (lf 157232310509590) (lf 6510321753) (lf 12483035194) (lf 157232310509590)) (node (lf 1400875) (lf 1666395641519816754) (lf 1400875) (lf 1400875)) (node (lf 133602945163411) (lf 3473695) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 12013723795) (lf 1876181) (lf 10469228572) (lf 12013723795)) (node (lf 53328528744465) (lf 2007269) (lf 136352327729216) (lf 53328528744465)) (node (lf 3288703019) (lf 139104664576181) (lf 3288703019) (lf 3288703019)) (node (lf 31339772796951) (lf 3522871) (lf 31339772796951) (lf 31339772796951))) (node (node (lf 83573018345606) (lf 63228026183699) (lf 16912449566) (lf 83573018345606)) (node (lf 1384611) (lf 136905372803273) (lf 16912449622) (lf 1384611)) (node (lf 96768768688294) (lf 16712007896) (lf 96768768688294) (lf 96768768688294)) (node (lf 1414163272302936090) (lf 3391835) (lf 1414163272302936090) (lf 1414163272302936090)))) (node (node (node (lf 1368199) (lf 139101174472885) (lf 3473779) (lf 1368199)) (node (lf 102264984453258) (lf 119311240331416) (lf 136351119769646) (lf 102264984453258)) (node (lf 127005875364007) (lf 132507057627309) (lf 136354877866086) (lf 127005875364007)) (node (lf 1466419) (lf 3162371) (lf 1466419) (lf 1466419))) (node (node (lf 1433739) (lf 581699) (lf 138548129792016) (lf 1433739)) (node (lf 18144022470673) (lf 106993846205060452603936802) (lf 138550948364346) (lf 18144022470673)) (node (lf 32438747488267) (lf 134706483716275) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929043885775664726162) (lf 3195173) (lf 8929043885775664726162) (lf 8929043885775664726162))) (node (node (lf 10182981059645553156114) (lf 7047028807) (lf 10469769244) (lf 10182981059645553156114)) (node (lf 106113677893785) (lf 128108608643239) (lf 1876163) (lf 106113677893785)) (node (lf 12685025453) (lf 139104664330421) (lf 12685025453) (lf 12685025453)) (node (lf 1396146124410372118) (lf 3473723) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 84628054252200188107210760) (lf 14564368595) (lf 12885426211) (lf 84628054252200188107210760)) (node (lf 1876137) (lf 1630362445917470794) (lf 16912449626) (lf 1876137)) (node (lf 35737416622097) (lf 139104664527037) (lf 35737416622097) (lf 35737416622097)) (node (lf 103366643826842) (lf 3318163) (lf 103366643826842) (lf 103366643826842))))) (node (node (node (node (lf 1335431) (lf 35738222026781) (lf 3539303) (lf 1335431)) (node (lf 972865490711134356) (lf 16443482325) (lf 15436374118) (lf 972865490711134356)) (node (lf 1368103) (lf 15839617194) (lf 16107044960) (lf 1368103)) (node (lf 132504104607919) (lf 1139544861982818492) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 900812294115631238) (lf 139100905906333) (lf 3449251) (lf 900812294115631238)) (node (lf 8117288054694580748428) (lf 68725987057755) (lf 12214599734) (lf 8117288054694580748428)) (node (lf 7046832169) (lf 132507057856689) (lf 133057014022256) (lf 7046832169)) (node (lf 63225610002451) (lf 3514795) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 97317584773257) (lf 1859779) (lf 10201251864) (lf 97317584773257)) (node (lf 53328528793625) (lf 827491) (lf 12885688384) (lf 53328528793625)) (node (lf 129205167038635) (lf 133605831098546) (lf 129205167038635) (lf 129205167038635)) (node (lf 3557187605) (lf 3457327) (lf 3557187605) (lf 3557187605))) (node (node (lf 1237015) (lf 7315497035) (lf 12214255646) (lf 1237015)) (node (lf 352291) (lf 1908841) (lf 16241942642) (lf 352291)) (node (lf 1360113478899417126) (lf 2039929) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 31339772813337) (lf 3178821) (lf 31339772813337) (lf 31339772813337)))) (node (node (node (lf 1597579) (lf 106115557187757) (lf 3441003) (lf 1597579)) (node (lf 1269787) (lf 1777753) (lf 16644333688) (lf 1269787)) (node (lf 56628003266567) (lf 139104396091627) (lf 15705350250) (lf 56628003266567)) (node (lf 132503030833297) (lf 1024065) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 1400971) (lf 9298010295745849426076) (lf 83572547584016) (lf 1400971)) (node (lf 8117414157133615890572) (lf 139103053717661) (lf 138550679928886) (lf 8117414157133615890572)) (node (lf 15637749927) (lf 16175136944) (lf 138554706460786) (lf 15637749927)) (node (lf 133603213615283) (lf 3424537) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 10403094675) (lf 1745097) (lf 131951596797976) (lf 10403094675)) (node (lf 53328528777241) (lf 1876195) (lf 128655746220096) (lf 53328528777241)) (node (lf 8633859947400709554314) (lf 139104933028083) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16443220149) (lf 3424567) (lf 16443220149) (lf 16443220149))) (node (node (lf 47832447049751) (lf 50033618231379) (lf 15435874334) (lf 47832447049751)) (node (lf 1466531) (lf 132506789404841) (lf 786518) (lf 1466531)) (node (lf 97318524510375) (lf 136905574121688) (lf 97318524510375) (lf 97318524510375)) (node (lf 1531963) (lf 3424599) (lf 1531963) (lf 1531963)))) (node (node (node (lf 4764803079) (lf 139100906021037) (lf 3482023) (lf 4764803079)) (node (lf 50031738740763) (lf 66526963769369) (lf 11677728814) (lf 50031738740763)) (node (lf 100616656707719) (lf 139104127639725) (lf 16912449637) (lf 100616656707719)) (node (lf 132504104607889) (lf 925793) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 112710479093899) (lf 12953551008) (lf 9664413712) (lf 112710479093899)) (node (lf 157232243359766) (lf 6510288929) (lf 15369453626) (lf 157232243359766)) (node (lf 32438747504683) (lf 1666395641519685682) (lf 32438747504683) (lf 32438747504683)) (node (lf 133603213598867) (lf 3490079) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 12013756563) (lf 1026937276964864194) (lf 102265050841116) (lf 12013756563)) (node (lf 53330676293657) (lf 1892455) (lf 138551351017536) (lf 53330676293657)) (node (lf 11879686315) (lf 139104933028053) (lf 11879686315) (lf 11879686315)) (node (lf 1396146674501828646) (lf 3211577) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 100065692762246) (lf 116562394103954) (lf 11678277678) (lf 100065692762246)) (node (lf 1482915) (lf 136905372803241) (lf 786522) (lf 1482915)) (node (lf 1450033) (lf 136905574121688) (lf 1450033) (lf 1450033)) (node (lf 1414162721943142426) (lf 3440987) (lf 1414162721943142426) (lf 1414162721943142426)))) (node (node (node (lf 11208417415) (lf 106115557073053) (lf 3506547) (lf 11208417415)) (node (lf 1286173) (lf 50033349713947) (lf 138550143057966) (lf 1286173)) (node (lf 8486285992611741450374) (lf 139104127393965) (lf 138553901154406) (lf 8486285992611741450374)) (node (lf 32439284441139) (lf 3293443) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 1433735) (lf 614467) (lf 85772107743256) (lf 1433735)) (node (lf 35736342749213) (lf 133606435250403) (lf 12885450816) (lf 35736342749213)) (node (lf 58827831894059) (lf 134706483585203) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929061900174174208146) (lf 3309861) (lf 8929061900174174208146) (lf 8929061900174174208146))) (node (node (lf 86321931657363) (lf 15638143177) (lf 128653330300956) (lf 86321931657363)) (node (lf 106113677893777) (lf 15571149026) (lf 15436636262) (lf 106113677893777)) (node (lf 15906250925) (lf 9298276040563618513108) (lf 15906250925) (lf 15906250925)) (node (lf 100617327796375) (lf 3506491) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 119307280507029) (lf 14832804051) (lf 12886237248) (lf 119307280507029)) (node (lf 1482925) (lf 1630362445917470762) (lf 827488) (lf 1482925)) (node (lf 62125695688721) (lf 139104597410012) (lf 62125695688721) (lf 62125695688721)) (node (lf 103366643761306) (lf 3514795) (lf 103366643761306) (lf 103366643761306))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5fe21c817f092d 0x2c2299c4270789 0xbc0204535812e 0xf8e1d483e28a6f) (w 0xee2202c3a50809 0x4340b343b98752 0x1cc08d81e48a73 0x13e415484608a77)) (q (w 0xf1c20b83b48a7b 0x150603785348a7f 0x78a2a1c07103c5 0x91c181454580ce) (w 0x152604b80b28a8f 0x10e22a5c13f02d1 0x2ca064c0cd0192 0xecc05a454d8a7e))) (q (q (w 0x154618783288a9f 0xc0a2a9c34f0689 0xbd41b74555861e 0xac4157834f04ae) (w 0x132c26884d509a6 0x8ea1b7c4d70982 0xe6c23445578326 0xf3a2acc0dd08da)) (q (w 0x10b41ec43a38746 0x12d22aec3b10ab7 0x14322afc4b10736 0xe6c2624561871e) (w 0x11fc00a456389ee 0x136c00a447f8982 0x11ec00a4485890a 0xe941e3447b8966)))) (q (q (q (w 0xf1e0ce81f2874b 0x12ce16982d506fd 0xecc1f7c42707dd 0x1da2b3c28d0acb) (w 0x11e400a407780a6 0xea41e544798946 0xe9e1d383b68797 0x3cc1eb842b0779)) (q (w 0xf5e0c08104876f 0x128e16982d50701 0x124628c84910209 0xe8607983a10781) (w 0xf5a1e0c34f06e5 0x55c0fd43d7830a 0x7f22b4c20f046a 0xc40fd456b8426))) (q (q (w 0x61c11a456d83fa 0x15c62ad83cc8adf 0xd0a2b9c1dd03e6 0xafc1824575869e) (w 0x15e621683f48aef 0xbac29543ed87da 0x61c295457b8a3e 0xe24285457d893e)) (q (w 0xe4c239457f871a 0xe5c285458188da 0xe4c26a45838722 0xe5428544d5898e) (w 0x12b226ac4d50736 0x153a256c4a70726 0xf3a2c2c3cf084e 0x63411c43cf8a66))))) (q (q (q (q (w 0x3ac07781e08a67 0x16260e581e08b0f 0xf5a2b3c5670169 0xf5e2c3811d0b12) (w 0x7fa172c24705c9 0x125400a4587805a 0xaec282447788ee 0x117404984f68b17)) (q (w 0x140c1c9851c8b1b 0x5ac29f80b48b1f 0x47e075811e8b23 0x160c28383930a51) (w 0x8340d481fa8a53 0xb4416a83708b27 0x1c40d881e28b2b 0x166612f832e8b2f))) (q (q (w 0x117428682ab09ed 0x5640b083068b37 0x167e09f81f48b3b 0x7f425a45a18416) (w 0x1696213841a8b47 0xf3c0b645a787b6 0xe76214839c879f 0x16a607980010776)) (q (w 0x10620a0c1390282 0x10b41e145ab885a 0x8d21ecc3d90787 0x3e407d8193045e) (w 0x12ec09f849c8b5b 0xea61d483e08b5f 0xb0e07882cf0585 0xe0a1f0c30f0609)))) (q (q (q (w 0x75a2d8c3490406 0xf0c20c45718ae2 0xa941a483828787 0x104620b84108833) (w 0x16ce1c281cf06fd 0x10322dac1a503e5 0x103a206c3cd085a 0xe12207c41b084e)) (q (w 0x84c1c1441b850e 0x100e21384028b6f 0x5a22dcc28104ad 0xe741f345bb874a) (w 0x16a21cec2490002 0x520cfc19f0346 0x57411b40f581ea 0xb3c16043e78476))) (q (q (w 0xe341cd84d68583 0x16f603580b089af 0xec22dfc1ab03c5 0x15740fa442d885a) (w 0x170e04885bd0b83 0xcaa2c2c58503b1 0xbac19745c58326 0x172606e82368b8f)) (q (w 0xe721fac42d07e9 0x7ea137c27304de 0x2c2139c1cd039e 0x159405a439d8122) (w 0x64411d442d8516 0x45e08b81e48b97 0x17222e6c2110b91 0xffc1f845cf8446)))))) (q (q (q (q (q (w 0xf561f283d487e3 0xe5c24b43e583ba 0x127c1c684968ba3 0x175614783748ba7) (w 0x7840f1801f023d 0x176617982de8baf 0x8ea2edc06f0161 0xbcc1ba45dd832e)) (q (w 0xd4c0d683428bbf 0x178e1a7837e8bc3 0xbea2f2c09703ed 0x6b41a245e7825e) (w 0xd241b845e986a6 0x9261f482488bd7 0xdca1f4c3ff07f1 0xe4c24b43f98502))) (q (q (w 0xbac19443ff893a 0x78c00f81e08bdb 0xb0e12382c2803f 0x6fa160c0f10581) (w 0xb541af41bf81de 0x9de122827686bf 0xd921b1c2d506c5 0x3c4162436585aa)) (q (w 0x6f607781bc858b 0x5420a6c0ed0299 0x3b40a7415181da 0x4860758120829f) (w 0xd820e0c0ef0381 0x3bc0dd436185aa 0x6e607781b88377 0xbea190c2d30641)))) (q (q (q (w 0xb4c19142fb85a2 0xba616482e88647 0xc321a6c2cd0699 0x8f412d430d8596) (w 0x96e07482bc847b 0x50208bc073022d 0x904137414181ce 0x61cf80008483)) (q (w 0x3ca015c3ab0055 0xef4079426f8776 0x3ce1df80f2857b 0xaa1cfc427075d) (w 0x10a4200402b882e 0xebe21483ea8757 0x215ec42b0579 0xff4124400187fa))) (q (q (w 0x3ae07580148493 0x5207bc0f70029 0x3b400a40f181e2 0x3be077801481db) (w 0x521ddc4870029 0x122c00a43bd891a 0xfae2478014877f 0x41200ac4890029)) (q (w 0x340824007800e 0x460088104801b 0x96a082c4810209 0xb0212dc2c70486) (w 0xb3c16242c1848e 0x3c612380f0858b 0xeea082c4dd0209 0x139c1de42c789be))))) (q (q (q (q (w 0xef627283be8777 0x521dfc4e907d5 0x2ec2e1401589c6 0xff62ad81f287d7) (w 0x1006006800701dd 0x53a20bc2690659 0xff41d844278062 0x10ae04985da8853)) (q (w 0x11da240c05b04ed 0x11de0068011000e 0xe12243c0930b79 0xfb414544898426) (w 0x9c414a806b0542 0x122e189832c87db 0x102a246c1770469 0x30c21642498492))) (q (q (w 0x66a205c29500d6 0x123e11d823702ba 0x13760c6820f0471 0xa8226fc3130655) (w 0x11da155c0930556 0xac412b44778932 0xe8420a42af855e 0x138e13682a0882b)) (q (w 0xd0a273c1970471 0x84c0ff44e986aa 0x7f40ab84268b87 0xc0c0a383228bdf) (w 0x6cc0f045f18612 0x17d617a82568be7 0x17de14d829904ad 0xdd22fcc2eb06e9)))) (q (q (q (w 0xd641b845fb85ea 0xd6410a83828bfb 0x7fc02b81bc8bff 0xd6c1b9460183f6) (w 0x181617b83748c07 0xd12303c35908ed 0xe02304c353035e 0x12041a1460b8636)) (q (w 0x83c11a44818682 0xbee09882fa8c1b 0xc0a307c15b0299 0xbac08f46118586) (w 0xd5c12b461385ee 0x185e18b83808c2b 0x11da30cc18f0659 0x2d230dc221043a))) (q (q (w 0x72c0dc461d80de 0x188617785c48c3f 0xafc311c2eb05bd 0x189e05c82368c4b) (w 0xdc2314c3f1083d 0x9c4145462b85e6 0x10b6138842c8c5b 0x6740f0462f80d6)) (q (w 0x18ce1ac83728c63 0x95c30d82690701 0x125412f82f706da 0x185231ac2810932) (w 0x186c1c283830632 0x126424a82f505ee 0x11dc1ac8376892b 0xca4197831b0326))))))) (q (q (q (q (q (q (w 0xe040c6860686ef 0x8d224cc61b065a 0x186c24c8607864e 0xe021bbc37705ee) (w 0x63430d847706b2 0x11da24cc32b0b8a 0x17f60c681930bfa 0x17f41b8837d0469)) (q (w 0x161603485848bfb 0xca2211c0010845 0x186e18c837f06da 0x125224cc5fd0931) (w 0x126c24f84990c6a 0xe5c1c68493093a 0x125624b839b0726 0x125a24cc15f0701))) (q (q (w 0x174c1bb84930736 0xffc24a85d10936 0xdc4141836486ef 0x125615f834287ff) (w 0x11e224dc0950541 0x1c2548011001a 0xa0c13e834088f3 0x174613e8276893b)) (q (w 0x159a2e9c1cb0705 0x6bc0fd456780d6 0x11e625484788bfb 0x2ba254c1b703f9) (w 0x482055c0ab009e 0xd4c1a140af825e 0x15c0fd4121835e 0x574196463583fe)))) (q (q (q (w 0x18e604980b28c6f 0x6f2069c0d308a9 0x6c07741bd839a 0x7340dc463b80aa) (w 0x141231ec3470682 0x694284463f827e 0x18fe31f84b48c83 0x7c22b8c57103e5)) (q (w 0x183c18143d987b2 0x9a4159460f8612 0x19160d283368c87 0xcda323c5950a29) (w 0x6940eb46498b56 0x19360c6860c8c97 0x18c21ecc3d902d9 0x434281464f820e))) (q (q (w 0x194e1a285088ca3 0xce01980350b51 0x120201ac2f50651 0xd3c1b9849d069e) (w 0x195e24e84808cab 0xa2a32cc651094d 0x32c21a465b80de 0xdca21ac4c708d2)) (q (w 0x1c1dd46578cae 0x10021ddc513001a 0x11ea289c1850302 0x197625b800d000e) (w 0x1c07680eb02e9 0x197232fc105001a 0x4432f465d8022 0xe0414383628cbf))))) (q (q (q (q (w 0x4423f4661870a 0x11fe2658007001a 0x9da331c2170c01 0x106c1b1427f84fe) (w 0x106e18b830486c7 0x11921b0c36306c1 0xcaa153c2a70552 0xab427e4363861e)) (q (w 0xe02153c2a708b6 0x83411b42ad869e 0xc8613483208ccb 0x199e1c183810292) (w 0xd12153c2a70b35 0xe0a02cc4a900b2 0x782190c3810642 0x179a254c1e50c76))) (q (q (w 0x166e1b8837304be 0xa0c12785e706e9 0x7f2141c59b06ca 0x7340e782730062) (w 0xd9601781508063 0xcaa2f3c2130469 0x8541c0463b85d6 0xbdc1b8466986b2)) (q (w 0x19b618783808cd7 0xbfa337c1770659 0x3fc1164671827e 0xe4c298422b8456) (w 0x131a116c57f0a1a 0x7fa26bc4d70ac2 0xa542254531841e 0xa4c28542918522)))) (q (q (q (w 0x111a148c29108a2 0x8ea14bc4ef052e 0x16c0df4561830a 0x13ca19fc1cd067e) (w 0x8d2148c291052e 0x5d214bc1810442 0x1540df4673805e 0xcb233ac1e503c2)) (q (w 0x9ac01c467782c2 0x18b431483388073 0xbdc197462984e2 0xa3c1ba82908cf3) (w 0xb0408a865e8cf7 0x364236465f859e 0x11e2064c0c90866 0x95a06cc193031a))) (q (q (w 0x18c046435b86b6 0x91c16240638bee 0x10d60648434858b 0x121a200c0110801) (w 0x16542cd44878176 0x18e08180628b37 0x162200c1050801 0x12dc32e4059836e)) (q (w 0x197615d82d8896f 0x54233ec21d0469 0x19fe0ba867302b6 0x160df8005023d) (w 0x166a340c01b03c9 0x902341c1e5023a 0x6b40f0424184b2 0x3400883be84b3)))))) (q (q (q (q (q (w 0x13ba342c515000e 0x1a1e28484f70c5a 0x38a344c31b0659 0xec071468b8146) (w 0x1a3e02981fc8d1b 0x164c213c42703f9 0x8d2348c20d01fe 0xc3c19646938326)) (q (w 0x1a5e18d83848d2b 0xd8618d83610c15 0x1c006801101e1 0x6a420040f1859e) (w 0x1a6e0c0860c8d33 0x17c234ec1850469 0x1a62125c2470496 0x8022f8c18b0322))) (q (q (w 0xfe234fc1e300a6 0x7434043f986ae 0x1a7e0d8869e8d03 0x1a6208ec11d03c1) (w 0x1a860f181e50232 0xdd2351c08100e9 0x1a9617b83ff87fe 0x64c353c2ef065d)) (q (w 0x11d41c6846c8d53 0x52356c2130d57 0x143c008800d000e 0x4400380ec802b) (w 0xe0419383708a1f 0x1524048845a864f 0xc9c11a445b8166 0x19c42078334864f)))) (q (q (q (w 0x78406c440f8576 0x103e0d2840e81b3 0x43419a83c302cd 0x69431182c70576) (w 0x3ac078817701b2 0x63423b813f020a 0xf8400a81fb08f6 0x3400383bb01da)) (q (w 0x3c420081050022 0xd2416a834f06b2 0x634349856f064e 0xb9c2f540d9846a) (w 0x169416c8327866a 0xf6c15d810d080a 0x188c0f882c707ba 0x5d2163c1a5027e))) (q (q (w 0x541638477030e 0x84c25b820307c2 0x10042ba83bb01da 0x3400380eb01e2) (w 0x4141b386470022 0x5606c821d0442 0x3ac00a81e108f1 0x342008011000e)) (q (w 0x88408283670c8e 0x117a00ac0d9043a 0x7c40f9813f0122 0x3b622d83b10ab6) (w 0xbdc1b8837d0b89 0xdc200ac01501b2 0x64c19740d9869e 0x10340eb42c785ee))))) (q (q (q (q (w 0x69415d810d0ce2 0xf0e10981fa8777 0xba413382790491 0xce419a825d024e) (w 0x59c16c82db0602 0xe9415d813f0776 0x16ac1e88411080a 0x4340d281d7079a)) (q (w 0x59e1098380824f 0x75e0378069088d 0x3400880070909 0x99e04984568493) (w 0x75c221806b0949 0x30c063843883af 0xeee29f85488603 0x140412443cd82d2))) (q (q (w 0xf4610e82368493 0x13a2206c06f03b5 0x51c20d4443835e 0x111e13583228837) (w 0x115e26b835909a9 0x143222dc30f060d 0x141c294838b06b2 0x11de0bb859088bf)) (q (w 0xbac23cc5d50d0d 0x11b2252c35308f7 0x8dc11a80b908ee 0x41c24b81cf08ae) (w 0x7340f1806703c2 0x4d41f08504896f 0xcd40b4854b0572 0xed429485ab074a)))) (q (q (q (w 0x2e40bb80b50762 0x69422b8237046a 0xd241aa83590a12 0x12dc2538497039e) (w 0x2c41fa82aa87c3 0x172405c845d0b1a 0x168a274c4f7046e 0x13dc236808f012e)) (q (w 0xf84252822c8b47 0x5a409a81fb096a 0x4341f783a50a06 0x176c23b83b3076a) (w 0x129c0e685a309de 0x5dc11b80b9096e 0x125c0e7823508be 0xf8403784ee87c3))) (q (q (w 0xf8623684b7094e 0xc442fb445f88ae 0x11de17583750bda 0xd7a252c2710c89) (w 0x6cc1a2435f8aa2 0x15460c58238896f 0x21a2d1c13f0799 0xbac1b845d580e6)) (q (w 0x19c618883068c8b 0x1722357c38d09dd 0x41c0ba46b18436 0x7d42ae80b68d67) (w 0x1ad60e5856e8abb 0x1ade261839b09dd 0xec42bc84e30689 0x7600e80ae89c7)))))))) (q (q (q (q (q (q (q (w 0x2be04b84e30a69 0x126a271c1350d65 0x9e41a646b38552 0xbdc2fb83748d73) (w 0xe235ec3190d77 0x2a4056838701b6 0x15c02880ff039a 0x7060e081bb0016)) (q (w 0x2b406d81630071 0x2c02b80510152 0xe1419e833f0c7a 0xe0a054c1c10706) (w 0xe4c27741c1869e 0xe5c277433f89e6 0x13d419f801509e2 0x13c219fc6b70d5e))) (q (q (w 0x9741744387872e 0x95a12ec2d905b6 0xba6196859904d2 0x4f40858109033d) (w 0x634245413d826e 0x122e18785ec833f 0x18f619a86b90671 0xe841d5842504b6)) (q (w 0xafc32a425b84de 0xeae1c984f284df 0x1abe20983cb02d9 0x5320dcc05b0371) (w 0xbe1598671005e 0x5a20a6c1d708d5 0x57c183446b8a7e 0xc742fa46b982ae)))) (q (q (q (w 0xa0a18ec32d065e 0x12a2141c59b039a 0x17d608984a98ce6 0xd0424e81b504ed) (w 0x36412f82fa84ef 0x97c15742fb8782 0x1afe1e080d90382 0xf02186c4150619)) (q (w 0xd641904415851e 0xbc414d83748d83 0x1b0e089867485e3 0x12a201cc0390159) (w 0x5b208dc0090236 0x4d429fc0b50a7e 0x1b1e0ca86788d8b 0x18ea364c5f706e5))) (q (q (w 0xb8231dc16102ba 0x15ec170c645067a 0x5d219ec52b0a3e 0x15f40fcc56f03f2) (w 0x14bc19e810d093e 0xa840ee8271020e 0xec41d985790746 0xa9c27e80930856)) (q (w 0x1bc2958465033a 0x2e41c68397095e 0xe3423a433d81ba 0xcf6116833d093f) (w 0xd1c30482c701e1 0xa8413682710a5e 0x15a415384fd0126 0x18741d8857908ca))))) (q (q (q (q (w 0xe341cb84af0a56 0x127c19e80dd0172 0xbdc34c433d845a 0x55c29843478c9a) (w 0xc4006457b8c1a 0x7f410681048063 0x4bc018809b01d6 0x204039837506e6)) (q (w 0x3740f181e10ad2 0xcda2bec5950b2e 0x14ac2d283470bd6 0x24c150839707ee) (w 0x14bc23284fd04e2 0x15f40ce81b3071a 0xcf42ca80dd054e 0xcf624f822d09ae))) (q (q (w 0x7e2170c2eb05c1 0x140c08683770a26 0x6dc1c5850705c2 0x9c40838509035e) (w 0x15e41d182ab03ba 0x13dc21583b10766 0x117428684db0a02 0x67423684a700de)) (q (w 0x20c0e841b7845a 0x8342b783e106e6 0x15fc28382c70492 0x6dc28685690716) (w 0x2e426b80dd067a 0x193416386988107 0x1434280838b0a0e 0x9c432483b0836f)))) (q (q (q (w 0xd2c27b81f98c72 0x14340ce81b70a16 0x6de23681b30a12 0xdd41b9812f0061) (w 0x2040398485045a 0x6dc0f181e10ad2 0x140422e80830b2e 0x2e426b80dd067a)) (q (w 0x29405181fc8063 0x20e1c5850680e7 0xdc4140825f0539 0x1b422040a586e6) (w 0x3428741b783ae 0x190c1564281820a 0xc5418341c18382 0xbcc12382c10bee))) (q (q (w 0xa641a780d90902 0x7e4284433d8b2a 0x6741b983c10692 0x2403b434788ba) (w 0xbe409982570112 0x2429b407786ea 0xa0418a80770bee 0x2840ad8357029e)) (q (w 0x128c2ff83850706 0x1cc0fe81fb0ada 0x26a004c21901b6 0x18b2039c011001a) (w 0xc5c18340778aca 0x63c34440a1828e 0x95c18c83848267 0xdd41ab82f5055e)))))) (q (q (q (q (q (w 0xabc30d414786e6 0x56e0a3829b0bee 0xe6c1cb84d10982 0xe640ad85068537) (w 0x128c14d84db098e 0x13320adc0310432 0x41c08684d305c2 0xe8c15081dd04e2)) (q (w 0x10ac1d883b30af2 0xd2e049819d00de 0x128424fc1330d31 0x134415486c70696) (w 0xe5c265846908b2 0xb84281450f8736 0xa3c083810d0d0e 0xe8c1f7834703ba))) (q (q (w 0x129c037842b0766 0x127c170c45d033a 0x131c1cc85070d8e 0x394287850108da) (w 0x158c01880b902b6 0x26400f848482b7 0x128c0fe856d0536 0x134a004c2190012)) (q (w 0x26613682710aa6 0x10ac05885450941 0x26415083fb0772 0x11a422c82a90126) (w 0x11c18e43478736 0xdcc044824906ae 0x11e26d85010c66 0xa3c14c81c10d0d)))) (q (q (q (w 0x26c029804f008e 0x11e36381fd0ada 0x13e10b82150491 0x10ac1d983ef008d) (w 0x117423680b900de 0x129a023c6c7009e 0x26c023805303c6 0x1b1c02781fd0ada)) (q (w 0xd1c26383990a0e 0x158c0ad800901ca 0x1adc1bb80b90062 0x11e09781e08013) (w 0x7ea004c00909a9 0x6541954089884e 0xa04182409b85ee 0xd5c18e415b81e2))) (q (q (w 0x85c0ff860b02ae 0x7fe10b869683fb 0x78204dc6bd0135 0x1c006830581d6) (w 0x95415984b2884f 0x24c27c425384a6 0xc6c124425588c2 0xace26d85010d7a)) (q (w 0x1ce14080730401 0xf34282813508b5 0x10e4283817d0b46 0x158c2af839b0732) (w 0x241bb80b909ae 0x196a100c0e50ab2 0xd3c1a2826d082a 0x16d40f98509033a))))) (q (q (q (q (w 0xec41d9855b07de 0x163425a8541040e 0xe6c253845d09ee 0x11b220ac6b709ae) (w 0x36c20a845b8736 0x135400480b90402 0x2641b780a88403 0xa3c15a82a104e2)) (q (w 0x2661cb838d0726 0x26431686bf09a5 0xf0204cc4c10996 0x11fc09a84d3067a) (w 0x89c112855d0b6a 0x15e41f780990406 0x1bc1d883b30ab6 0x39423480970a82))) (q (q (w 0x128426380b90ac6 0x26626a84d70962 0x1af42fb863308fd 0xe0c1c0860b04d2) (w 0x1ada054c4c10996 0x26600482010132 0x11641a382a90695 0xad61cb84d108d2)) (q (w 0x36c26b84d5098a 0x80426384a10132 0x26635b83770172 0x1afc14c82470901) (w 0x8062ca83c1069e 0x19d20ccc1310331 0x17dc08383c10c66 0x14141d2867102d6)))) (q (q (q (w 0xf342d183b5026a 0x9221a3c4db0a92 0xe021a5c2b30c32 0x17dc2eb83190396) (w 0xd2c1ac86330c8a 0xd1a1b7c4db0136 0x158c1b7843902fa 0x157c26b83770172)) (q (w 0x13541ca86470012 0x12061cd83990a0e 0x7c040861306e9 0x26224fc1e303c2) (w 0x12061cd846d0902 0xa6c1d8820307f9 0x132c05c80e50a92 0x25c26a84d7098e))) (q (q (w 0x6b416140e58ac6 0x17b40c7847f0606 0xb020c7c30f0d2a 0x134c1a783410c8a) (w 0xfa4359826d04e2 0x133c09f81f707be 0x36c3638459031e 0xddc2b1809701ca)) (q (w 0x135c00484b10d6e 0xe5c268849f033a 0x26426a8481098e 0x1422004c48108d2) (w 0x7cc137820504b6 0x434084813d0a06 0x136424184ff094e 0xd9c28681370a0a))))))) (q (q (q (q (q (q (w 0xf042e884b68133 0x91c16f40db869e 0x4de0d7808881cb 0x4f61e082990381) (w 0x1ca0c7c6990bad 0xe3425740738802 0x941ad83728383 0x186a012c0630bee)) (q (w 0xac41c140638562 0x961ac8225004a 0x17dc102c5fb04ad 0x194013808c84b7) (w 0x16542fb825b049e 0x16542fb8605004f 0x276016809c811b 0x175202bc0570a85))) (q (q (w 0x17dc12d802700ca 0x9e04681170b2a 0x19619681990651 0xbc417c84010bad) (w 0x77c045408d8b2a 0x95c17882610bae 0x17dc1ba837306ae 0xc7c1c2408b8b2a)) (q (w 0x19d20ccc2270562 0x89c0cc82010116 0x1852045c0ff01f2 0x18cc1ba8373011a) (w 0x19d2046c5950bee 0x77e1ba83c1025e 0x19d4006800701d5 0x3ae2ca83c103be)))) (q (q (q (w 0x362127c401084d 0x78c0f281bf025e 0x3d401b80a700fe 0x1654075824f022e) (w 0x4b404240378562 0x17c038801103ca 0x3bc1824037806e 0xde2ca803680bf)) (q (w 0xd2a03fc5af0a45 0x136c28080250136 0x19a41878088804b 0x51c0318026814f) (w 0x80423d8502804f 0x16441d9810d07de 0x9421c817d0c3a 0x18e277806f0432))) (q (q (w 0x140c17580d908f1 0x1bc0be8591021a 0x29c1a540eb89de 0x26c09982e1009e) (w 0xecc1f780eb0872 0x141c031845d0856 0x2427b84d70732 0x142c26d850106ee)) (q (w 0x18e1cd84ef094e 0x192013c219004d 0xa942ff81ff0566 0x18e41d885790542) (w 0x9c4013845d0b1a 0x36c283850906de 0x2427b84d70732 0x165c27784db0a02))))) (q (q (q (q (w 0x9e031839b0a16 0x18e1cc80250a0d 0x324285800909ae 0xe6c01380bf08ba) (w 0x29e0ca86a6804f 0x772013c395004d 0x2640b540db879e 0x10e40be85a3079a)) (q (w 0x143427b8097004a 0xe3c1cc850709aa 0xed42ad85ab074a 0xddc00485db0762) (w 0x9c25a84f7012e 0x961cd84ef094e 0x135204cc3990a0d 0x3241c7850d00c6))) (q (q (w 0x961cd8009004a 0x9ac01b80ab0139 0xac41c1838508be 0x135426d808b011a) (w 0x9c004838f0a1a 0xa82031c0250736 0x22e13883370832 0x16d4284813d09a9)) (q (w 0xe3c1d8850d0ab6 0x13dc04b84ef0856 0x2fc01384b5040e 0x2761cd806308ba) (w 0x14040be83470131 0x262055c4f7096a 0xddc055843906de 0x117405f80998a02)))) (q (q (q (w 0x129c1c7850d09aa 0xe6c0138063013a 0x2fc20a84d480c7 0xe6c013802508ba) (w 0x15c0168484804b 0x45c26d808d006e 0x135411382250492 0x9c004838f0a1a)) (q (w 0xde01280630736 0x2fc115809909a9 0x18c012803708ba 0x5b2012c39b004e) (w 0x212013c1f10c9e 0xa2404340238046 0xde2fb825b06e6 0x3400380110779))) (q (q (w 0xd44252852e80af 0x17dc12d83730692 0xd040dc834280c7 0x91c007860e810b) (w 0x96012845a801f 0x15d405481cb0109 0x85c2004087869e 0x21c2ba80a90886)) (q (w 0x18b426984cb069e 0x187421a82b70136 0x130426583a707e2 0xe5c26884d509ae) (w 0x1284234806f098e 0x7141db81ec810f 0x10340ee8155024a 0xf241e9816b02da)))))) (q (q (q (q (q (w 0x130c262806f010e 0x11f426480790582 0x1284266810d08d2 0xad2043c4c70726) (w 0x178c15784590182 0x130c26285550586 0x1344043830f006a 0x132c26b84d5072e)) (q (w 0x12842608493098e 0x772043c02508d2 0xd4c1b84099833a 0x26604c81fa8137) (w 0x36204ec41b08fd 0x122c16240a985d6 0xe5c26880a90c46 0x131c04384d709aa))) (q (q (w 0x9041464087804a 0x169c0fb40a98516 0x1af403240ab8672 0x1962eb80f90d8e) (w 0x2d205fc13f0bc9 0x10841dc8629056e 0x5aa064c2710672 0xdc08383190cde)) (q (w 0xf2c064806703ca 0xaec13883390842 0x242618493099a 0x1940ce8469098a) (w 0x1354263839709a2 0x132c260808709ae 0xd3c13b4009804a 0xb0400484d30782)))) (q (q (q (w 0xe5c2688065099e 0x21c26b84d5098e 0x2601284cb0982 0xfe417486b90451) (w 0xf040d981ad055e 0xb0c01a85e3055a 0x1940048555061e 0x135c26a839709a2)) (q (w 0x9426084c70996 0xc642f64009810e 0x134417583750bee 0x131c26584d7072e) (w 0x135400480250982 0x96086865c8013 0xd8201bc1570c01 0x5429140658442))) (q (q (w 0x3c2043c5250a42 0x87407840c9831a 0x32c21840eb8442 0x87434240f58182) (w 0x5411b81258442 0x6342008088825b 0x63409b81338326 0x72c0e78342826f)) (q (w 0x51c17582c0828f 0x556119822f065e 0x5f61cb838d0a55 0x65625c813f0a41) (w 0x8d4081820d026d 0xf4412441b9841a 0x6fe11d8193031a 0x93a0f6c18b0491))))) (q (q (q (q (w 0x66a0ffc1050022 0x1772100c0fb01fe 0x34c219420781c2 0x4fc01340d381ea) (w 0xed41d283b10ab6 0x3d609f83d8804f 0xe94101848d0a95 0x172a10cc3b5004e)) (q (w 0x2f422e422781c2 0x9241c981248453 0x8ae110821d002a 0x69413882bb0155) (w 0x147c297813f0122 0x1494232847509fa 0x19141c684bd095e 0x8b411781cf02aa))) (q (q (w 0x2406e833f06ee 0x1bc048855c8157 0x119423a8155827e 0x90625e84af0a4a) (w 0x2411d86770155 0x1572055c0090456 0x13dc037813f012e 0x141425384b508da)) (q (w 0x80c19f80ab04b7 0xe3424840ab86ee 0x902135c6b104c3 0x80c19f826b071a) (w 0x2ac0ae83770456 0xcfc1bb825b0012 0xe5c1de40ab8406 0x94c00680070022)))) (q (q (q (w 0x88410e82230492 0x1432120c17d0457 0x90412dc5070716 0x2ae00480ab0456) (w 0x12ec29185a309f5 0x173c06983930b02 0xddc11a8177032e 0x90600480150156)) (q (w 0x401982630055 0x82407981a30216 0x5e40bd80bf02da 0x168c2ad83a50aba) (w 0x117421c83b1076a 0x2e406e80e10a6a 0x13dc09f806f012e 0x129c25a846d037e))) (q (q (w 0x13fc24184d90a0a 0xcfc00483770482 0x11d42d184fc8003 0xe4c1c68087097a) (w 0x8d40bb819701a6 0x922015c5c9064a 0xce35880dd0a66 0xcc22e820b0ab9)) (q (w 0x143409f806f012e 0x129c25a846d09ee 0xddc000802b0a0a 0x6055833f0012) (w 0x30411a81770799 0x11840ca847109f2 0xddc2e783970972 0xae00080ab0012))))))))) (q (q (q (q (q (q (q (q (w 0x8e41e881ed0871 0x2fa019c0b9017a 0x160c2ad813d0c82 0x117401985410762) (w 0x11b428384f70b9e 0xac28284a7096a 0x2ac19f800906ee 0x5f412d402b8002)) (q (w 0x6000802b0157 0xba015c0eb0605 0x1a540c6815b0d62 0xe141c0828705aa) (w 0x982015c30f0056 0x18a017c6b1043e 0x18e2d581350ce2 0x24430e83b10aba))) (q (q (w 0x119423a84fd00de 0x8b425e8519095e 0xcfc01780d3071a 0xac1038203001e) (w 0x8b2017c0090002 0x157409a86710d92 0x13dc0e7806f012e 0x140425384b508da)) (q (w 0x80c2ce802f0492 0x4015800f067e 0x1724004402f8012 0x18c1d840bf805e) (w 0x11d427e842b079a 0x12f428c84af08ca 0x65c069838d045a 0x2fc19f823502ee)))) (q (q (q (w 0x4007802b005e 0x1942007c00906ee 0x9c428485910c4a 0x8d427480b902ee) (w 0x241bb822d046e 0x11b4037850d09ee 0xac017800f094e 0x3e000833f0012)) (q (w 0xae007822b0011 0x8d407086b90335 0x24015802f846e 0x5f2000c00f0002) (w 0x3c12d8001001e 0x4dc11a40018002 0x400482130946 0xe041aa815a801f))) (q (q (w 0x14b4007830f0142 0xec42bc82a104e2 0x2e404982a90856 0x12b4096846309f6) (w 0x84c25183930b02 0x2400085cd002a 0x3e00480150756 0x224284819d0115)) (q (w 0x13bc10980ff0372 0x1734236858d09ee 0x1a24124402b8012 0x15e4251802b0266) (w 0x16342ed83b10b56 0x11b425381bf0172 0x84c2e6800f09de 0x922015c0090002))))) (q (q (q (q (w 0xc3c050838107c2 0x4109800f0056 0x80401b400f8012 0x8dc11a80e10336) (w 0x17342948213027a 0x3e00780090002 0xae106820f04c1 0xde018838d09e9)) (q (w 0x4007802b046e 0x1374039402b8012 0x83c11b40638cca 0x13bc01886650492) (w 0x24000800f0056 0x154c10183c68003 0x9b41388527027a 0xec42ad85790d66))) (q (q (w 0x13e412a84610a82 0xe5c25c84ab08e2 0x89c2e780d3002a 0x3e19f80090002) (w 0x12ec23181550a45 0x1a541c98581095a 0xddc0c982350406 0xcfc00480010b9e)) (q (w 0x3e0078529001e 0x149c03780770c39 0xe5c255847109f2 0xdd4147838701a6) (w 0x14a410985cf027a 0x3c2f381930262 0x3e0048001044e 0x167a015c1930d29)))) (q (q (q (w 0x8d428284b50406 0x156c0c9802b0bce 0x129c2c685db0762 0x11741138439017a) (w 0x1ce277846d0b9e 0x177c147833d0d0d 0x4d428185290113 0x1bc2c88169021a)) (q (w 0xed41d283b307de 0x5fc277846d0bb6 0x117405e80730a0e 0x129c23684390b1a) (w 0x89c1bb85cf001e 0x8ba007c0090002 0x8ec11a80dd006e 0x5f407c80fb0326))) (q (q (w 0xde00780090002 0x8d406e8031045d 0x64c04140738476 0xdc277850d00e6) (w 0x407d80f9001e 0x8740ff40018012 0x964296400f8442 0xa840b58271020e)) (q (w 0xec41da8579074a 0x13ec04982a90166 0x5dc1c9858108c6 0x81c0698377002a) (w 0x3c11a818d03fe 0x400485cf04a6 0xde00480150756 0x7e425c819d0785)))))) (q (q (q (q (q (w 0x148409e85a30a4e 0x14a423884f908c2 0x2e411a8177072e 0x3c1c08349046e) (w 0x55c1bb85cf04a6 0x8d40cd815f005e 0x3c11b80e1006e 0x2400085cf04a6)) (q (w 0x18c2017c037070e 0x156c1b181f3025e 0x152401383b10a46 0x118c27d84bb0126) (w 0x80c06983930b02 0x541bb85e7046a 0x89c00085cf0326 0x12e2013c009005e))) (q (q (w 0x84c09a819d03e2 0xf0419e85530406 0x9b41388527027a 0xec42ad85790542) (w 0x13e423082550c72 0xe5c294853d08e2 0x173c017822701a6 0x9c1c380270012)) (q (w 0x7fc0c68528804f 0x22c28481ad027a 0x5ac08381e1033a 0xed42bc85ab074a) (w 0xcc0bb86390762 0x13dc129800f046a 0x3e2e7845d0b1a 0x14140ce804706c5)))) (q (q (q (w 0x12d4101821903e6 0x156c0c985e7046a 0x4c42f3402f8762 0x2a4147837503be) (w 0x2240148503021e 0x784033807101de 0x994083813503ca 0x5fc046816b02d2)) (q (w 0xe9401785070a52 0x18e41d983b507de 0x45c1138439017a 0x117400780fb01f2) (w 0x11b427784f70b1a 0x13fc24184db092e 0x2400085cf004e 0x9e0188062801f))) (q (q (w 0x7fa014c2c702f9 0x172411d821f0326 0x8d2017c6b101ba 0x7cc1278203031a) (w 0x14bc0ce81b5035a 0xa8423b82710bae 0x8642ad85790a4a 0x24c31c84bd0762)) (q (w 0xa9c0148465004e 0x81c21e80cb005e 0x13b423a84fd09ea 0xe34116817d0c8e) (w 0x3c00480010726 0x67421480b68053 0x4ac0f281e100ce 0x80c10f80970492))))) (q (q (q (q (w 0x17342e4823b096a 0x1412017c6b101ba 0x63410c82350b3a 0x14040138249096a) (w 0x9b413885090bd2 0x2cc1d885790556 0x81c21c858d017a 0x11b4286802f08ba)) (q (w 0xe2c28382c709ee 0xa4277850d045a 0x24000800f06ee 0x2605283828003) (w 0x31c222400f86b2 0x35c2204027819a 0x36433a4029819a 0x10fa017c11905e6))) (q (q (w 0x1152018c0c70182 0xc60188441019e 0x1a22019c51100ad 0xa041e14037831a) (w 0x6b415f85d6808f 0x1a0403a40578bc2 0x18e0f281e100aa 0x4ac09885f307fd)) (q (w 0x354220407381f6 0x31c21740838196 0x1002041c0830866 0x37c2a840898c8e) (w 0x23606f85dc8117 0x192049c4010ae9 0x87c045406581fe 0x12f404b84fc8117)))) (q (q (q (w 0x12f409f85248143 0x1654326818e8153 0x2fe0d48690816f 0xc82060c0fb0d49) (w 0x88430b40cb8932 0x3561a7859a819b 0x7842eb812b0469 0x794095869881af)) (q (w 0x84c25185e703c6 0x46008830481bf 0x16fa070c15f0335 0x1433a407180e2) (w 0x15340b440058bae 0x3ce0b1844681d7 0x192087c1d3036d 0x1543474065802a))) (q (q (w 0x30600a80c0822f 0xc32096c10103f9 0x40418e41338596 0x4f62ca8282826f) (w 0xba0aac0fb03bd 0x1004023402f81f6 0x53e0ab814e808f 0xd020adc06b0739)) (q (w 0xe242864163848a 0x3400841698a16 0x1cc0828089000e 0x5742ca8367041a) (w 0x10e4114846c800f 0x61c11d400d81a6 0x1172039c3770023 0x87c12440898176))))))) (q (q (q (q (q (q (w 0x41607d86c281a7 0x7ea0bcc36502e9 0x5be34c81e102de 0x9e013802908d1) (w 0x532014c1cd0ba5 0x25c150414d821e 0x5f629a83f502f7 0x20c225830108d9)) (q (w 0x63e35c84168107 0x9b41ef83e90d65 0xb3c16882de8337 0xe5c1cd84d08347) (w 0x9241c98684836b 0x1fc1c98504836f 0x6e60f78377027e 0x6fe27d839309ed))) (q (q (w 0x12aa0e9c62b0581 0x24a0efc51b021a 0xbdc194409381e2 0x149c00a852e83db) (w 0x58a0fcc397071a 0x5342334163848e 0x43406d414d83ae 0x4de0c6813683af)) (q (w 0x2dc2eb81cb0009 0x175c0e68004816f 0x5d20fec5f906e6 0x14d4133401d803a) (w 0x11ac05a40b18162 0xc00580748403 0x81e18d86368007 0x8261c981f90a59)))) (q (q (q (w 0x3be01f803d01dd 0x82e0da864509a9 0xbdc23f81830009 0xd6419685ed0652) (w 0x79c0f48132800b 0x140da4133888a 0x135c1c082ad098e 0xb0c04e400589aa)) (q (w 0xd6415685ed03da 0x9c4261409d8702 0xcd420f83e90542 0x4b40fd808f033a) (w 0xaec23f84c502ae 0x17b419484cd05ee 0xab426984c1065a 0xa941c083590692))) (q (q (w 0x1404e84cf070a 0x135426b84c7036a 0x49c099840e800b 0xddc00084cf0962) (w 0x55c0c1818f0c02 0x95c23f826502a6 0xca401a84cd05ee 0x14250832d0bda)) (q (w 0x134c1a4835906ae 0xd9c1568381070a 0x132c26b837909aa 0x12fc23e84c90982) (w 0x1626381b5072e 0x44413a82630845 0xb6435982a30c7a 0xf6c20283e90b4a))))) (q (q (q (q (w 0x16d415d83dd07be 0xb040a384d3034a 0xde426a8367099e 0x80c26384bf08fa) (w 0x116404a81c3099a 0x7d2047c4d7044a 0xb0c09a83450336 0x2540478303060e)) (q (w 0x16cc22c82a5098a 0x11fc0e782250396 0xca410382e705ee 0x6d426b84d50bda) (w 0x23e0028203098e 0x12842c481730bad 0x8540e584b1011e 0xca410382f708fe))) (q (q (w 0x6d4002832d0bda 0x1626b84d5098e 0x194a047c1730b11 0xa2a04ec26d04e2) (w 0xfbc11881f303aa 0xfec1fb83e30752 0x23c253809d0936 0x40c4843901a2)) (q (w 0xe6428384ef014a 0x72c152820302ee 0xe6c22e84f7012a 0x157c1248373051e) (w 0xdfc0278207055e 0xcb426d85010702 0xca417b803509ae 0x141cd83990a0e)))) (q (q (q (w 0x121c236404f89aa 0x9c419984210772 0x112c15d84f709de 0xc24000845d0a0a) (w 0x14240ab81830332 0xd3c12482570586 0x13c1a4835906ae 0xca401a850305ee)) (q (w 0x135c26a832d0bda 0xe6428384db0a02 0x922002c0050736 0x136c2fb86050c66) (w 0x142433d862e806b 0x112c17b866b069e 0x13e27b846d09de 0x89405885650d0d))) (q (q (w 0xb041c185ff028e 0xdcc32280a5051e 0x112c277806b09ee 0x314027824908ae) (w 0xc3c01a844b08da 0xe64283831b0632 0xb4c26b84d5098e 0x56c2344035800a)) (q (w 0x9c435983fb0772 0x134c22c84c5019e 0x17fc24e82250962 0x111405282570706) (w 0x17dc17a82c10986 0x115c1b983710416 0x130418c82d309aa 0x135c00281b5061e)))))) (q (q (q (q (q (w 0x362027c0350736 0xc6c027847f05ee 0x6d41cd800509ae 0x18ba047c03509aa) (w 0x23c2698469004e 0x130c03c8293098a 0x1aec22280350736 0xc64260804f08fe)) (q (w 0xd40da839b0636 0x135426b800505a6 0x1ac03b85bc800b 0x14142d1846c804f) (w 0x13e17580e4806b 0x1de0e781cb0689 0x1a6c34e816f0469 0xa72047c103041a))) (q (q (w 0x3540ba40a58002 0x31607f86c08163 0xcba067c2730c89 0x16413f401d803a) (w 0x12ba02cc5b7068a 0xf9c00240d1802a 0x8dc003823a81cb 0x90c17e84e0800f)) (q (w 0x179c0554111847e 0xdd40d980c10262 0x17c42c38040824f 0x183434d820f02ae) (w 0x6c0d481270802 0x1a8c24741278b2a 0x183434d864d0be2 0x6c0d481b10802)))) (q (q (q (w 0x170a096c1270b2a 0x17c429b8041005a 0x3042ca80ab0bce 0xb60d9801b025a) (w 0x4b401686a30ac1 0x6e00d81b1024e 0xe5c236402d800a 0x28c1c2404188e2)) (q (w 0x179c24780e101c6 0x30610b80150af6 0x13da093c58b0a05 0x4b628484ef0c52) (w 0x4b2099c2510149 0x4f2093c509024e 0xb741ff412d8d42 0x1a9409681e4827b))) (q (q (w 0xb40d481b30802 0x4b632680aa805b 0x112c277862f09ed 0x19820a3c46d0a12) (w 0x18340af85f10182 0x40407c81a90366 0x4b434d8001041e 0x37c00d85288183)) (q (w 0x84c25184010d26 0x13ba00dc0c10352 0x13dc153858d07da 0x13ba06fc5090a16) (w 0x6c116410180d6 0xd9c323802c825b 0x6e060801b025a 0xb6047811303fd))))) (q (q (q (q (w 0x45c07b804f0495 0x164c10680bf0296 0x191c01681ff023e 0x1b1434f404f86ce) (w 0x46406b86ad00ea 0x1c05c8377009e 0x78c0338107003e 0x191c2b4802d0002)) (q (w 0x1e00d81e106ce 0x45c1de83970909 0x1c10980150ada 0x1e00d81e3003e) (w 0x45c2428393077d 0x7c0f180070ada 0x84c116401b8036 0x17d2003c0070036))) (q (q (w 0x151c0a8401b830a 0x44c33981750952 0x58c254401f830a 0x7fc0c28113020a) (w 0xb4c110837d043a 0x7441bd8038805b 0x78c0718053009a 0xe602f81ab00e2)) (q (w 0x136092802d003d 0x134027c56f0a51 0x8b41c98007052e 0x8d202fc377009b) (w 0x2aa047c32d02c2 0x8d414b8161065a 0x1a2411640bf8302 0x166c0c3832c8183)))) (q (q (q (w 0x16240e7811d02d2 0x7c124821d0396 0x160a06bc0bf000e 0x141c055838106b2) (w 0x41629a84f681ef 0x92406b856f01ed 0x35e00380bf003e 0x121207bc67d0155)) (q (w 0x92429d8071007a 0xf605f84db0036 0xc8c07982690159 0x1d401c806100a6) (w 0x8cc01e800301c6 0x92401f80d701ee 0xe05f84db0036 0x143422e809d0555))) (q (q (w 0x15bc33e821b039e 0x13bc00181870d6a 0x136c00d824909ee 0x4141d88579017e) (w 0x12d405c846d00ce 0x142a001c03b000e 0x73c1eb859b0722 0x8ec11b85070b12)) (q (w 0x924280816500e6 0xe605f84db0036 0x73428386830b05 0xe400181e30d6a) (w 0x2fc26d801b0492 0x734341804c8007 0xe600181e30d6a 0x2aa01dc04d0005)))))))) (q (q (q (q (q (q (q (w 0x204004403d830e 0x147a004c63306b2 0x2401e403f871a 0x2601c82330076) (w 0xec1b980810d19 0x8d40e7821b0072 0x166c01d40098012 0x8dc2c481cf07ae)) (q (w 0x40c00480730476 0x16540ff400982ca 0x17c01cc009017e 0xe001856102ca) (w 0x79400980dd00e9 0x6c016822f0236 0x1a740c28113003e 0x24001803b0072))) (q (q (w 0x2aa001c007017e 0xd9c32381ff058e 0x4ac17d86748013 0x40314013805e) (w 0x18bc227401b8006 0x7e423884f109f2 0xa3c00a8147072e 0x1c0aa823b0172)) (q (w 0x6c06a80030002 0x2400a802f0026 0xd9c323800703fe 0x4e08085348013) (w 0x2e4041818b0475 0x7cc1ef83a70026 0x13dc236844b012e 0x1c00184b50002)))) (q (q (q (w 0x2e435c80348037 0xddc25a823702ee 0x80c11a80070006 0x164200fc4f70012) (w 0x4f2016c17f0106 0x168428283030aee 0xe7428683b10ab6 0x8840ac81610122)) (q (w 0x8ec11a845d0172 0xddc016818b0116 0x141c00384b50002 0x41c00180f90bae) (w 0x6740f1806703c2 0x11b4004801f0036 0x7e0c6808e8037 0x2200dc0090036))) (q (q (w 0xeec27c402f803e 0xab433a810702d6 0x88411a817702be 0xe5c01780ab0972) (w 0xddc00d80e50172 0x2600480070006 0xbc01cc39708e1 0x20a004c01b0012)) (q (w 0x14a200dc0b90b96 0x34c22e402f8012 0x20c05d801b09ce 0xbc00485810172) (w 0x6e00180010896 0xd8a01dc1970181 0x4fc0f08505025e 0x80c0f981f5033a))))) (q (q (q (q (w 0x92404682350b5a 0x25c01781970076 0x13dc00983b10ab6 0x112c00d80090b02) (w 0xc1bb84b50002 0x88c1164013800e 0x9242ab869301c6 0x240098001005e)) (q (w 0x63406040138006 0xbc00480130037 0x7fc015822c8027 0x4c1c985150036) (w 0x13ca015c02f0012 0x118c01581b907d6 0x7fc34982030446 0x145425d84510036))) (q (q (w 0xbc0098393045a 0x400380090b02 0x1fc1e640098006 0xddc1c984bb09f6) (w 0x12d401a84f68027 0x2e40bb85810026 0xddc1e8867d002a 0xae10186268027)) (q (w 0xa3c0ce81ad024d 0x8b432283730bae 0x11b422f84ef00d6 0x4c07d80010896) (w 0xbe00380030012 0x28406382190b79 0x11d425e845309ea 0xbc1c9838d010e)))) (q (q (q (w 0xc00083770026 0x4e00383250012 0xb0c0f082dd06bd 0x19b41aa81cd06ba) (w 0x2410e80150aaa 0xd607d8056805f 0x14bc147802709e9 0x31c050803503fa)) (q (w 0x8b422984fd08ea 0x2407d8001071a 0x1c0018013005e 0x2dc3038302800f) (w 0xd432283710586 0x18bc277402781f6 0x112c11b80b90522 0x37a01ac0030002))) (q (q (w 0x112c28480350436 0x9c27b846d0002 0xc004800708be 0x175a013c013005e) (w 0x117c01381ad092a 0x2407d8003000e 0x177404140078026 0xe4c25a40138172)) (q (w 0x3a013c07f0372 0x429480ab043a 0xe00380090006 0x10ea003c34f0195) (w 0x3aa004c4390726 0x3fc331400f8122 0xd61048004805f 0x1201dc34f0681)))))) (q (q (q (q (q (w 0x84c02c401b8036 0x84c2518046809b 0xc4044844a808f 0xa601484008063) (w 0x14e19681310651 0x15e04186b10019 0x156c2da85b10949 0xebc1d640598b56)) (q (w 0x71c010805d047a 0xe7c03d807d04f6 0x2d420583b30096 0xe7c03e4021852a) (w 0x2d401083b3002e 0x7ac14a80690b0a 0x5241238308802f 0x12e35480c88043))) (q (q (w 0x179a02ec20d0bf9 0x10941a6405f85f6 0xe4c1c6808680c3 0x3a417f4063800a) (w 0x1a4100406781ce 0xd601a850880d7 0xe0a038c213046d 0x4bc0bc407386ba)) (q (w 0x4c4171407581f2 0x138c0f8407b8256 0x6941ea83a90c96 0x114400a844e80fb) (w 0xe342298393072e 0x1741aa866680ff 0x61c0c28181008e 0x3ba02ec2130bce)))) (q (q (q (w 0x5240fd86350042 0x860c382130642 0x11c010817104e5 0x861098235030a) (w 0x1740108145005d 0xb423640218006 0xb61bb83970cb2 0xb425581df01b5)) (q (w 0xe5c253402d86ee 0x1fc225402f8956 0x84c0ab823480bb 0x122407082348103) (w 0x2043c0f90426 0x1a2c04340898042 0x842f380370316 0x224040853100e2))) (q (q (w 0xc84137805e806f 0x5401b8213069e 0x15ac0ce802c80bf 0x5407180a300f6) (w 0x64409a8021029a 0x8dc01b80470bce 0x84c02f80030c02 0x38203dc359005b)) (q (w 0x3ec2f38237008a 0x1ec0b38021005a 0x13da016c0150426 0x11b203dc4f9072e) (w 0x80401c40818402 0x8dc05c81350102 0xddc10985ff0c02 0x840a680150006))))) (q (q (q (q (w 0x179c0bb805f0006 0xe8c04c402d805a 0x2d429f83b3026a 0x6bc0264039821a) (w 0xb4294404d86aa 0x206001814c80bf 0x140c253803908d9 0x1c41bb80b90426)) (q (w 0xe4c04080210006 0x2260cb8234810f 0x21c21d408b8426 0x17e02f802d0116) (w 0x159a043c0390b01 0x11bc28e8017802e 0x10c071809f010e 0xddc05c821300be))) (q (q (w 0xcfc016829100e2 0x110202fc0810042 0x84c02f844d0072 0x8403883770172) (w 0xb425640398102 0xe601c805f8006 0x10da022c0450bcd 0x13ea00bc62f002e)) (q (w 0x112200bc0170c5e 0x27c2c08017085a 0xe416b833f01c6 0xa4402280b900be) (w 0x5e0268035005a 0xdc00b86a9008d 0x14a4001814d0072 0x41098237005a)))) (q (q (q (w 0xe5c31f40178042 0xddc0138015032a 0x9e1bb82010043 0xb6282839700c5) (w 0x8425a838d0151 0xb409f8165000a 0x69c0d081408043 0x76c0ec81090216)) (q (w 0xe61308248806f 0x137400a85570cca 0x1c41164045800a 0x1802023c005008a) (w 0x84c0628239000e 0x8402380ab0a52 0x11e09a80050006 0x8400280170155))) (q (q (w 0x7ec10880e2809b 0x8409a8585033a 0x11c05c8043000a 0x1a2c014405f80f2) (w 0xf0c2e185e70326 0x11c09a8515045a 0x19340f580790086 0x17c002804d0042)) (q (w 0xfe01f85028053 0x164401c810d019e 0x84411a81770326 0x1934014801501c6) (w 0x13402380b9026a 0x1e402180050042 0x13ac1c684d88053 0x13fa021c005002a))))))) (q (q (q (q (w 0xaf202fc517071a 0x112a031c409038a 0x972038c1650002 0xaec0ee812900c6) (w 0x188c28f810d004a 0x39c01a82c5006e 0xd9c192802d0272 0x14026801500be)) (q (w 0x1c4000807e806f 0xa6014800502ca 0x542f381970011 0xcec304405f800a) (w 0x19143118039058a 0x14326822d0d52 0x1c61c6843880c7 0x48411a8037032e))) (q (q (w 0x1340218005041a 0xe201bc4030746 0x18c1608037058e 0x17c11680050c9a) (w 0x8602680210052 0xe2014c0710879 0x842a74037841a 0x342010c0470172)) (q (w 0xc25384ad071a 0x1bc19f4043800a 0x1340218021008f 0x1aaa021c5810043) (w 0x13402180150042 0x83c01b4021800a 0x1740024037800a 0xc0e084a68087)))) (q (q (q (w 0x1bc355404d800a 0x77419f805d809a 0x14e408683c50746 0x734322803f009a) (w 0x5dc0ce822d0072 0x17e002818d0326 0xc256806f0b01 0x17c00a833f000a)) (q (w 0x1602031c0050042 0x59411b80b9004e 0x5dc00b8005002a 0x18c002802100be) (w 0x3a02fc0ab004f 0x2c0a7400f817a 0x32c0628601037a 0x2e00380050006))) (q (q (w 0x1c00580c50375 0x59400280030a52 0x12005c05f004e 0x2e0058027846a) (w 0x17e25a83930975 0x674005820301d9 0xc4011800c80c7 0x14402f80630172)) (q (w 0x187c0db858100aa 0x84c1118221002a 0x2c0e580050006 0x43431d803e801b) (w 0x80c0f780f5045e 0x11c04d045a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425561),(1,1581239),(2,192),(3,76473745663680669208248497),(4,16644177936),(5,128655478382639),(6,1139543212580823087),(7,17833426938439130755080209),(8,132504104591520),(9,132504104402977),(10,139104932995265),(11,16980123835),(13,16644972717),(14,8892366571509669814442),(15,16174817453),(16,15703859243),(17,5111763964347543007405342347116591),(18,108203104088588605979025455),(19,1540272),(20,16912613392),(21,12952510497),(22,1917034),(23,16107618358),(25,1080962878159519856),(26,1982578),(27,138551150207144),(28,138550546104488),(29,1139547611231699154),(30,138551418560687),(31,16913317990),(32,1966110),(33,1245208),(34,136905372426400),(35,3691241495),(37,8892371099849449701553),(38,2064438),(39,136352395395247),(41,16175169705),(43,106115019964449),(44,8458391268877788209022059355234330),(46,16912146455),(47,16644522042),(48,15053101676479338151988),(50,1139543762806513837),(51,199018853261347),(53,16624501118824501647499289),(57,1139531666299519157),(58,8634125667475641458857),(59,133604757184693),(61,1966170),(62,1072109273214080734491128037431),(65,10201727009),(66,9003105606937009897652),(68,132504104698001),(73,76473745663674068514472104),(77,136905507012789),(82,119311240331438),(83,132506654679185),(85,2064624),(87,4949509635950693861877294951555094),(88,626472924476872039954143109290),(98,9335174029561348718773),(102,1139544861915488429),(108,139104933011688),(120,124806650757288),(122,3947873480190435123238),(135,83568722632727),(136,199027308986435),(153,119310770569390),(155,9187564032778806239405),(166,12215058455),(189,12765561280206010277919),(190,27808651527885493341773846),(207,132506923311277),(209,1892581),(219,136351522848936),(221,1089973376620331187),(223,2031706),(233,1121530463339176105),(235,3800277004654618165270),(256,1771099123350495289366),(258,75264524628593670654361794),(275,106114214731921),(278,2064632),(292,98967590600800),(311,1139547611231772903),(352,15705358563),(354,16242262243),(370,15503745190),(381,9335174031211019157681),(403,13651712074081249280050),(415,86),(443,1425454),(462,10551803340134145040406),(464,15089887040847405711394),(467,3514655),(476,3547423),(481,1139516821147631786),(490,3547447),(498,1950088878576943126),(500,3514715),(514,3481959),(520,3481963),(582,12953550897),(594,111829918476942290041921591),(598,16644489270),(601,16980418780),(623,1085496718383251629),(660,2031856),(668,11142297321521979711530),(671,1734183115005916078102),(672,86441553801713007995387935),(696,18136064262251954405949466),(697,18136064257745605194104854),(698,1139547611231699122),(704,2031646),(711,16644882534),(712,1771099121151472033814),(716,132505715417264),(722,3449203),(724,2028404384168011861222355525255174),(729,139104060407989),(730,11585073225236054728730),(732,8412710712439907877058),(733,233649442512938),(736,1292566082363932698),(738,1085497268139204777),(739,136905372786864),(740,106115489833113),(748,136904701657257),(749,10551929453568162258970),(759,70729097265498520244568235),(763,9187505488733100589209),(764,136905372786904),(769,136903694917813),(770,136905372663977),(776,133056746578150),(782,1288077325875019807),(783,851282596369686674),(784,1085497268072095913),(785,136905372786914),(788,34760233285634986286137366),(789,136905574113449),(790,12618090910408166268950),(793,139104932790453),(802,136905574195431),(810,139104933011682),(811,136905574211810),(814,13208386729564038815782),(815,70730536080009972552138919),(828,136905372336297),(831,8744810635517526139046),(842,139104396075184),(846,106115489980585),(851,132506654736553),(852,132506654875817),(853,2064414),(855,199564514902054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1640691,get4 s1640691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1640691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xc625a838d0979 0x1aa401f804703ad 0x6740108005006e 0xe2023c04d0016) (w 0x43410f803f0d52 0x11c01880f50046 0x14006804d0d56 0x2c0e58203033a)) (q (w 0x18ac078400d805a 0x16c1a7803b0582 0x84c110861f0376 0x1400185290156) (w 0x2c00680238396 0x188c04d82c48017 0x1a429f400d85d6 0x11e30e833e8077))) (q (q (w 0x1aac026800500ae 0x11941c6845c80a3 0xf241d3805080ab 0x65c0c685390072) (w 0x1401381770326 0xcba013c04d0042 0xbac311800d0096 0x3c02a400d800a)) (q (w 0xe401480310436 0x5740c98197008a 0x8b400281770466 0x8ec05c8046801f) (w 0x3c0b683c9074e 0x3401f810d004e 0x14116804d0d56 0x874039400d8042)))) (q (q (q (w 0xc6c18c81b704ae 0x3e2598005002a 0x5431085b3036d 0xbb400d800f000a) (w 0x163c17182e505de 0x53429f8107021a 0x840b280010106 0x542c08003095a)) (q (w 0x222007c005001a 0x3c002800d043a 0x10c05c803a804f 0x43400282270476) (w 0x9c0db80a70b1e 0x3c0cb832d0636 0x5425680210b02 0x3e0028003001a))) (q (q (w 0x14110821d036d 0xa60448004804f 0xa402b848d0401 0x12b403480270042) (w 0x1940db85810006 0x1400680150662 0xa60b280010086 0x2ba01dc0170009)) (q (w 0x6fc0db83550026 0xc000801b029a 0x5401d805f0b02 0x5940148035000a) (w 0x3c152800d0016 0xd0c1bd832c8027 0x6c35382c08037 0x1200dc0050326))))) (q (q (q (q (w 0x1abc17f40298d52 0xa42c7810d0576 0x54256802d0616 0x6c01a80050006) (w 0x2c006800f0026 0x3600980530042 0x12d2007c5ef0785 0x1172009c4b9072e)) (q (w 0x92200dc461072e 0x12014c033072e 0xe5c28d40338476 0x25403d403b8a06) (w 0x1040358042808b 0x1411b80b90b92 0x6c0bb800d0042 0x2c0078013008a))) (q (q (w 0x11e006800502ca 0x11c0fb85bb07b9 0x5dc0108013034a 0x3c0068007006a) (w 0x8d400281650016 0x14001802f000a 0xc0174007801a 0x24a007c005001a)) (q (w 0x11e2ba834f03a6 0x12e272839709b5 0xec15d83270049 0xf6c20285a50bb2) (w 0xb140d281f107ba 0xa407e8047006a 0x2c010802d0026 0x8741108203001a)))) (q (q (q (w 0x3c00280070426 0x1aa003c00d0a52 0x1c055400b8186 0xa940be4007801a) (w 0x180c102400d80b2 0x97c18a85b8801f 0xd641b883810706 0xfa010c005043a)) (q (w 0x134083810d05c6 0x13da012c005002a 0x1aaa028c4fd071a 0x2e400a80538b22) (w 0x15e00281cf046e 0x16626d838d09d9 0xe41a883130c21 0xbac17b800f04ae))) (q (q (w 0x5402c800705ea 0x137a007c00505aa 0xdd202dc005031a 0x9402b400f801e) (w 0x5dc0c9806d0072 0x17dc02d832f0086 0x1c19f800f06da 0x1400a8059009a)) (q (w 0x594052400f85aa 0x960078251049a 0x17e401f810d00a5 0x5dc11b80b9009a) (w 0x5419f805d046a 0xe40e78025000a 0x12012c005002a 0x1712029c251026e)))))) (q (q (q (q (q (w 0xc44029802505ee 0x5402c8007001e 0x961b8800f800a 0xdc0e882850149) (w 0x7740ce81a50062 0x59431683f307aa 0x3c322803f021a 0xbdc01c82f5009a)) (q (w 0x941478005002a 0x101c0ce83e480a7 0xae413e82d9068a 0x4340b28657014a) (w 0x1340078645007e 0xbd41738005002a 0x14c028403f804a 0x1400a803f006a))) (q (q (w 0xbd4099403f867e 0xcfa028c165004a 0xfc02885f7021e 0x1400a8059009a) (w 0x3c1b9802505a2 0x3e0038005033e 0x18cc1ba81310051 0x5ec02040258156)) (q (w 0x9c4252841f07d2 0xe1401a82a500f6 0x33418b8349069e 0xcfc003802f0442) (w 0x2ac00b80130006 0x3201fc00f000a 0xec404b806f04e2 0x9bc17d400d8a82)))) (q (q (q (w 0x34015857280a3 0x694002806f012e 0xd419f810d0082 0x5c009800700a2) (w 0xc007802f0156 0xae416f402b800a 0xa403681310c52 0x414780210086)) (q (w 0xac01d81a3004a 0x5940288035034a 0xcfc003804b005e 0x2ac00b80130006) (w 0x86007803f000a 0xbc006c00d0081 0x8ec05c8003067e 0x2ac00b80130042))) (q (q (w 0x96007807b000a 0x101c1dc85410081 0xae4173810d05b2 0x9bc32a80d90076) (w 0x8ec05c8025006a 0x1c017807b0042 0x5c0098003067e 0x3e00780050156)) (q (w 0x160400580010085 0x5dc00184ad02ca 0x4d434a81970012 0x14a41878005060e) (w 0x6003800f045a 0x14000804f06ed 0x1a740628028800f 0x5400083770302))))) (q (q (q (q (w 0x1411a8005000e 0x2e4006833e8013 0x8d40288035046e 0x1ec001802f0012) (w 0x4c0028007002a 0x140038015002e 0x2634a8528800f 0x2e41d380b30081)) (q (w 0x88c00d80450476 0x5400382130026 0x9bc058400b800a 0x16d40fa8035026a) (w 0x6c022800b07be 0x2400a802f0026 0x84c11182030006 0x41bb8005000e))) (q (q (w 0x61c0c280288013 0x41bb80090017 0x14003821d0442 0x400583768013) (w 0x14003821d0442 0x1240e485a88017 0xb2400c81430276 0x19c0888339066a)) (q (w 0x169432e82db05fe 0xf741ed84050822 0x80c2da85710ae6 0x694083830b0246) (w 0x4542c7802d0576 0x14a403a832b0cfe 0x2c00480050426 0x1c013800106ee)))) (q (q (q (w 0x11cc0488462801b 0x88c202865d06d6 0x182007c005000e 0xb341b481c90742) (w 0xcd4073813b04f2 0xf7420e81f10672 0x1c1018379001e 0xa7c0df400f8576)) (q (w 0x104c21082fd0672 0xaec006800f00fa 0x48c0168203034a 0x4542c781070616) (w 0x14a403a832b0cfe 0x2c00480050426 0x1c013800106ee 0x340428034801b))) (q (q (w 0xcac33f865f06fa 0x2c294802700ea 0x2400083770442 0x1c001821d0426) (w 0x176c19f400d800a 0x16d41ef83a70082 0x2c01980b90406 0xa407e8047006a)) (q (w 0x3400a80230442 0x140048007043a 0x3400a801b008a 0x2600280070446) (w 0xc2568015005d 0x4a004c009000a 0x1c1098009002a 0x84c004805f000a))))))) (q (q (q (q (w 0x8b4003c005000e 0x401e83768013 0x2aa005c007000a 0xc00e400d800e) (w 0x140008377030e 0xddc0c380090b8e 0x1c05580050002 0xddc00880048007)) (q (w 0x7c002400f8002 0xe2009c00d0023 0x8d41b98605039e 0x340c38009000e) (w 0x56002800106ee 0x7c41ef83a70c39 0x2e40018135034a 0x5e003800f009a))) (q (q (w 0x5200cc679006d 0x1c00c40138026 0x41bb8005030e 0x1dc01c40158012) (w 0x44197823505ee 0x142cc829d04fa 0x260048013000e 0xc404885c10739)) (q (w 0x8d402a8203002a 0x13435580dd00de 0x3400780090172 0xcfc0018135000e) (w 0x1aaa001c00b000a 0x54018833f002e 0x1c00282350406 0x1c0558003006a)))) (w 0x41bb8007007a 0xa 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h59 h61 h64 h92 h99 h101 h103 h104 h119
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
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
  have u55 := (R u64 (R u63 Z3234 63) 64)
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
  have good : Claims4 f s1640691 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1499 u95 95) u125 125),Z3765,(R (R u1 Z18 1) u2 2)⟩,⟨Z598,(R u98 Z2154 98),Z3992,Z598⟩,⟨(R u82 Z912 82),(R (R Z2726 u55 55) u61 61),(R Z4134 u112 112),(R u82 Z912 82)⟩,⟨Z1210,(R (R Z3225 u125 125) u128 128),Z1210,Z1210⟩⟩,⟨⟨Z159,Z1541,Z3841,Z159⟩,⟨Z698,(R (R Z2299 u47 47) u61 61),Z4035,Z698⟩,⟨Z967,Z2802,Z4158,Z967⟩,⟨Z1239,Z3328,Z1239,Z1239⟩⟩,⟨⟨(R (R u71 Z347 71) u79 79),(R u34 (R u1 Z1668 1) 34),(R Z3919 u79 79),(R (R u71 Z347 71) u79 79)⟩,⟨Z781,Z2537,Z4066,Z781⟩,⟨Z1039,(R (R Z2959 u123 123) u125 125),Z1039,Z1039⟩,⟨Z1287,Z3496,Z1287,Z1287⟩⟩,⟨⟨Z491,(R u98 Z1841 98),Z3957,Z491⟩,⟨Z820,(R (R Z2642 u119 119) u123 123),Z4093,Z820⟩,⟨(R u82 Z1120 82),Z3013,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z3596,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1506,Z3794,(R u65 Z27 65)⟩,⟨(R Z615 u92 92),(R u98 Z2163 98),Z4008,(R Z615 u92 92)⟩,⟨Z922,(R (R (R Z2752 u101 101) u119 119) u125 125),(R Z4138 u112 112),Z922⟩,⟨Z1218,(R u64 (R u63 Z3265 63) 64),Z1218,Z1218⟩⟩,⟨⟨Z194,Z1547,Z3866,Z194⟩,⟨Z720,Z2333,Z4043,Z720⟩,⟨(R u18 Z985 18),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4163,(R u18 Z985 18)⟩,⟨Z1262,Z3339,Z1262,Z1262⟩⟩,⟨⟨(R u1 Z421 1),(R u34 (R Z1729 u2 2) 34),(R Z3930 u109 109),(R u1 Z421 1)⟩,⟨Z785,(R u34 (R u18 Z2557 18) 34),Z4071,Z785⟩,⟨Z1064,Z2965,Z1064,Z1064⟩,⟨(R u18 Z1303 18),Z3542,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z518,(R u98 Z1948 98),(R Z3966 u79 79),Z518⟩,⟨(R u18 (R u1 Z840 1) 18),Z2673,Z4100,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),(R u64 Z3084 64),(R (R (R Z1153 u7 7) u31 31) u55 55),(R (R (R Z1153 u7 7) u31 31) u55 55)⟩,⟨Z1402,Z3639,Z1402,Z1402⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1529,Z3806,(R u65 Z31 65)⟩,⟨Z621,Z2229,Z4016,Z621⟩,⟨Z937,Z2782,Z4146,Z937⟩,⟨Z1225,(R u64 (R u63 Z3269 63) 64),Z1225,Z1225⟩⟩,⟨⟨(R u65 Z237 65),(R Z1627 u31 31),Z3896,(R u65 Z237 65)⟩,⟨(R (R Z747 u31 31) u47 47),Z2375,Z4050,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1009 82),Z2912,Z4167,(R u82 Z1009 82)⟩,⟨Z1273,Z3462,Z1273,Z1273⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1739 98),Z3938,(R u65 Z440 65)⟩,⟨Z791,(R u98 (R u82 Z2583 82) 98),Z4075,Z791⟩,⟨Z1074,Z2994,Z1074,Z1074⟩,⟨(R Z1337 u92 92),Z3577,(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨Z541,Z2076,(R Z3977 u79 79),Z541⟩,⟨(R u82 (R u65 Z866 65) 82),Z2681,(R Z4120 u107 107),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u71 Z1158 71),(R (R (R Z3119 u92 92) u123 123) u128 128),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3722,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1536,Z3835,(R u1 Z103 1)⟩,⟨Z650,Z2265,Z4027,Z650⟩,⟨Z952,Z2793,Z4152,Z952⟩,⟨Z1229,(R u64 (R u63 Z3273 63) 64),Z1229,Z1229⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1656 u95 95) u128 128),(R Z3909 u112 112),(R Z296 u66 66)⟩,⟨Z777,Z2488,Z4061,Z777⟩,⟨Z1027,(R (R Z2938 u59 59) u61 61),Z1027,Z1027⟩,⟨Z1282,Z3467,Z1282,Z1282⟩⟩,⟨⟨(R u65 Z450 65),Z1754,Z3946,(R u65 Z450 65)⟩,⟨Z797,(R (R Z2616 u55 55) u59 59),(R Z4085 u112 112),Z797⟩,⟨(R u82 Z1107 82),Z3004,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3591,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z565,(R u34 Z2125 34),Z3984,Z565⟩,⟨(R u82 Z906 82),Z2693,(R Z4129 u109 109),(R u82 Z906 82)⟩,⟨Z1185,Z3177,Z1185,Z1185⟩,⟨Z1478,Z3739,Z1478,Z1478⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1500,Z3787,(R u65 Z24 65)⟩,⟨Z604,(R u98 Z2157 98),(R Z3999 u112 112),Z604⟩,⟨(R u82 Z914 82),(R (R (R Z2747 u101 101) u119 119) u125 125),(R Z4135 u112 112),(R u82 Z914 82)⟩,⟨Z1212,(R (R Z3226 u125 125) u128 128),Z1212,Z1212⟩⟩,⟨⟨Z184,Z1542,Z3848,Z184⟩,⟨Z701,(R (R Z2300 u47 47) u61 61),Z4037,Z701⟩,⟨Z970,Z2805,Z4160,Z970⟩,⟨Z1247,Z3333,Z1247,Z1247⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1669 1) 34),Z3923,Z353⟩,⟨Z782,Z2538,(R Z4068 u107 107),Z782⟩,⟨Z1043,(R (R Z2960 u123 123) u125 125),Z1043,Z1043⟩,⟨Z1288,Z3538,Z1288,Z1288⟩⟩,⟨⟨Z497,Z1872,Z3959,Z497⟩,⟨(R (R Z825 u79 79) u112 112),(R (R (R Z2645 u99 99) u119 119) u123 123),Z4094,(R (R Z825 u79 79) u112 112)⟩,⟨(R u82 Z1121 82),Z3015,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z3619,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1510,Z3799,(R u65 Z28 65)⟩,⟨(R Z616 u92 92),(R (R Z2193 u47 47) u59 59),Z4010,(R Z616 u92 92)⟩,⟨Z934,Z2753,(R Z4139 u112 112),Z934⟩,⟨Z1222,(R u64 (R u63 Z3266 63) 64),Z1222,Z1222⟩⟩,⟨⟨(R Z218 u7 7),Z1549,Z3868,(R Z218 u7 7)⟩,⟨Z721,Z2339,Z4046,Z721⟩,⟨(R u82 Z997 82),(R (R Z2907 u119 119) u128 128),Z4164,(R u82 Z997 82)⟩,⟨Z1264,Z3366,Z1264,Z1264⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1731 98),(R Z3931 u112 112),(R u1 Z426 1)⟩,⟨Z786,(R u34 (R u18 Z2560 18) 34),Z4072,Z786⟩,⟨Z1069,Z2966,Z1069,Z1069⟩,⟨(R u82 Z1319 82),Z3543,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z519,(R u98 Z1950 98),(R (R Z3970 u79 79) u107 107),Z519⟩,⟨(R u82 (R u65 Z859 65) 82),Z2678,Z4101,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),(R u64 Z3089 64),(R (R (R Z1154 u7 7) u31 31) u55 55),(R (R (R Z1154 u7 7) u31 31) u55 55)⟩,⟨Z1404,Z3642,Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1530,Z3809,(R u65 Z32 65)⟩,⟨Z622,Z2230,Z4019,Z622⟩,⟨Z948,Z2783,Z4148,Z948⟩,⟨Z1226,(R u64 (R u63 Z3270 63) 64),Z1226,Z1226⟩⟩,⟨⟨Z249,Z1646,(R Z3897 u79 79),Z249⟩,⟨(R (R (R Z748 u7 7) u31 31) u47 47),(R (R Z2377 u109 109) u112 112),Z4052,(R (R (R Z748 u7 7) u31 31) u47 47)⟩,⟨(R u82 Z1012 82),(R (R Z2933 u59 59) u61 61),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1274,Z3463,Z1274,Z1274⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1740 98),Z3939,(R u65 Z443 65)⟩,⟨Z792,(R u98 (R u82 Z2586 82) 98),Z4076,Z792⟩,⟨Z1076,Z2995,Z1076,Z1076⟩,⟨Z1341,Z3578,Z1341,Z1341⟩⟩,⟨⟨Z546,Z2077,(R Z3979 u79 79),Z546⟩,⟨(R u18 (R Z900 u2 2) 18),Z2682,(R Z4122 u107 107),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u71 Z1161 71),(R (R (R Z3120 u92 92) u123 123) u128 128),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3724,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1538,Z3837,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z666 u79 79) u109 109),Z2269,Z4030,(R (R Z666 u79 79) u109 109)⟩,⟨Z960,Z2794,Z4154,Z960⟩,⟨Z1231,(R u64 (R u63 Z3274 63) 64),Z1231,Z1231⟩⟩,⟨⟨(R u103 (R u71 Z336 71) 103),(R (R (R Z1657 u92 92) u95 95) u128 128),Z3916,(R u103 (R u71 Z336 71) 103)⟩,⟨Z778,Z2499,Z4063,Z778⟩,⟨Z1032,Z2946,Z1032,Z1032⟩,⟨Z1283,Z3488,Z1283,Z1283⟩⟩,⟨⟨(R u65 Z452 65),(R Z1769 u39 39),(R Z3951 u109 109),(R u65 Z452 65)⟩,⟨Z814,(R (R Z2620 u55 55) u59 59),(R Z4086 u112 112),Z814⟩,⟨(R u82 Z1109 82),Z3007,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3593,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z588,(R u34 Z2126 34),Z3986,Z588⟩,⟨(R u82 Z907 82),Z2696,(R Z4131 u109 109),(R u82 Z907 82)⟩,⟨Z1188,Z3220,Z1188,Z1188⟩,⟨(R (R Z1495 u95 95) u125 125),Z3741,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1501,Z3789,(R u65 Z25 65)⟩,⟨(R Z612 u92 92),(R u98 Z2158 98),(R Z4000 u112 112),(R Z612 u92 92)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2748 u119 119) u125 125),(R Z4136 u112 112),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1213,(R (R Z3227 u125 125) u128 128),Z1213,Z1213⟩⟩,⟨⟨Z185,Z1545,Z3849,Z185⟩,⟨Z713,Z2329,(R Z4039 u107 107),Z713⟩,⟨(R u18 Z981 18),Z2859,Z4161,(R u18 Z981 18)⟩,⟨Z1248,Z3335,Z1248,Z1248⟩⟩,⟨⟨(R u71 Z387 71),(R u98 (R u65 Z1694 65) 98),Z3925,(R u71 Z387 71)⟩,⟨Z783,Z2539,(R Z4069 u109 109),Z783⟩,⟨Z1051,(R (R Z2961 u123 123) u125 125),Z1051,Z1051⟩,⟨(R u18 Z1290 18),Z3539,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z498,Z1905,Z3960,Z498⟩,⟨(R (R Z827 u79 79) u112 112),(R (R (R Z2646 u99 99) u119 119) u123 123),Z4096,(R (R Z827 u79 79) u112 112)⟩,⟨Z1129,Z3016,Z1129,Z1129⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z3620,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1527,Z3803,(R u65 Z29 65)⟩,⟨(R Z617 u92 92),(R (R Z2195 u47 47) u59 59),Z4012,(R Z617 u92 92)⟩,⟨Z935,Z2779,(R Z4140 u112 112),Z935⟩,⟨Z1223,(R u64 (R u63 Z3267 63) 64),Z1223,Z1223⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1550,Z3875,(R u71 (R u65 Z231 65) 71)⟩,⟨Z722,Z2345,Z4048,Z722⟩,⟨(R u82 Z999 82),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4165,(R u82 Z999 82)⟩,⟨Z1265,Z3412,Z1265,Z1265⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1735 98),Z3934,(R u65 Z434 65)⟩,⟨Z787,(R u34 (R u18 Z2561 18) 34),Z4073,Z787⟩,⟨Z1070,Z2991,Z1070,Z1070⟩,⟨(R u82 Z1323 82),Z3574,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z522,Z2064,(R (R Z3972 u79 79) u112 112),Z522⟩,⟨(R u82 (R u65 Z862 65) 82),Z2679,Z4102,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z3111,(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨Z1420,Z3718,Z1420,Z1420⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1533,Z3817,(R (R u65 Z34 65) u66 66)⟩,⟨Z628,Z2233,Z4021,Z628⟩,⟨Z950,Z2787,Z4150,Z950⟩,⟨Z1227,(R u64 (R u63 Z3271 63) 64),Z1227,Z1227⟩⟩,⟨⟨Z261,(R (R (R Z1654 u92 92) u95 95) u128 128),Z3903,Z261⟩,⟨(R (R (R Z749 u7 7) u31 31) u47 47),(R u64 Z2447 64),(R Z4056 u112 112),(R (R (R Z749 u7 7) u31 31) u47 47)⟩,⟨Z1023,(R (R Z2934 u59 59) u61 61),Z1023,Z1023⟩,⟨Z1277,Z3464,Z1277,Z1277⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1742 98),(R Z3940 u79 79),(R u65 Z446 65)⟩,⟨Z795,(R u98 (R u82 Z2587 82) 98),Z4077,Z795⟩,⟨(R u18 Z1077 18),Z2998,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1344,Z3579,Z1344,Z1344⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z2083,(R Z3980 u79 79),(R (R Z560 u79 79) u107 107)⟩,⟨(R u82 Z901 82),Z2690,(R Z4123 u107 107),(R u82 Z901 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z3122 u92 92) u123 123) u128 128),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3735,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1539,Z3839,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z2271 u107 107) u112 112),Z4032,(R (R Z670 u79 79) u109 109)⟩,⟨Z961,Z2795,Z4156,Z961⟩,⟨Z1235,Z3317,Z1235,Z1235⟩⟩,⟨⟨(R u103 (R u71 Z342 71) 103),(R u34 (R u1 Z1663 1) 34),Z3917,(R u103 (R u71 Z342 71) 103)⟩,⟨Z779,Z2511,Z4064,Z779⟩,⟨Z1037,Z2947,Z1037,Z1037⟩,⟨Z1285,Z3489,Z1285,Z1285⟩⟩,⟨⟨(R Z484 u2 2),(R u34 Z1802 34),(R Z3952 u112 112),(R Z484 u2 2)⟩,⟨Z815,Z2624,Z4090,Z815⟩,⟨(R u82 Z1113 82),Z3010,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3594,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z590,(R u98 Z2145 98),Z3987,Z590⟩,⟨(R u82 Z909 82),(R (R Z2721 u55 55) u61 61),(R Z4132 u109 109),(R u82 Z909 82)⟩,⟨Z1190,Z3221,Z1190,Z1190⟩,⟨(R (R Z1496 u95 95) u125 125),Z3756,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1503,Z3792,(R u65 Z26 65)⟩,⟨(R Z614 u92 92),(R u98 Z2160 98),Z4006,(R Z614 u92 92)⟩,⟨Z917,(R (R (R Z2750 u101 101) u119 119) u125 125),(R Z4137 u112 112),Z917⟩,⟨Z1217,(R Z3229 u128 128),Z1217,Z1217⟩⟩,⟨⟨(R Z190 u66 66),Z1546,Z3861,(R Z190 u66 66)⟩,⟨Z719,Z2332,(R Z4041 u112 112),Z719⟩,⟨(R u18 Z983 18),Z2898,Z4162,(R u18 Z983 18)⟩,⟨Z1251,Z3337,Z1251,Z1251⟩⟩,⟨⟨Z396,(R u98 (R u65 Z1695 65) 98),(R Z3929 u107 107),Z396⟩,⟨Z784,(R u34 (R u18 Z2551 18) 34),(R Z4070 u112 112),Z784⟩,⟨Z1058,(R (R Z2964 u123 123) u125 125),Z1058,Z1058⟩,⟨(R u18 Z1296 18),Z3540,(R u18 Z1296 18),(R u18 Z1296 18)⟩⟩,⟨⟨Z512,(R u34 Z1911 34),(R Z3964 u79 79),Z512⟩,⟨(R u18 (R u1 Z836 1) 18),Z2647,Z4098,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),Z3071,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1397,Z3632,Z1397,Z1397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1528,Z3805,(R u65 Z30 65)⟩,⟨Z618,Z2223,Z4014,Z618⟩,⟨Z936,Z2781,Z4144,Z936⟩,⟨Z1224,(R u64 (R u63 Z3268 63) 64),Z1224,Z1224⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1551,Z3895,(R u71 (R u65 Z232 65) 71)⟩,⟨Z723,Z2374,Z4049,Z723⟩,⟨(R u82 Z1000 82),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4166,(R u82 Z1000 82)⟩,⟨Z1268,Z3434,Z1268,Z1268⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1736 98),Z3936,(R u65 Z437 65)⟩,⟨Z790,(R u98 (R u82 Z2577 82) 98),Z4074,Z790⟩,⟨Z1072,Z2992,Z1072,Z1072⟩,⟨(R u82 Z1332 82),Z3575,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z531,Z2065,(R Z3975 u79 79),Z531⟩,⟨(R u82 (R u65 Z864 65) 82),Z2680,(R (R Z4115 u107 107) u112 112),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1156,(R (R Z3118 u123 123) u128 128),Z1156,Z1156⟩,⟨Z1447,Z3719,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1535,Z3830,(R u1 Z92 1)⟩,⟨Z634,Z2242,(R Z4025 u112 112),Z634⟩,⟨Z951,Z2788,Z4151,Z951⟩,⟨Z1228,(R u64 (R u63 Z3272 63) 64),Z1228,Z1228⟩⟩,⟨⟨Z282,(R (R (R Z1655 u92 92) u95 95) u128 128),(R Z3908 u109 109),Z282⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R u64 Z2454 64),Z4058,(R (R (R Z750 u7 7) u31 31) u47 47)⟩,⟨Z1025,(R (R Z2935 u59 59) u61 61),Z1025,Z1025⟩,⟨Z1280,Z3465,Z1280,Z1280⟩⟩,⟨⟨(R u65 Z449 65),(R u98 (R Z1745 u66 66) 98),Z3945,(R u65 Z449 65)⟩,⟨Z796,Z2594,Z4078,Z796⟩,⟨(R u82 Z1103 82),Z3003,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3582,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),(R (R Z2112 u107 107) u109 109),Z3982,(R (R Z564 u79 79) u107 107)⟩,⟨(R u82 Z903 82),Z2691,(R (R Z4124 u109 109) u112 112),(R u82 Z903 82)⟩,⟨Z1182,(R (R Z3123 u92 92) u128 128),Z1182,Z1182⟩,⟨(R (R Z1473 u31 31) u61 61),Z3737,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1540,Z3840,(R u65 Z128 65)⟩,⟨Z671,Z2294,Z4033,Z671⟩,⟨Z966,Z2799,Z4157,Z966⟩,⟨Z1236,Z3325,Z1236,Z1236⟩⟩,⟨⟨(R u103 (R u71 Z345 71) 103),(R u34 (R u1 Z1666 1) 34),Z3918,(R u103 (R u71 Z345 71) 103)⟩,⟨Z780,Z2525,Z4065,Z780⟩,⟨Z1038,Z2948,Z1038,Z1038⟩,⟨Z1286,Z3495,Z1286,Z1286⟩⟩,⟨⟨Z486,(R u98 Z1839 98),Z3956,Z486⟩,⟨Z817,(R (R (R Z2641 u99 99) u119 119) u123 123),Z4092,Z817⟩,⟨(R u82 Z1115 82),Z3012,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1381,Z3595,Z1381,Z1381⟩⟩,⟨⟨Z595,(R u98 Z2148 98),Z3988,Z595⟩,⟨(R u82 Z910 82),(R (R Z2722 u55 55) u61 61),(R Z4133 u112 112),(R u82 Z910 82)⟩,⟨Z1192,(R (R Z3224 u125 125) u128 128),Z1192,Z1192⟩,⟨(R (R Z1497 u95 95) u125 125),Z3763,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
