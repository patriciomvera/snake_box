import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2076534 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 12214362166) (lf 548871) (lf 548871)) (lf 35737416622097) (lf 51133398278171) (lf 3162411)) (node (node (lf 5570256915) (lf 827478) (lf 5570256915) (lf 5570256915)) (lf 100617260679318) (lf 13208364209916567371814) (lf 3490145)) (node (lf 121508719763613) (lf 1135012671898681500) (lf 7449960495) (lf 9663963152)) (node (lf 127005338443943) (lf 62128917192777) (lf 66528306077785) (lf 12482723870))) (node (node (node (lf 4764803079) (lf 12482953274) (lf 4764803079) (lf 4764803079)) (lf 132503030800529) (lf 68725987057741) (lf 3359035)) (node (node (lf 117108525703317) (lf 16912449626) (lf 117108525703317) (lf 117108525703317)) (lf 16711491737) (lf 108807751456828358694338600) (lf 3391851)) (node (lf 18144022470673) (lf 1728707) (lf 13577312605488510795824) (lf 133050571571216)) (node (lf 1384615) (lf 133055068520594) (lf 1711436585126035516) (lf 11678277678))) (node (node (node (lf 5033517067) (lf 12885729344) (lf 5033517067) (lf 5033517067)) (lf 133603213615283) (lf 1585320401323098144) (lf 3227973)) (node (node (lf 100065692762246) (lf 16643981413) (lf 100065692762246) (lf 100065692762246)) (lf 103916399648939) (lf 61030211084331) (lf 3391859)) (node (lf 88521223381137) (lf 56630687899719) (lf 134156727894226) (lf 10201374744)) (node (lf 129204361715851) (lf 16443482325) (lf 3326211) (lf 1335392))) (node (node (node (lf 1187975) (lf 1597541) (lf 1187975) (lf 1187975)) (lf 7852236853) (lf 958565) (lf 3359063)) (node (node (lf 32437673615379) (lf 136355683172466) (lf 32437673615379) (lf 32437673615379)) (lf 68723839311925) (lf 68727060930667) (lf 3375485)) (node (lf 434217) (lf 58829979607051) (lf 139104933028083) (lf 13087506460)) (node (lf 61026049810471) (lf 66526963769431) (lf 3490073) (lf 105564793733166)))) (node (node (node (node (lf 1138823) (lf 12214599734) (lf 1138823) (lf 1138823)) (lf 62126769446957) (lf 1558296054712647706) (lf 3440943)) (node (node (lf 10403111059) (lf 16107044950) (lf 10403111059) (lf 10403111059)) (lf 12953510057) (lf 15571149026) (lf 3195235)) (node (lf 8117288054694580748428) (lf 175926223011872) (lf 62129856946281) (lf 102264245534736)) (node (lf 127005875364007) (lf 1728595) (lf 1693419988130267224) (lf 704542))) (node (node (node (lf 1237127) (lf 15369453626) (lf 1237127) (lf 1237127)) (lf 1080969475564830864) (lf 105181121517887267174711324) (lf 3522875)) (node (node (lf 47830433718279) (lf 15704342624) (lf 47830433718279) (lf 47830433718279)) (lf 1116992775226982552) (lf 132506789404841) (lf 3309933)) (node (lf 35736342749209) (lf 630857) (lf 16175169712) (lf 10200793112)) (node (lf 1908905) (lf 7852433491) (lf 139104597410012) (lf 12483584058))) (node (node (node (lf 11476770955) (lf 131954281152576) (lf 11476770955) (lf 11476770955)) (lf 133602945163411) (lf 63229100089443) (lf 3162439)) (node (node (lf 10330573015638421438472) (lf 128658296356966) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 103366643761306) (lf 61030076604459) (lf 3277173)) (node (lf 88521156264080) (lf 5436416071) (lf 133605831098546) (lf 131951596797976)) (node (lf 1053937981793255562) (lf 48934106587159) (lf 3514795) (lf 15436374118))) (node (node (node (lf 1187857) (lf 15704342595) (lf 1187857) (lf 1187857)) (lf 16443154611) (lf 2007269) (lf 3539287)) (node (lf 50031738740763) (lf 106115557187765) (lf 110016824881924623227781164) (lf 3506557)) (node (lf 1482915) (lf 6241755211) (lf 139104664576181) (lf 10469810204)) (node (lf 1360147563827028006) (lf 66526426882073) (lf 3408159) (lf 11677679662)))) (node (node (node (node (lf 1204363) (lf 128655075131446) (lf 1204363) (lf 1204363)) (lf 106114751783081) (lf 53332555817045) (lf 3277107)) (node (node (lf 14161240211) (lf 786522) (lf 14161240211) (lf 14161240211)) (lf 16711606441) (lf 1908841) (lf 3342691)) (node (lf 8117414157133615890572) (lf 12953559201) (lf 62129856913457) (lf 9664380944)) (node (lf 8486322021408760414342) (lf 63228026216531) (lf 16712114393) (lf 1875998))) (node (node (node (lf 40133852274697) (lf 133053390143546) (lf 40133852274697) (lf 40133852274697)) (lf 32439284424723) (lf 138553297895628) (lf 3408193)) (node (node (lf 47832446984211) (lf 16912449632) (lf 47832446984211) (lf 47832446984211)) (lf 33539064487979) (lf 136905372803241) (lf 3244399)) (node (lf 53330676293663) (lf 1745091) (lf 1666395641519816786) (lf 100065759117336)) (node (lf 58827831894059) (lf 7852499029) (lf 1139544861982818492) (lf 1597475))) (node (node (node (lf 15944059559947) (lf 704579) (lf 15944059559947) (lf 15944059559947)) (lf 8929043885775664726162) (lf 133606435250403) (lf 3162443)) (node (node (lf 7969714099905612644488) (lf 138553901154406) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738222026797) (lf 13355929156955920744490) (lf 3375481)) (node (lf 319523) (lf 5436416009) (lf 66528306159669) (lf 10469228572)) (node (lf 7315234859) (lf 1540279456911474710) (lf 3457291) (lf 16107462768))) (node (node (node (lf 1543675923) (lf 16241279043) (lf 1543675923) (lf 1543675923)) (lf 1499191) (lf 61029942616135) (lf 3490139)) (node (lf 102814874558603) (lf 139100906021045) (lf 139104396091597) (lf 3408255)) (node (lf 125356406538402) (lf 5436448781) (lf 136905641074869) (lf 131951865233436)) (node (lf 11879702695) (lf 53332287234073) (lf 3522847) (lf 126455514972206)))) (node (node (node (node (lf 1597587) (lf 138550679928886) (lf 1597587) (lf 1597587)) (lf 132504104607919) (lf 68725718605901) (lf 3424567)) (node (node (lf 46731190542357) (lf 15704342618) (lf 46731190542357) (lf 46731190542357)) (lf 16711590041) (lf 66527500754985) (lf 3539303)) (node (lf 157232310509590) (lf 581699) (lf 62129722499121) (lf 15369109520)) (node (lf 3288670217) (lf 102158438002440724053245970) (lf 68727329235005) (lf 16241279006))) (node (node (node (lf 110511187435657) (lf 13087801408) (lf 110511187435657) (lf 110511187435657)) (lf 92487031319405306755432466) (lf 53332555800657) (lf 3522881)) (node (node (lf 84023517438318590189256710) (lf 16107044965) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1414163272303001642) (lf 9150666052578913616040) (lf 3457393)) (node (lf 53330676293661) (lf 1745101) (lf 134706483716307) (lf 13087473688)) (node (lf 90068884478223274941366282) (lf 14832804051) (lf 3227907) (lf 1335382))) (node (node (node (lf 112159850864778) (lf 786499) (lf 112159850864778) (lf 112159850864778)) (lf 4094074931) (lf 1876069) (lf 3211601)) (node (node (lf 32437673631771) (lf 138554169589866) (lf 32437673631771) (lf 32437673631771)) (lf 68723570860085) (lf 129758144512170) (lf 3506553)) (node (lf 1368227) (lf 14564270217) (lf 68727597867061) (lf 100066027552796)) (node (lf 1433647) (lf 53332287348821) (lf 3277079) (lf 16912449571))) (node (node (node (lf 1812127763) (lf 16912449603) (lf 1812127763) (lf 1812127763)) (lf 170427993604118) (lf 61029808365607) (lf 3318163)) (node (lf 85837127663781805736280084) (lf 139101174472861) (lf 7584211051) (lf 3539327)) (node (lf 30239724199943) (lf 15906480269) (lf 9150688575524852891828) (lf 286750)) (node (lf 35737416622125) (lf 136354006204616) (lf 3260709) (lf 136351119769646))))) (node (node (node (node (node (lf 155659) (lf 13087719478) (lf 155659) (lf 155659)) (lf 62126769446959) (lf 51133398212635) (lf 3309867)) (node (node (lf 5570453523) (lf 1876054) (lf 5570453523) (lf 5570453523)) (lf 12953510069) (lf 13208364209916567142438) (lf 3514795)) (node (lf 121506572181645) (lf 1581121) (lf 7449927727) (lf 10939924496)) (node (lf 127005875314855) (lf 53331750363153) (lf 1693419988130267224) (lf 12885426206))) (node (node (node (lf 2617434119) (lf 12482986042) (lf 2617434119) (lf 2617434119)) (lf 132504104607889) (lf 53332555702301) (lf 3391803)) (node (node (lf 1237015) (lf 827488) (lf 1237015) (lf 1237015)) (lf 864791196094234776) (lf 108807751488355205353373736) (lf 3457387)) (node (lf 35736342749213) (lf 1859779) (lf 132507057856689) (lf 136349106503696)) (node (lf 15637749927) (lf 1744981) (lf 139104664527069) (lf 12214255651))) (node (node (node (lf 9814001136677395988491) (lf 15369502784) (lf 9814001136677395988491) (lf 9814001136677395988491)) (lf 133602810945683) (lf 1585320401323032608) (lf 3260741)) (node (node (lf 1253401) (lf 16644874360) (lf 1253401) (lf 1253401)) (lf 102816351084699) (lf 59930565173323) (lf 3424627)) (node (lf 106113677893785) (lf 56630687883271) (lf 134156727894194) (lf 15369175064)) (node (lf 129205167022219) (lf 14832803989) (lf 3350935) (lf 1335397))) (node (node (node (lf 1433745) (lf 1876163) (lf 1433745) (lf 1433745)) (lf 7852171285) (lf 1876195) (lf 3408215)) (node (node (lf 50029859659795) (lf 138554706460786) (lf 50029859659795) (lf 50029859659795)) (lf 68723839311917) (lf 62129722712109) (lf 3391869)) (node (lf 434221) (lf 12175328511995280900106) (lf 136905641320661) (lf 10469687324)) (node (lf 1360113478899417126) (lf 53332287348761) (lf 3522841) (lf 11677491246)))) (node (node (node (node (lf 1204359) (lf 12214640694) (lf 1204359) (lf 1204359)) (lf 35737416572945) (lf 1558296054712582170) (lf 3457327)) (node (node (lf 12013723795) (lf 16241279062) (lf 12013723795) (lf 12013723795)) (lf 12953510041) (lf 127558852821158) (lf 3228003)) (node (lf 8117414157133615939732) (lf 1441187618913386528) (lf 62129856946257) (lf 105562780467216)) (node (lf 127005338427527) (lf 50033618231379) (lf 206716307046488) (lf 737310))) (node (node (node (lf 1368199) (lf 126456320278586) (lf 1368199) (lf 1368199)) (lf 1466419) (lf 105181121531399715324264476) (lf 3277117)) (node (node (lf 47832447000599) (lf 16107044960) (lf 47832447000599) (lf 47832447000599)) (lf 1116998272919339160) (lf 136904835915977) (lf 3342701)) (node (lf 53328528793625) (lf 11953940565911115726914) (lf 16175136944) (lf 10200834072)) (node (lf 1400875) (lf 5704933397) (lf 139104597409980) (lf 12885426211))) (node (node (node (lf 1269899) (lf 133053792796736) (lf 1269899) (lf 1269899)) (lf 133603213598867) (lf 106993846205060452603936802) (lf 3211591)) (node (node (lf 10805780631) (lf 131956831289446) (lf 10805780631) (lf 10805780631)) (lf 102816283967642) (lf 13355938164705535475786) (lf 3309941)) (node (lf 105563922071696) (lf 7047028807) (lf 2007157) (lf 133051108442136)) (node (lf 1053944578863022218) (lf 48934106488855) (lf 3547567) (lf 15704342563))) (node (node (node (lf 44533509398537) (lf 15705071722) (lf 44533509398537) (lf 44533509398537)) (lf 1548469) (lf 1892455) (lf 3359067)) (node (lf 50031738707987) (lf 106115557187741) (lf 139104396091627) (lf 3539325)) (node (lf 1482921) (lf 7315497035) (lf 134706483601589) (lf 15369207836)) (node (lf 1360147563759878182) (lf 66526963769429) (lf 3440927) (lf 11677728814)))) (node (node (node (node (lf 1335435) (lf 131953610063926) (lf 1335435) (lf 1335435)) (lf 97318524493969) (lf 53332555817037) (lf 3309875)) (node (node (lf 14161436819) (lf 827482) (lf 14161436819) (lf 14161436819)) (lf 16711606425) (lf 66528037642343) (lf 3408231)) (node (lf 1288047087694594070) (lf 106115557105825) (lf 62129856716849) (lf 9664413712)) (node (lf 1384489) (lf 50033618214931) (lf 136905574121688) (lf 15435874334))) (node (node (node (lf 9740205152083120300038) (lf 136351925076026) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 63225878470707) (lf 121510263619740) (lf 3440961)) (node (node (lf 30238650327047) (lf 15435874405) (lf 30238650327047) (lf 30238650327047)) (lf 33539064487963) (lf 132506789159081) (lf 3285391)) (node (lf 35736342732825) (lf 1679561) (lf 1666395641519816754) (lf 102264782405656)) (node (lf 58827026554891) (lf 6241820693) (lf 3129454) (lf 1335363))) (node (node (node (lf 24740957921293) (lf 1597526) (lf 24740957921293) (lf 24740957921293)) (lf 8929061900174174208146) (lf 8634112179769926238370) (lf 3195211)) (node (node (lf 1269787) (lf 131957099724906) (lf 1269787) (lf 1269787)) (lf 35738222026781) (lf 13355938164155175485482) (lf 3408249)) (node (lf 352291) (lf 7047159881) (lf 68727329415253) (lf 10469269532)) (node (lf 4094042157) (lf 1540279456911376406) (lf 3178773) (lf 16241279011))) (node (node (node (lf 1812111379) (lf 16241942642) (lf 1812111379) (lf 1812111379)) (lf 30239992635415) (lf 61029942616103) (lf 3539291)) (node (lf 85772310036618) (lf 139100906021021) (lf 1080994218402152652) (lf 3441023)) (node (lf 1368103) (lf 7315628109) (lf 139104664330421) (lf 133051376877596)) (node (lf 11745452199) (lf 66526963769369) (lf 3178789) (lf 128654538260526)))) (node (node (node (node (lf 873787397950750854) (lf 105565599039546) (lf 873787397950750854) (lf 873787397950750854)) (lf 132503030849681) (lf 68725718605853) (lf 3473719)) (node (node (lf 10182981059645553156114) (lf 16107044954) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12953395353) (lf 66528037642313) (lf 3211625)) (node (lf 157232243359766) (lf 614467) (lf 62129454063665) (lf 126453501706256)) (node (lf 7046832169) (lf 102158438020455122562727954) (lf 1711436585663037532) (lf 16643981342))) (node (node (node (lf 1138699) (lf 12885606464) (lf 1138699) (lf 1138699)) (lf 102816619602099) (lf 53332555800609) (lf 3547567)) (node (node (lf 100615582834835) (lf 16108003440) (lf 100615582834835) (lf 100615582834835)) (lf 1414163272303001626) (lf 1925227) (lf 3482023)) (node (lf 53328528744465) (lf 1876173) (lf 134706483716275) (lf 10201251864)) (node (lf 90068884532266470469812234) (lf 16443416787) (lf 3260675) (lf 737315))) (node (node (node (lf 112160656171146) (lf 1597536) (lf 112160656171146) (lf 112160656171146)) (lf 3557187605) (lf 827491) (lf 3162451)) (node (node (lf 50029859676187) (lf 133057014022256) (lf 50029859676187) (lf 50029859676187)) (lf 68723570860077) (lf 15839617194) (lf 3539321)) (node (lf 1400995) (lf 15638012041) (lf 112434528969722038816768052) (lf 102265050841116)) (node (lf 26941189349415) (lf 66526426882133) (lf 3293463) (lf 16912769148))) (node (node (node (lf 3422740499) (lf 16913031292) (lf 3422740499) (lf 3422740499)) (lf 1396146124410372118) (lf 56631493189671) (lf 3375457)) (node (lf 85837127663781805736280076) (lf 139100905971869) (lf 7584211047) (lf 83572547584016)) (node (lf 56628540203047) (lf 62128917192781) (lf 9298262528114529304756) (lf 1335326)) (node (lf 26941189365777) (lf 119311240331416) (lf 3309861) (lf 138550143057966))))) (node (node (node (node (node (lf 548875) (lf 12214517814) (lf 548875) (lf 548875)) (lf 62125695688721) (lf 50033349713947) (lf 3326251)) (node (node (lf 12013707411) (lf 15435874390) (lf 12013707411) (lf 12013707411)) (lf 12282405017) (lf 13208364209366475784230) (lf 3539297)) (node (lf 121508719730829) (lf 35738221944865) (lf 13503521126143666995246) (lf 95667175669776)) (node (lf 127004935774343) (lf 62128917192721) (lf 206716307144808) (lf 548894))) (node (node (node (lf 4764917767) (lf 12483035194) (lf 4764917767) (lf 4764917767)) (lf 864788446912512144) (lf 68725987057693) (lf 3440955)) (node (node (lf 30238650343447) (lf 1876064) (lf 30238650343447) (lf 30238650343447)) (lf 1116998272919437480) (lf 136905372803303) (lf 3506539)) (node (lf 53328528793629) (lf 598083) (lf 16175169768) (lf 138548129792016)) (node (lf 1450153) (lf 5973385299) (lf 139104664527037) (lf 12215148598))) (node (node (node (lf 1155211) (lf 126456722931776) (lf 1155211) (lf 1155211)) (lf 102816619585683) (lf 1585320401054597152) (lf 3293509)) (node (node (lf 10330573015638421454868) (lf 16912449637) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 103366643826858) (lf 59930565173291) (lf 3506547)) (node (lf 106113677893777) (lf 12027736542807803314182) (lf 134156727763122) (lf 126454038577176)) (node (lf 837765199679471754) (lf 16443416725) (lf 3449251) (lf 1876131))) (node (node (node (lf 1433739) (lf 15435874371) (lf 1433739) (lf 1433739)) (lf 1482931) (lf 1908965) (lf 3424599)) (node (node (lf 32437673615371) (lf 138555109113976) (lf 32437673615371) (lf 32437673615371)) (lf 68723839311901) (lf 68727060930637) (lf 3416479)) (node (lf 10773348927599370633250) (lf 1679437) (lf 136905641320629) (lf 10469720092)) (node (lf 11142328842871013457958) (lf 66526426882121) (lf 3391773) (lf 13087653934)))) (node (node (node (node (lf 1335431) (lf 15369420854) (lf 1335431) (lf 1335431)) (lf 62126769446953) (lf 1558295504352788506) (lf 3522863)) (node (node (lf 14161207443) (lf 16643981398) (lf 14161207443) (lf 14161207443)) (lf 16711688375) (lf 15571148966) (lf 3260771)) (node (lf 8117414157133615939724) (lf 175926222913568) (lf 62129856946225) (lf 9664225296)) (node (lf 127005875298439) (lf 63227757764691) (lf 136905641238745) (lf 786462))) (node (node (node (lf 1122313) (lf 128655343566906) (lf 1122313) (lf 1122313)) (lf 32439284441139) (lf 139103053717661) (lf 3350935)) (node (node (lf 30238650327059) (lf 16241279072) (lf 30238650327059) (lf 30238650327059)) (lf 1116998272785121432) (lf 136904835915945) (lf 3162479)) (node (lf 35736342749201) (lf 1646787) (lf 1990771) (lf 10939990040)) (node (lf 32438747504683) (lf 6241853525) (lf 139104597278908) (lf 12886237248))) (node (node (node (lf 1400971) (lf 136352327729216) (lf 1400971) (lf 1400971)) (lf 6863008549520194945170) (lf 106994141352965631956762658) (lf 3293511)) (node (node (lf 10805780629) (lf 133056342933606) (lf 10805780629) (lf 10805780629)) (lf 1548349) (lf 13355938164705535475754) (lf 3342709)) (node (lf 105563922038928) (lf 5973352521) (lf 68727597867123) (lf 136349643374616)) (node (lf 8633913991695749628042) (lf 47834326425623) (lf 3383707) (lf 15704809578))) (node (node (node (lf 792721505079361672) (lf 16107044931) (lf 792721505079361672) (lf 792721505079361672)) (lf 2007221) (lf 61029942616163) (lf 3391835)) (node (lf 50031738707979) (lf 139101174472891) (lf 132507057873101) (lf 3359103)) (node (lf 1876137) (lf 6241787981) (lf 139104933028053) (lf 126454307012636)) (node (lf 97318524510375) (lf 53332287332377) (lf 3473695) (lf 11677769774)))) (node (node (node (node (lf 1597579) (lf 133053121708086) (lf 1597579) (lf 1597579)) (lf 132503030849705) (lf 68725987057755) (lf 3359031)) (node (node (lf 7748434236364146507923) (lf 1876058) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953493657) (lf 62129454243913) (lf 3424615)) (node (lf 1288047087694594070) (lf 106115489988768) (lf 62129722695761) (lf 9664462864)) (node (lf 3288670247) (lf 63228026183699) (lf 2072701) (lf 15704342558))) (node (node (node (lf 84122371432583) (lf 138550948364346) (lf 84122371432583) (lf 84122371432583)) (lf 92484965266054652776169490) (lf 138553297895580) (lf 3473729)) (node (node (lf 47830836371463) (lf 15436914790) (lf 47830836371463) (lf 47830836371463)) (lf 33539064422427) (lf 8855486620552901755048) (lf 3309935)) (node (lf 53328528777241) (lf 1745097) (lf 1666395641519685682) (lf 105563317338136)) (node (lf 58827831861259) (lf 7852433429) (lf 3162371) (lf 1597603))) (node (node (node (lf 86321394720907) (lf 737347) (lf 86321394720907) (lf 86321394720907)) (lf 8929061901273685835922) (lf 8929260084949279064226) (lf 3244363)) (node (node (lf 17044376608787) (lf 133056611369066) (lf 17044376608787) (lf 17044376608787)) (lf 68723839311931) (lf 130307900334251) (lf 3424633)) (node (lf 417827) (lf 7047028745) (lf 68727329415221) (lf 10940022812)) (node (lf 7315267629) (lf 1540278906820018198) (lf 3277077) (lf 16241680498))) (node (node (node (lf 3422724115) (lf 16643981379) (lf 3422724115) (lf 3422724115)) (lf 170427993702438) (lf 57731273252903) (lf 3244381)) (node (lf 1286173) (lf 106115557138589) (lf 1135037413930598604) (lf 3473791)) (node (lf 30239724216359) (lf 15906611405) (lf 9298276040563618513108) (lf 136349911810076)) (node (lf 96768768688294) (lf 136903762026649) (lf 3195173) (lf 131953073193006)))) (node (node (node (node (lf 1105927) (lf 12482797626) (lf 1105927) (lf 1105927)) (lf 106114751733905) (lf 68725987057749) (lf 3506487)) (node (node (lf 86321931657363) (lf 16241279066) (lf 86321931657363) (lf 86321931657363)) (lf 16711688361) (lf 66528037642281) (lf 3309929)) (node (lf 1318945) (lf 680003) (lf 13577312605488510992464) (lf 128652524994576)) (node (lf 7046766601) (lf 133055135768770) (lf 1711436585663037500) (lf 16912449566))) (node (node (node (lf 2885902347) (lf 12885639232) (lf 2885902347) (lf 2885902347)) (lf 133602945179827) (lf 53332287299617) (lf 3178821)) (node (node (lf 100615582834823) (lf 16241279077) (lf 100615582834823) (lf 100615582834823)) (lf 1414163272302936090) (lf 61030211084387) (lf 3506545)) (node (lf 53330676293657) (lf 1876181) (lf 134706483585203) (lf 10201284632)) (node (lf 102816082649227) (lf 14832836821) (lf 3285391) (lf 1335386))) (node (node (node (lf 1187979) (lf 827459) (lf 1187979) (lf 1187979)) (lf 7852171315) (lf 860261) (lf 3293523)) (node (node (lf 50029725442067) (lf 136355548954736) (lf 50029725442067) (lf 50029725442067)) (lf 68723570860061) (lf 15772434602) (lf 3187075)) (node (lf 1466531) (lf 127557845983368) (lf 112434676543674628493180980) (lf 105563585773596)) (node (lf 61026184060971) (lf 48934106603545) (lf 3375385) (lf 100067235512366))) (node (node (node (lf 5570224147) (lf 737366) (lf 5570224147) (lf 5570224147)) (lf 12282388647) (lf 61029808136231) (lf 3408225)) (node (lf 103914654638235) (lf 864795044787683484) (lf 7584210991) (lf 85771570872336)) (node (lf 88859811084653856798556166) (lf 53331750395921) (lf 9298276040562678857908) (lf 11677319198)) (node (lf 35737416622121) (lf 136354006204568) (lf 3326245) (lf 102266795671606))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214550582) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35737416605713) (lf 1558296054712647754) (lf 3359023)) (node (node (lf 14161191059) (lf 15704342614) (lf 14161191059) (lf 14161191059)) (lf 16711606453) (lf 128108608643239) (lf 3162467)) (node (lf 6936696433977169445004) (lf 175926223011888) (lf 1974385) (lf 100065222246416)) (node (lf 100617059360903) (lf 12396716465226405969936) (lf 206716307144792) (lf 1597470))) (node (node (node (lf 4765048839) (lf 12483076154) (lf 4765048839) (lf 4765048839)) (lf 1080961229026295952) (lf 68725718491165) (lf 3506491)) (node (node (lf 47830836387863) (lf 15435874400) (lf 47830836387863) (lf 47830836387863)) (lf 1116998272919437464) (lf 132506789404873) (lf 3244397)) (node (lf 18144022437905) (lf 630851) (lf 132506990739632) (lf 85772107743256)) (node (lf 15637815465) (lf 6241820755) (lf 139104127525053) (lf 12482723875))) (node (node (node (lf 10403029131) (lf 128655746220096) (lf 10403029131) (lf 10403029131)) (lf 133603213631667) (lf 1859683) (lf 3342661)) (node (node (lf 10330573015638421454856) (lf 16913309820) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 103366643826842) (lf 61030076801099) (lf 3539315)) (node (lf 106113677861009) (lf 1646665) (lf 1099011914909499570) (lf 128653061865496)) (node (lf 1053944579064422562) (lf 48934106587207) (lf 3482023) (lf 15435874339))) (node (node (node (lf 1433735) (lf 15436636262) (lf 1433735) (lf 1433735)) (lf 12685058227) (lf 1941733) (lf 3490135)) (node (lf 50029859659787) (lf 95509714816837451367415836) (lf 110016382146554406048989228) (lf 3441021)) (node (lf 1384611) (lf 5436448843) (lf 139104664576213) (lf 10469769244)) (node (lf 1360147563827028010) (lf 48934106505241) (lf 3359007) (lf 11677646894)))) (node (node (node (node (lf 1597575) (lf 126456051843126) (lf 1597575) (lf 1597575)) (lf 62126769446929) (lf 1810525) (lf 3162419)) (node (node (lf 12013756563) (lf 16912449622) (lf 12013756563) (lf 12013756563)) (lf 12282306713) (lf 15503999142) (lf 3309923)) (node (lf 8117414155484147122316) (lf 12953559217) (lf 62129856913489) (lf 13087408144)) (node (lf 6715398561535624495238) (lf 63228026200147) (lf 16712114409) (lf 827422))) (node (node (node (lf 22541666230281) (lf 131953878499386) (lf 22541666230281) (lf 22541666230281)) (lf 63225610018867) (lf 139103053652125) (lf 3375425)) (node (node (lf 47830836371475) (lf 16643981408) (lf 47830836371475) (lf 47830836371475)) (lf 1531963) (lf 136905372803273) (lf 3211631)) (node (lf 53328528793617) (lf 1679555) (lf 64329148424243) (lf 95667712540696)) (node (lf 32438747488267) (lf 7852466261) (lf 139104060407996) (lf 548899))) (node (node (node (lf 11476885643) (lf 138551351017536) (lf 11476885643) (lf 11476885643)) (lf 8929061901273753084066) (lf 106994141370980030466244642) (lf 3342663)) (node (node (lf 14563942553) (lf 136354877866086) (lf 14563942553) (lf 14563942553)) (lf 35738222026805) (lf 13355938164705535279146) (lf 3252619)) (node (lf 1335331) (lf 7047094345) (lf 66528306159701) (lf 138548666662936)) (node (lf 4094009387) (lf 1540279456911474758) (lf 3260681) (lf 16107044899))) (node (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (lf 16443220149) (lf 57731273482279) (lf 3440987)) (node (lf 102814874558611) (lf 103916399665309) (lf 139104127639757) (lf 3383707)) (node (lf 1876149) (lf 7315529805) (lf 139104933028021) (lf 128653330300956)) (node (lf 11879702699) (lf 66526963769417) (lf 3490079) (lf 15369355310)))) (node (node (node (node (lf 1335443) (lf 136351656640566) (lf 1335443) (lf 1335443)) (lf 106114751783057) (lf 53332555816989) (lf 3408183)) (node (node (lf 15944596496403) (lf 15435874394) (lf 15944596496403) (lf 15944596496403)) (lf 16711688373) (lf 66527500755017) (lf 3457383)) (node (lf 157232310509594) (lf 1597507) (lf 62129722695729) (lf 9664503824)) (node (lf 7046766631) (lf 102157552558725185994768402) (lf 68727329366077) (lf 16107044894))) (node (node (node (lf 92919001391241) (lf 12885450816) (lf 92919001391241) (lf 92919001391241)) (lf 92487031301390908245950482) (lf 138553297830044) (lf 3506497)) (node (node (lf 47832447049751) (lf 15705350250) (lf 47832447049751) (lf 47832447049751)) (lf 32439015923739) (lf 9150634525732254580904) (lf 3375473)) (node (lf 53328528777233) (lf 1876169) (lf 1666395090623021106) (lf 10201096216)) (node (lf 90067113590792198824411146) (lf 14564368595) (lf 3187075) (lf 704547))) (node (node (node (lf 112710479126669) (lf 1597530) (lf 112710479126669) (lf 112710479126669)) (lf 1482805) (lf 8929278099347788546210) (lf 3342667)) (node (node (lf 17044376608779) (lf 136355146301546) (lf 17044376608779) (lf 17044376608779)) (lf 33539064504349) (lf 15839617250) (lf 3449251)) (node (lf 811043) (lf 15638143177) (lf 68727597867093) (lf 95667980976156)) (node (lf 7315365933) (lf 1777753) (lf 3326229) (lf 16644333688))) (node (node (node (lf 5570207763) (lf 16644595832) (lf 5570207763) (lf 5570207763)) (lf 170427993702422) (lf 61029808365639) (lf 3342685)) (node (lf 51131384569883) (lf 139101174472885) (lf 1135039063399366860) (lf 3506559)) (node (lf 56628540153895) (lf 14832738445) (lf 9298276040563618513076) (lf 138548935098396)) (node (lf 1450033) (lf 136903761928345) (lf 3227941) (lf 133052584837166)))) (node (node (node (node (lf 2617319431) (lf 13087752250) (lf 2617319431) (lf 2617319431)) (lf 132504104607913) (lf 53332555767837) (lf 3522871)) (node (node (lf 99516339658901) (lf 16643981402) (lf 99516339658901) (lf 99516339658901)) (lf 16711688345) (lf 108807456308923179341512744) (lf 3342697)) (node (lf 18144022470681) (lf 811075) (lf 13577312605488510992432) (lf 131951059927056)) (node (lf 11879653543) (lf 116562394103954) (lf 1711436585662906428) (lf 11677319203))) (node (node (node (lf 5033385995) (lf 12885688384) (lf 5033385995) (lf 5033385995)) (lf 102816485367955) (lf 1585320401323098192) (lf 3195205)) (node (node (lf 83573018345606) (lf 16242221170) (lf 83573018345606) (lf 83573018345606)) (lf 1414162721943142426) (lf 61030211084363) (lf 3359091)) (node (lf 53330676293649) (lf 1026937276964864194) (lf 133605898215603) (lf 10201333784)) (node (lf 129205167055019) (lf 16443449557) (lf 3293443) (lf 786467))) (node (node (node (lf 11745239175) (lf 1876035) (lf 11745239175) (lf 11745239175)) (lf 4094074901) (lf 893029) (lf 3342675)) (node (node (lf 50031738724379) (lf 138554572243056) (lf 50031738724379) (lf 50031738724379)) (lf 35738221977629) (lf 1941613) (lf 3219847)) (node (lf 1859747) (lf 58829979623499) (lf 112434676557187076642734132) (lf 10469531676)) (node (lf 61026184060967) (lf 53332287348809) (lf 3424537) (lf 102266258800686))) (node (node (node (lf 3422773267) (lf 786518) (lf 3422773267) (lf 3422773267)) (lf 12282388631) (lf 13208364209916567371846) (lf 3440993)) (node (lf 121506840682651) (lf 1135012671898730676) (lf 7449960551) (lf 9663922192)) (node (lf 100617059377319) (lf 62127843418129) (lf 2039929) (lf 12214255646)) (node (lf 26941189333009) (lf 136354006106264) (lf 3162407) (lf 105565330604086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x816102820f0fc1 0x81438282030e15 0x232c27e87f0840b 0x13ec28187f491cf) (w 0x1bbc2f348e791ce 0x1822475c62f11d3 0x1bbc31746098dae 0x23be074811491db)) (q (w 0x227c3cd88330262 0x18e62e5863891e3 0x172431b48f3861a 0xb1a47ac5ef061a) (w 0x1b5c36a48f781a6 0x161447dc63311f3 0x209247fc30d11fb 0x172c36d490181d2))) (q (q (w 0x1222481c5f10b0e 0x1b5c33f490588a2 0x1114484c6d5120f 0x4c4222490b8b0e) (w 0x243e474867a921b 0x1bb42d949118232 0x1bbc36849138b9a 0x171436a8586922b)) (q (w 0x245e377867a8dab 0x19ec48cc6ef0dd9 0x111448ec5b31237 0x18863778620923f) (w 0x1214490c5c70d2d 0x246648c86d09247 0x245430a49258b66 0x249e0d184b8922b)))) (q (q (q (w 0x24a637686ef0d6d 0x17c2495c9090b0d 0x6ac164492d8b96 0x45c0f380d3125f) (w 0x181e2e685e70c0e 0x1dc2498c2030619 0x16ca499c89b082e 0x172c37c49358dee)) (q (w 0x17b249bc5f10b66 0x23ba49cc60b0d76 0x24f6098893b816e 0x24fe18482d30ec9) (w 0x25063be81bf0f01 0x250e24281730501 0x11124a2c32309ad 0x232a4a3c3850276))) (q (q (w 0x45a4a4c4f909fe 0x2536098894b81d2 0x1c524a7c1b103cd 0x6a4a8c131025a) (w 0x183a4a9c15d0496 0xb54183460f8dba 0x255e136857c92ab 0x25662ac82d90b39)) (q (w 0x46247bc2cd11ed 0x9324adc12b014a 0x1884317495d84ca 0x4624b0c2b912bf) (w 0x13ac29249638bd6 0x259e0c4848a92cb 0x135a4b4c5610a89 0x23ac08c496b89d6))))) (q (q (q (q (w 0x5c24b7c30b12db 0x1b9433e4971852a 0xbcc16349738dc6 0x214c3dc801a92eb) (w 0x25e62e686e092ef 0x18dc4bdc6830d01 0x18624bfc44312fb 0x260e13c89818b8a)) (q (w 0x18c24c2c90f0885 0x6a4c3c6e30dca 0x19aa4c4c0ef01e2 0x262e33d866b8dde) (w 0x188a4c6c5c90c4d 0x263e2f486238dca 0x6a4c6c98d0ce1 0x3c43dec8570f7a))) (q (q (w 0x1b824c8c82301de 0x21ec00d49938cd6 0x1eb400d487b8fb6 0x216c00d47ad9072) (w 0x1ea400d47c18f82 0x170c32347a9903e 0x16ca4cac5fd0656 0xa6c4b849978de6)) (q (w 0x26662e3860a92e3 0x6a31ac63503d2 0x18523e2c33f0f8a 0x23ec2c3499b8dde) (w 0x267e4cd862e933b 0x8ac15d49a184f2 0x26962e4861c9347 0x16a24d3c5ef04f2)))) (q (q (q (w 0x19924d4c46708d2 0x26b62f589ab8dae 0x1bbc33049af87a6 0x17aa4d9c6d11363) (w 0x1e9400d49b59302 0x1aec37a47a59006 0x7a42d9860b136f 0x18362e5860c8c17)) (q (w 0x1e6a4dcc1890501 0x205a4ddc78d07c2 0x26f6404880507c2 0x1b8a4dfc9b10cf5) (w 0x17242f749c18dca 0xba410881708b93 0x208444187b90fce 0x231c3ed89709387))) (q (q (w 0x1f6c0b849c585da 0x16f430847db918e 0x5c22dec5f90472 0xcaa3dcc8830f72) (w 0x57416249c78c7a 0x11a42d549c982b6 0x27244b889cb88ce 0xa5414d87db1393)) (q (w 0x13f4281849e939b 0x5942e185fc939f 0x17f633083d28b87 0x118c4e8c4690a85) (w 0x275617682c693a7 0x275e163804f0589 0x1f024ecc97d0615 0x7d24edc7eb037a)))))) (q (q (q (q (q (w 0x6fc26d49dd837e 0x2786311861693bf 0x13624f1c5610a85 0x1b9433649e588a2) (w 0x15224f4c66313cf 0xe4420449eb88a2 0x27be2b0859293db 0x27c644484a51109)) (q (w 0x1e2a4f9c4f10a51 0x12a424649f58722 0x1b5c4b149f78302 0x182430c49638c32) (w 0x27e64d781188c13 0x21ba4fdc77d0fce 0x1e524fec86709f6 0x12324ffc79709f2))) (q (q (w 0xb4c3bb4a018312 0x23b43764a0385aa 0x1db2476c5b30616 0x20c23b6c82b05a6) (w 0x6a502c77305a6 0x123a503c78700ca 0x23d408c4a098646 0x1e843f2801a9417)) (q (w 0x283e2248794941b 0x11244544a118f32 0x1d9c06d88909427 0x118c2348540942b) (w 0x7a449c8118942f 0x286e0d1852a9433 0x287627f84fb11a5 0x46250fc6830ded)))) (q (q (q (w 0xd5c2954a21926e 0x1ae62e386b89447 0x289646985010fe9 0x289427e84f90fe5) (w 0x1f9c1f087f8944b 0x1fac28088a8944f 0x22c420d88909453 0x129c1ae4a2b8ece)) (q (w 0xb740d882bc945b 0xaac0b582a6945f 0xaae100830c854f 0x1894361c6d70d85) (w 0x28ce37786be9463 0x89251ac1a90a55 0x261c1844a37834a 0x1b0437286169473))) (q (q (w 0x28f611582c49477 0x25e435f4a3f8356 0x2906368858a92f3 0xb1a27ac46709e9) (w 0x1b4a521c26504d6 0x18bc1844a459382 0x18263048274948f 0x17cc524c6dd0b69)) (q (w 0x1612525c165000e 0xfcc2c34a4d8922 0x29462a6879a949f 0x1b02529c2cd058d) (w 0x1afc29946c18dca 0x29443ce46bf8b9a 0x16dc2da800694a3 0x16de36a86e68b6b))))) (q (q (q (q (w 0x17362e6861504ed 0x162a36ac2190a55 0xc22373c279122a 0xb1c3178a55859a) (w 0x257e4af82bc94af 0x18a2497c2cd125d 0x118c22a45cb8b96 0x1884370445582be)) (q (w 0x171e2e3861a8c53 0x8ac11982cb1049 0x296e02784dc94b3 0x162a52ec04d09b9) (w 0x13ac26c4a5f9212 0x152c16685ac94c3 0x299627585a894c7 0x16b2533c2330a6d))) (q (q (w 0x29ae2078a698a96 0x1a8a4f0c9e10571 0x9bc2d446a38d76 0x171c34b4a6d8b5e) (w 0x29be11982ba8b8f 0x185c350c6e50d41 0x29ce26f85ae94e3 0x149253ac5cb0571)) (q (w 0x186413a4a77894e 0x137c29245c58b8a 0x29e61e085ae8c33 0x18f432dc6dd0cb5) (w 0x29f62a5858694f7 0x162a328c6dd0ca1 0x2a062958a7f8922 0x1c7a541c2ed0b59)))) (q (q (q (w 0x80c542c7f50402 0x8145424a8783b2 0x2a260b98278950b 0x1482545c4e10b41) (w 0x1b5c34a4a8d89c2 0x14a40d384b6951f 0x9b42bd4a918a4a 0xfa42c34a938b26)) (q (w 0x2a5e11582ca952b 0x171e24185c704f1 0x12d62c981a90969 0x6a54cc99903cd) (w 0xc52396c7390e5a 0x292431e4a9b84d6 0x292a31ec32b000e 0x6a524c22d0462))) (q (q (w 0x694154416782ce 0x11a45494a9d862a 0x91c1404a9f8b26 0x2a8e12382ca9543) (w 0x16a24cac99502c9 0x5ec4424aa5877e 0x21f406f8762954f 0x114e23184529553)) (q (w 0x10da4ecc9d90881 0x111221ac4350672 0x1a0c35e4437870a 0x9ac0d081708d7b) (w 0x2aae12382c70502 0x164a556c3c10a81 0x16b43fd4aaf8352 0x16f62de81649563))))))) (q (q (q (q (q (q (w 0x452559c90f0881 0x91c2a44ab5814e 0x2ae637285e8956f 0x2aee15d898f022d) (w 0x24662d989190b0d 0x24742204abd8a9a 0x2afe4f386f0923b 0x2b0620a85b3080e)) (q (w 0xc224b1c96304ed 0x26741844ac385ca 0x134c15b8536933b 0x2b1610f8526856f) (w 0x2b1e27c84e10995 0x1112564c4a50a55 0x19b2565c3d3137e 0x102c477866d9572))) (q (q (w 0xe2c31e4ab981d2 0x12442954acd8726 0x162c568c1f7159f 0x9bc1624ad3861a) (w 0x243c2224ad584d2 0x2b6606c811495af 0x2ad405383e3135d 0x2b7620a840a95b7)) (q (w 0x2b7e204898b0881 0xd8c2e0862d0cad 0x91c3ef4ae1800e 0x1af635e868095c7) (w 0x1472572c2470a85 0x137224ac4950702 0x15ac1264ae788a2 0x2b9c2a085490386)))) (q (q (q (w 0x2ba600887a108a2 0x269613b89a50ccd 0x9da575c2c70fbd 0x2bb608a89b5936a) (w 0x5c2577c4eb0ff5 0x2bce5578af184ca 0x110257acaef0fe9 0x16ca483c665120e)) (q (w 0x1bdc30e827b08fa 0x2bde05b86810d06 0x110421b841515e9 0x27ec02e870515ee) (w 0xf5c1fa872f0256 0x158c2a2822b15e6 0x1fa43f887ef0f42 0x1f9c3be80b70fd6))) (q (q (w 0x2be64d6811895eb 0xdf45668afb87a2 0x135416587de95fb 0x8ac2f8854911de) (w 0x11143428af70c76 0xd0c02e870515fa 0x1e7c3f189fb0682 0x1fa43f8803b0fda)) (q (w 0x1f9c3be80b70fd6 0x4bc02e870495ff 0x1df457a8a2715fe 0x2ba657487dd0fd6) (w 0x2ba257acad70229 0x105c48e4ae98096 0x26be4d7811495ff 0x70c5514b01816e))))) (q (q (q (q (w 0x2c16254848a9607 0x5c427b8b078306 0x11442a0856b0ace 0x2c2619c87ef0f42) (w 0x2bf61a0834315f9 0x4ac56d8af50e0a 0xfd439780a700ba 0x158c2a28af307ae)) (q (w 0x1fb43d0879f0fc6 0x1fa43f8803b0fde 0x1112585c7eb0efa 0x1bbc195867b0706) (w 0x16cc48e86ed0826 0xb6c0dc82be961b 0x1ba44ac85a1046e 0x110434086830c4e))) (q (q (w 0x239c27587fb082a 0x180c3098647161a 0x16fc2e086790c5a 0x1f8c05a80af000e) (w 0x137c25d87ed0f3e 0x2bf457a423781d2 0x174382823713f6 0xec3f6879f0fc6)) (q (w 0x1df407487eb0fe2 0xa2c3f042378fd2 0x180e09581310e5e 0x2c2c3fc8a27046e) (w 0x1fa43be87eb01d2 0x1f9c13883a30a5a 0x2ba45848b030fbe 0x4ac39742378096)))) (q (q (q (w 0x288423e827a8c27 0x2b6c2f786830c3a 0x1df4074812b156a 0x2ac3f587f10456) (w 0x151457983f50e5e 0x1f9c2b1854108a2 0x199a340c7a10fde 0xf4c4fdc5b3143e)) (q (w 0x1f7c34087e8943f 0x8dc2b1854512a6 0x135416546818fca 0x239a574c9530a92) (w 0x11042d9841515de 0x1bbc341867b0dee 0x179e47785e70bde 0x4c439789710fc1))) (q (q (w 0x289c2f385ef8256 0x1fa43be87eb016e 0x1bde3f387ef0f42 0x25c63f28ae90fbe) (w 0x494372867d0881 0x26242cd87570dc6 0x1fac3ef8a27082a 0x1e8437b87e90efa)) (q (w 0x16ca4c4c4df0fca 0x26243fd4ae98de2 0x23c2a2854b0ace 0x1f9411b801b12e2) (w 0x712340c6810f42 0x25c62a484dd12a6 0x16de20a85b70b35 0x1fa24c4c4251239)))))) (q (q (q (q (q (w 0x1fac3fc8a270b6e 0x152c2b185670ff6 0x1a043ee82490a8a 0x6c26f897108a2) (w 0x8de3d087e5046e 0x179e3be85e70fbd 0x1fec340c2f30ead 0x17f24b8c415082e)) (q (w 0x17f633d8af70dde 0x2ac620a89711561 0x91c3ee85fd0882 0x1df4053812b0bce) (w 0x1cbc3f8822b0fd2 0xf5c1fa83bd0fd6 0x158c2a287e715e6 0x2672577c7ef0f42))) (q (q (w 0x3cc17587e10262 0xb14165854b059a 0x2adc12384d50a8a 0x2bde3be800b0012) (w 0x152c2b385b70ff5 0x2bf620a891c8b6f 0x29c397828f02e1 0x1df43f787a10bce)) (q (w 0x16dc2a2823d0c06 0x1df43f484df15ee 0x2ac62078ab08c07 0x17f605b85fd0881) (w 0x15141158ab10bde 0x1f7437b87df0b6e 0x1df43f58a270c06 0x1fbc3d087e70fd2)))) (q (q (q (w 0x16de3fc87f109be 0x180e37186e50de1 0x1bc62cd86e38b66 0x16da323c6470655) (w 0x2c122dbc23715de 0x159c0b884f7030a 0xce422885410ad6 0x1fbc3d082370b6e)) (q (w 0x1df409585e6830b 0x16cc4db8696846f 0x179e55781708b6f 0x9dc22089170c29) (w 0x168230ac0a50256 0x1a0c3334697930e 0x16cc30185a08ccf 0x245e05b8a1e8def))) (q (q (w 0xafc4dbc5cb0df1 0x18e45614a1f8b66 0x18ec30f4aef8d0a 0x16cc13b86f90c3f) (w 0x2c0e09e891c95ef 0x180e2d986030b39 0x1bc2582c90f022d 0x2dc57b4b098a96)) (q (w 0x1f9c3be88e71617 0x712586c22b0fba 0xa243f04b0f809a 0x1bbc37085a105aa) (w 0x1f7c20a85b30dda 0x2c3411e824702e2 0x13b447384df0f42 0x61419f84ef0ff6))))) (q (q (q (q (w 0x1512586c7ef0fca 0x137c20a8b0d1612 0x13bc3fd84ed11ce 0x1fbc3f28185067e) (w 0x2c360748a1e9613 0x2c263f48b090fd5 0x15f4588c4ad0911 0x15042a4826902e2)) (q (w 0xcfc2778b0908a2 0x1f943f787a1030a 0x2c2605b8114830b 0x1f72494c9290b65) (w 0x4243ab4aab9556 0x12d2589c11d024a 0x166c1eb8a270a96 0x1bbc58986e1123a))) (q (q (w 0x24404385b30dda 0x1fa41cf877d082a 0x61426f87e50fde 0xde41ba833911ce) (w 0x1f82043c4ef0ff6 0x2c4e08e8131062a 0x157432286790d95 0x124c5204b158656)) (q (w 0x1fe45138b179226 0xcfc1db83bb096a 0x6143f287ef010e 0x1fac47387f50fe2) (w 0x1fbc3d085ee810f 0x8da58cc91d0bdf 0x13541f180a7058a 0x9ac14c85430e5e)))) (q (q (q (w 0xedc3d085e715e6 0xcfc3f387e90776 0x1fbc3f2808709da 0x8de3f5877d030a) (w 0xf4405180b71555 0x19ec3ef86ef0cc2 0x2b7c22080d301d2 0x17bc20a8237144e)) (q (w 0xe243d0877d0fd6 0x1f9c27587fb0fd2 0x21e0c287ef010e 0x5c211bc1a10915) (w 0x19041954aab8aca 0x11445888aaa8c83 0x2aae3d087ef010e 0x2aac5888af10a85))) (q (q (w 0x1e843f7808708a2 0x1224493848e9557 0x11443f78aab124f 0x12942c94aab810e) (w 0xf44012800695e3 0x1b3c33085b9079e 0x39c07186b10dde 0x110456f85050cf6)) (q (w 0x105451385ef1632 0x1f9c578877d0fd6 0xcfc1db83bb0fd2 0x141c27584ed0ff6) (w 0x1fbc3cf87e31556 0x6141c484bb0fca 0x16a2043c08708d6 0x3a415f41858ac2)))))))) (q (q (q (q (q (q (q (w 0x198614f87e08b73 0x1ac609581310e5e 0x1bb4377867b0886 0x1512555c4150b66) (w 0x166a58cc565047a 0xf5c28a84b50a96 0x1bbc370891708fe 0x1bcc36b86950dda)) (q (w 0x2b341e849178b66 0x46408d843d01ce 0x17c433289170686 0x1bcc1c0863b0dae) (w 0x2dc2d98aab0df2 0x1fbc3f6879f0fc6 0x10543f888e70fea 0x12d414983fa887b))) (q (q (w 0x12d628a859b0a96 0x28c05d86130231 0x17400d82490502 0x12d4240817300c2) (w 0x1c1437085f10d2a 0xe14377863b0dae 0x2aac37686f90de6 0x239c3fa87a10b66)) (q (w 0x10f43ee84150fe2 0xcfc1b287e70fd6 0x135c22387ef0fca 0x102a21ec0870efa) (w 0x10f43f444b581d2 0x136c1608b0e887b 0x1fec2b085ab0a8a 0x10f604387a1087a)))) (q (q (q (w 0x15f2309c6450655 0x19162a0854904d2 0x16cc37686ef1481 0x1fe458b87f08ccb) (w 0x1fac47387f5144e 0x65c251443d887a 0x257234ac47f090a 0x2c642a282410486)) (q (w 0x149425881710aca 0x1e843f78087087a 0x36c34087de8ddb 0x1bb4548468181d2) (w 0x10f621e87ef010e 0x1f82376ca7b0655 0x1a0c33846ef8616 0x1bce4db85b28ce3))) (q (q (w 0x91c2f888ef0fbd 0x17f434287dd0c76 0x1cbc053812b0882 0x2bcc11583d707ea) (w 0x1fbc3d084150efa 0x10f42b185450fe2 0x179a2f8c7eb0fce 0x6142d583bd04ce)) (q (w 0x1fbc3d085f10ff6 0x10f42b18545010e 0x179e05b8276887b 0x110221ec43d0fd1) (w 0x1bcc15d45f195de 0x10542d487fa8de7 0x239c58b47a1881e 0x289c54887f10fea))))) (q (q (q (q (w 0x10f43fc87ef0fd6 0x246c221443d810e 0x246e20a89178b66 0x10224dbc0d30811) (w 0xb1a53dc5b3157e 0x12442c14aab85d6 0x2bbe2528524957f 0x10f4579c45109ad)) (q (w 0x34c165443d810e 0x11561918454961f 0x94a229c15f08a5 0x5640c7425382ba) (w 0x15d62348574831f 0x15e21cfc321073d 0x11a42bd457988d2 0x115e0af84568af7))) (q (q (w 0x712128c15d04a1 0x56c0e341c582b6 0x72e0ad81ca838f 0xe720e4c15b0391) (w 0xc841d0439d8642 0x6460ac81908743 0x15da12ac15d04a9 0x574127457788d2)) (q (w 0x9360ae824c849f 0x15f24abc46912ad 0x56c0e6457d88d2 0x13ce23384f2839b) (w 0x13da25cc4650971 0x119425b44f788ce 0x25760ae895c896f 0x6e2542c3031509)))) (q (q (q (w 0x117424f41b982a6 0x1576230855c893f 0x6ea1b1c31b06c5 0x117425041bb82a6) (w 0x128e22e84a28943 0x156a2afc4610abd 0x55411c455b88c2 0x8d60aa82348473)) (q (w 0x139a274c45f09d1 0xc741cd44e788be 0xe5e18e83968737 0x6da1ccc31d0731) (w 0x5440be41b782a6 0xd1618c834482fb 0x112a226c1570899 0x55c227444b82ae))) (q (q (w 0x273e22e89ce889f 0x2b824e2c9c51399 0x1dec50349cd8636 0x2b3618e8acc940f) (w 0x1a570c12711dd 0x170400345bf8b7e 0x1e2dd80068b83 0x592021c5d10085)) (q (w 0x17d40b245bb8be6 0x17ce2fb81648ba3 0x5922fac5f902c9 0x18fc19541658bf6) (w 0xcae321832a8bef 0x14122fcc6af0a09 0x1ab428245fb8d6a 0x18fe37c85b28a0b)))))) (q (q (q (q (q (w 0x17922d9c6f50b65 0x1b5c2ef45e58dca 0x10e35d80428bbf 0x178a2f0c6830bc1) (w 0x1b7434345e38c76 0x190e36e86488c77 0x18022ffc6dd0bfd 0x1b7428246018dba)) (q (w 0x192636f86888a0b 0x1742329c6df0ca5 0x1b7c2fb45d18dbe 0x1a0e367868a8bef) (w 0x19022f9c6cf0be5 0x1acc34646418d9e 0x173e35985ce8d0f 0x17d2003c6b3000d))) (q (q (w 0x1acc19545f58d66 0x176e33c85da8657 0x1972326c6790c99 0x19e42df465d8cf2) (w 0x184e33c86128b7f 0x18122ebc62d0bad 0x18b42e046058c5a 0x5660ac801a8b83)) (q (w 0x6a0b4c1690035 0x53c00d415f82be 0x56e0ad801a829f 0x6a0aec15d0035) (w 0x1f0c00d462d8f66 0x1a263bd801a8cf3 0x6a345c7c90035 0x1f4400d468d8faa)))) (q (q (q (w 0x1abe3aa801a8d5b 0x6a359c7d70035 0x1c0c00d46b58f9a 0x3600681708037) (w 0x5c2009c01302e1 0x1ed40b84017802e 0x113618f844c82e3 0x113a225c31f0895)) (q (w 0x116c226444f863e 0x112e22d844a889b 0x114a227c45b089d 0x118c22b46bb8646) (w 0x57e191815e88af 0x18b20a7c7b1029d 0x218433c462d862e 0x5c643181708cf3))) (q (q (w 0x1a2a344c7870d11 0x21cc346468b90ce 0x1ab643786ac8d1b 0x1aca357c7610d5d) (w 0x21ac35a46b390ee 0x6e387801a8d6b 0x2b6a367c2ed1391 0xf6c30946d78256)) (q (w 0x340ae43db87ca 0x3a455a43e58026 0x1b7e16983088dbb 0x125e24b84991329) (w 0x18ba372c04f0391 0x23dc20446f59226 0x2ba437089e70b3e 0x24a429046f99226))))) (q (q (q (q (w 0x1d5633681168e07 0x1d862c389b307a1 0x2c223bdc8f90b15 0xee455647b181b6) (w 0x150c1dd85488f67 0x1ed627a85248777 0x46405a80af0b81 0x1f2617185c28f87)) (q (w 0xe7a3e6c6970615 0x24c1cf47d1811a 0x1f5e2e086908fab 0xc32430c2cd0b41) (w 0x23ec2c548638dea 0x7dc2488929861a 0x28324e4c5290a4a 0x2ab60098017001a))) (q (q (w 0x1bda56dc3890a89 0x1fcc3fa8a2509c2 0x137c0fb87cc9633 0x1f3625285250a56) (w 0x282a58dc2ed0b5d 0x13843814b1d816e 0x14c44bc859a8e07 0x24d42e4811492f3)) (q (w 0x2c86370859e963f 0x2ab23b0c0ab0ec1 0x2c8e3f78297053a 0x1022592c6f50611) (w 0x137c2944b278cda 0x166a595c5a11653 0x270420385310986 0x2cbe2978408965b)))) (q (q (q (w 0x1be4360822b0a69 0x8cc57646f995d2 0x2cce17985ac9663 0x56259ac0ab07a1) (w 0x152c2984b378056 0x2cee309869c9673 0xfa4053812715f5 0xc245318586967b)) (q (w 0x19a44d886390da2 0x139c30986a8967f 0x127a5a1c1d71683 0x112a24fc5d10d36) (w 0x11dc29845d18fae 0x2b4a3ebc3cf0d37 0x17ac47488f90c5e 0x1476270851c968b))) (q (q (w 0x2abc2d6826b1559 0x4525a3c7ef0ada 0x13cc2d44b4981a6 0x106c2044b4b8ada) (w 0x9bc2d74b4d81b6 0x2d461378578969f 0x2d4e069822b058d 0x2d462d48b510b5d)) (q (w 0x1492556c7ef1559 0x15a45568b558952 0x27623d0c4f10f42 0xbdc3f08b578272) (w 0x1d5c25481f7155a 0x10bc16685250a52 0x2d6627885a90b56 0x2a42376c6ed0731))))))) (q (q (q (q (q (q (w 0x25c42d74b5b88a2 0x10bc19f4971881e 0x2d7e2d78b5d885a 0x1032552c3bd1549) (w 0x4f418442b7856e 0x167c0eb84e696c3 0x1a9c2734b638b36 0x1a9e248861889cf)) (q (w 0xb1a5b2c5830b36 0xe242044b6784d2 0x2dae111831496d3 0x2ab25b6c2f90fc1) (w 0xc343f04b6f852a 0x2dce111852a96e3 0x150a5bac4510c89 0x1f41cd4b778ad2))) (q (q (w 0x10a25bcc3cf07a6 0xc2a5bdc6410cea 0x2df6171859d03aa 0x11025bfc5c30d3d) (w 0x2e0e2cf8b8192e6 0x2e16184897d0881 0x1aa630986a916c5 0x2bcc043833309ed)) (q (w 0x2e1e0e482ca96c7 0x9425abc2d316ad 0x2e2616582c904ce 0x25925c5c9850229) (w 0x8ac13b4b8d86ae 0x2e4607882c8971f 0xacc2cf4b938386 0x279c4e085350812)))) (q (q (q (w 0x2e564cb8ae90d86 0x23b228bc5170b09 0xb342cf4b9785aa 0x15341c886f89733) (w 0xccc25387b48df3 0x270447c8b649737 0x2e76225853096cb 0xc225cfc54b1231)) (q (w 0x4525d0c91914c6 0x25cc2d04ba3964e 0x13c42d44ba58886 0xa041328252974f) (w 0x2eae27684d69753 0xcfa5d6c4ab0911 0x2ab25d7c3f707ea 0x13bc19f4bb1834a))) (q (q (w 0xb541844bb38b5e 0x2ede16a830a976b 0x2ee62b782f10b59 0xb14164808f04a1) (w 0x4ac0538aca9777 0x16ec30081b6977b 0x265c3618530836f 0x2f061228280977f)) (q (w 0x2f0e177823b058d 0x2c4259cc44b1671 0x15bc2988aad088e 0x6942934bc58a96) (w 0x25925e3c4eb0962 0x15bc5564bc98922 0x2f3617d8aac9797 0xadc0da83950b81))))) (q (q (q (q (w 0x10444b886470fbe 0x1e7c3f187ed0826 0x6d626584df09a6 0x265a15bc2d513b1) (w 0x28e42cf43958d86 0x2f3e16a87cc92e3 0x105c2d68bcd0ead 0x29408a4bd1881e)) (q (w 0x2f5612382c697a7 0x2f5e2b282410a89 0x166a5ecc2991559 0x186620a86e10c32) (w 0x14aa5edc22b04e9 0x1f542a14bb19762 0x1e42df47d58a82 0x289425287f097bb))) (q (q (w 0xd125efc7f309fe 0x17044e6864f0652 0x9401f832980f2 0xf441e784070812) (w 0x2f861718a4a8c9f 0x2d1a5f1c1951329 0x1745064b47885a 0x19441b14a0d80c2)) (q (w 0x115426b4651938e 0x129428e87f497cb 0x11fa28ec4890922 0x164c2da84910686) (w 0x14c429b854b00fe 0x9742af4be78892 0x271a5f4c5310a6e 0x154c4bc4beb97ce)))) (q (q (q (w 0x112c28583810c82 0x195432986830bf2 0x10241b3803f06c6 0x154e3f187ed080e) (w 0x2ce2329c29f16e1 0x1fd42fc8af10c92 0x112c5f4465588d6 0xcac30986c90d1e)) (q (w 0xf4401283288d07 0x170a194c03f079e 0xc2418682e30416 0x19641c3829f0fc2) (w 0x1aa432385f70aaa 0x1aa63cf87e30fda 0x152c364caaf17b1 0x1aa41b789798b36))) (q (q (w 0x2cd2354c4bb0886 0x8343304b3587c6 0x191c0e985550b86 0x13841bd851f0b36) (w 0x124425287f51632 0xf641f1872f0912 0x1e7c3f187ed07be 0x244c35b851d0dc2)) (q (w 0x2d2c19f451d8fe6 0x2c661f1891c8cc3 0x2ce608b80d70f85 0xd1235ec6bd0a41) (w 0x2d2e1e883cf004a 0x15342c185090b35 0x193e1c8864e8a13 0x19fa30ccabf0c31)))))) (q (q (q (q (q (w 0x110455fc67d16ca 0x2e3455283f896cb 0x1b4430c4b7189d6 0x26c451987d68c33) (w 0x1f5e1c8854d0c32 0x17e451986491739 0x141c2a687d70c32 0x11ac5f245f98722)) (q (w 0x270447c85088c93 0x19ec33e867f1226 0x14441864509887e 0x15342cf47d78b16) (w 0x24264848440973b 0x170a325c5f70c95 0x12025ecc209041a 0x160a0bbc49902ee))) (q (q (w 0x142c287859b148a 0x45a24cc54d0a12 0x2fb63be850981a6 0x193a5f7c0b70231) (w 0x19ac4d884bb0c92 0x2fc65b687568c93 0x156a5f9c08715e5 0x15122adc6130d96)) (q (w 0x24125fac8ef15c6 0x12442464bf78922 0x2fee49688ee97f3 0x2ff613083af0ab5) (w 0x2ffe2d0859b06f6 0x2ff62d08bfd0b35 0x1cbc0558a890919 0x152c5cc4a898fce)))) (q (q (q (w 0x3006559894a9733 0x164c601c5651761 0x12946018af0980b 0x2e34552833e9807) (w 0x23cc3424b8d89d6 0x301e0d2852a91e7 0x3026199833907f1 0x1f72562c4a91589)) (q (w 0x129c2444ae395c6 0x193a606c4511817 0x110433d89b10cd6 0x1d563aa84088c9f) (w 0xf8c607c2930e5d 0x12ec235864f144e 0x1fa43f387e30f3e 0x19ec2a984429823))) (q (q (w 0x28842f488e913ce 0x30443ee80b70232 0x1fa41c8877d08d6 0x19422a9c4bb0fce) (w 0x304e2048c1181ce 0xf7c1ec867106f6 0x247449a891b1582 0x154c4734c158722)) (q (w 0x1fac3f187ed182a 0x1fdc3fd87e90efa 0x154e25d87f50fce 0x126437c8b950fbd) (w 0xe443fc8a270a9a 0x2f9c3f846f98fce 0xd8428e8409138e 0x19c43608a8f06f6))))) (q (q (q (q (w 0x2b041eb83df07b2 0x24d457489971236 0x1fcc22b8a25123a 0x1f8c3f687e50aa6) (w 0x1be43f383910f3e 0x1fa43fd87f70fea 0x1fd437c86b10fd6 0x1fec3f4877d0fd6)) (q (w 0x184411a451d8fee 0x15540038537046b 0x166c0128477016e 0x27041e783d109be) (w 0x19f44d88a330c92 0x38c07380e90cf6 0x2b7c2208afd0c9e 0x2ec22a9c4bb0722))) (q (q (w 0x12945788a930ae2 0x137c4bc45558fde 0x1ac633e89c109ae 0x39c37cc3671399) (w 0x45c20380b5015e 0x25e6474866b0232 0x141c31786e10d51 0x1154358844312f2)) (q (w 0xf641f1872f0aaa 0x1e7c2a983d707be 0x1f9c1c884bb0fc6 0x1df43f487fb0fee) (w 0x1fc22aac51d0fd6 0x2bf427f8bdf0912 0x129424446a98fe6 0xd845f58408939b)))) (q (q (q (w 0x19c43608a8f06be 0x24d457489971582 0xf644e687f109fe 0x115c35483d707be) (w 0x1fb43f285550fe6 0x1fec3f5879f0fc6 0x1f9c3f487f70722 0x131c29845558a3a)) (q (w 0x17e43358a33080e 0x289c2a68afd0c32 0x1fec3f585550ff2 0x1f9c3f487f70722) (w 0x1df43f585ef0a3a 0x15565b188e68a3b 0x17e63f487fb15fa 0x11fc1e38c13080d))) (q (q (w 0x184c28a868f089e 0x2704547837b17fa 0x2ba44cb891b13ce 0xf645b187f111ce) (w 0x1fb425d85f907be 0x1fec3be87e70fc6 0x15fc3fa852d0fd2 0x17e64968118878f)) (q (w 0x244c48d86e117fd 0x2894270891d07be 0x1fb42bf83c70fe6 0x1fa43fd87e70fc6) (w 0x28921e3c7f50a5a 0xf1c513891d0aaa 0x15566068bf2878f 0x15143ef82411761))))))))) (q (q (q (q (q (q (q (q (w 0x166c053854b11de 0x14941fb84df0e5e 0x24b421e84af180a 0xfde33e89c10d0a) (w 0x29c30ccc0f0fb9 0xe24354c3d1016e 0x110433d89b107ee 0x11444e64a938ff6)) (q (w 0xb1c1b5886096c7 0x3a429f86510fbe 0x102435880d301ce 0x19ac4e08389080e) (w 0x1fb433d867d07ee 0x30421fbc4bb0fc6 0x14fe203840906ce 0x194a358cbab067d))) (q (q (w 0x7dc4bc88618c5e 0x10f404383890a52 0xfdc2218c05095e 0xf7c1ec83e30e5e) (w 0x1e7c25d8a9307ae 0x2fd43ee43f78ff6 0xfec54480a70ac6 0x194a2b1c7e70e5e)) (q (w 0x25e6564865383ee 0x25e41fd83b70ac5 0x187c49686391736 0x1fc45ef84410d0a) (w 0xfdc3f9891d09fe 0x1df43f4851d078e 0x1fc460187eb0fce 0xfdc3f9891d09fe)))) (q (q (q (w 0x1df43f4851d078e 0x1fc22b1c7eb0fce 0x25e63f984ff1806 0x1a52544c3c91441) (w 0x130c34e85c10686 0x38c5fe86130c8e 0x101c204835f06c2 0x2a3c60187f11512)) (q (w 0x24d44cb86e10ce2 0xf7c1ec89791226 0xfdc3f9856307ae 0x1e7c3f187ed0afe) (w 0x1fa43fd877d0fce 0x14741e385070a5a 0x252c3ef43f78fd6 0x8ac2fe87dd048e))) (q (q (w 0xe2455f854b0a8a 0x15543f88685125a 0x11c42c544c38882 0x15543f884c3079e) (w 0x23e433d89b1123a 0x1f72261c4410cfe 0x3a43ef82470bce 0x2e642a245558456)) (q (w 0x3a43ef8555058e 0x24b41c4811701a6 0x19f44e086850c3e 0x91c52945638882) (w 0x12fc3ef87dd0b42 0x101c06980e9016e 0x1fcc2b18adf07a2 0x26c433589c10986))))) (q (q (q (q (w 0x2474220867b0cfa 0xf1c1fb87f9144e 0x1fec3be87e70fd6 0x2dba1e3c51d0fd2) (w 0x4ac3978b13043a 0x4c43f0812f0e0a 0x1fac2f783c687ef 0x13ec48e43c78efa)) (q (w 0x12ac2c944c38c9e 0xd945a3833f178a 0x13ec06d86830eae 0x28cc489840911ce) (w 0x1fb43f787e50cd6 0x15fc3fa85950fc6 0x13ec34143658976 0x19bc4f386c315d2))) (q (q (w 0x19ec221837b0a7e 0xf5c1ef83d906ca 0x1f8c3f684bb0986 0x1fd41c885950f3e) (w 0x1f0c32343658afe 0x110c203837b06c2 0xf6433d85c90ce2 0x2474489893507be)) (q (w 0x1f8c3f687f3144a 0x14763fa83910f3e 0x12ec1b28a270985 0x1e7c3f187f50a3a) (w 0x192433d43658fce 0x19545f2451d8882 0x12ec3fb8a331226 0x18bc32985288a7f)))) (q (q (q (w 0x289c27585070a7e 0x14741eb83e30e5e 0xe443cf87e309d6 0x14da28ec7e70fee) (w 0xb1c263853f8456 0x19ac51987df080e 0x19ec069868101d2 0x158e220891d15be)) (q (w 0x2fa41af86130d95 0x2ba433886c1080e 0x1fc422484ff126a 0x289c1ef83d9139a) (w 0x1fcc22b856307c2 0x1fdc1c883650a3a 0x1f9c3f187ed0fca 0xd962ca87e90efa))) (q (q (w 0xe2456f8329080d 0x239c27d84510a82 0x19ac4d884bb123a 0x1584194c4410cf6) (w 0x14763fa879f0fc6 0x239c2a58bf70b05 0x1e7c3f1891d0652 0x110433f88f90fea)) (q (w 0x1fa43f3851d0ff2 0x1b24397432986ca 0xf5c51383e30ac2 0xd943f383290a3b) (w 0x150a194c7eb078e 0x147448e45638456 0xd943f38329144a 0x1862194c7eb078e)))))) (q (q (q (q (q (w 0x16ac3408b09156a 0x13ac3f487e70ac2 0x16ac5e684328a3b 0x12cc2c1854b14ca) (w 0xccc19a89650922 0x2d6c26b45ef89d6 0x23e428e87f90bde 0x1104342867f125a)) (q (w 0xca4275877d0fde 0x17be1e387eb06ca 0x14a447481f710c1 0x289c1f1851d0e5e) (w 0x1df43f384eb0bde 0xca43f583c706ca 0x18544778ae28a3b 0xf422f7c22b014e))) (q (q (w 0x1cbc05385ef15b6 0x1fc42c98b59175e 0x13fc5ef892d1362 0x110448e86850cf6) (w 0x15843f987ef0fca 0x8ac4c085e68bdf 0xa4c2a189970fba 0x164c397845317be)) (q (w 0x17bc1eb83e315e2 0x1f7a2f7c7e50ac2 0x1f742648247057e 0x8ac2aa8b090816) (w 0x1a040748aea8993 0x29f42a2455581a6 0x13242aa84090712 0x187c2e5866b11f2)))) (q (q (q (w 0x1a1433d867f125a 0x1fe45138441123a 0xca428e87f30bde 0x1df43f387eb06ca) (w 0xfda194c3c70fd2 0xca4098812517e2 0xca63f5877d078e 0x1fa21b2c18d0919)) (q (w 0xca43f587fb082a 0x1f741228554878f 0x45c4a5895b0fbe 0x14760cf848c8993) (w 0x1a0404e81410215 0x1df426481170e5e 0x2d2a264ca0d17da 0x1bba2aac9c70c86))) (q (q (w 0x1b122f7c2cd05f2 0x17f634185550cce 0x111433d89b10d51 0x1fb42bf85fd0702) (w 0x104420985950fc6 0x17f623584bb0722 0xf3c2aa834b0b15 0x19ec33f89b111f2)) (q (w 0x104420987e30fda 0x17bc2d6461588d6 0x265c29885130a96 0x26ac22586390d82) (w 0x155431d86690cc6 0x18542228381138e 0x1fd43be85fd0ff2 0x104c20787e30fda))))) (q (q (q (q (w 0xca420b87570822 0x1fdc3f383910fd6 0x11ac1e384bb0fd2 0x18e40fb85ee8bfb) (w 0x14c425486c70a4e 0x111c2d7854b179a 0x17f44b584eb14ca 0xca420b8757081e)) (q (w 0x1fdc3f383910fd6 0x1c122f7c3c70fd2 0x19ec2e484370992 0x239c264c913126a) (w 0x17bc22a896b0fea 0x105c3ab83c7081e 0x17be3f487eb0652 0x199c22283810aa9))) (q (q (w 0x289448989350cf6 0x17f63f187ed0fea 0x186619c84f116a1 0x2f4419f85731559) (w 0x1fbc3f284a9094e 0x273430c84890c93 0xf1c207846b0bfa 0x1fac19484110826)) (q (w 0x1fa43fb87e70722 0x18663f285ef08ae 0x191c0da83610b81 0x14dc012834100f6) (w 0x1a8436083d1079e 0x24d457486670ce2 0x18643f884ff0892 0x1f8c3f685ef0fe6)))) (q (q (q (w 0x104420983c70f3e 0x1f9c1c887eb0652 0x2f420dac7e90fee 0x1fac19482a11796) (w 0x6d451383e30e5e 0xf1c3f587e90fce 0x17be0cf818e836b 0x9a424481a31559)) (q (w 0x11442a48541091e 0x6145d680868c33 0x12cc4b2408788a2 0x16bc29c8bcd087a) (w 0x103c4b584eb14ca 0x162a29cc4170eae 0x15544d886d117ee 0x1fe430a84450702))) (q (q (w 0x11ac30c80870712 0x104c20787e30fda 0x6d429c87f50822 0x21e3f58329078e) (w 0x1d5c1e3840f0991 0x239c3f58329082e 0x14e43fa87e7010e 0xca41e381b50fd2)) (q (w 0x172408b40878fd6 0x17f449a84010993 0xca42088413144a 0x14e63be87e70fd6) (w 0x2ab22fec1a517a1 0x14ac2fe85690a3a 0x11ac29c87a10c92 0x1fac19483c7036a))))))) (q (q (q (q (q (q (w 0x1a044d187de8a3b 0x16b45588543059a 0x161c3fc4539881e 0x188c29c854b0ac2) (w 0x13fc4cb8ae911f2 0x1df428e87f108a6 0xca40da83c70fca 0x1fa404387f30fd6)) (q (w 0x15845578bd0810f 0x1fa40da83c7144e 0x21c1eb87eb0652 0x6d619c84f2810f) (w 0x11142c5851b0619 0x244c4bd88f90c5e 0x161228ec935132e 0xe441e8453984c2))) (q (q (w 0x4c45b683f68bfb 0xe441e743f78efa 0x105c1fb87568c2b 0x1fac19480870fd2) (w 0x15344ce4087878e 0xf1e4a982c68653 0xfde053839115f5 0x46230cc98d0579)) (q (w 0x15bc2d64649814e 0x195605289628ca7 0x16aa340c5690b59 0x172c15e46838ad2) (w 0xe1435e84368d2b 0x1aa622885428d3b 0x249a35ec0df0811 0xbcc3ac46c988a2)))) (q (q (q (w 0x1bbe20a84171032 0xb2215bc415056d 0x10942f84705837a 0x1d5e2a288148be3) (w 0x1e7e172842513b1 0x204a3d0c1bf0595 0xfcc57e47df841e 0x10544bf8bb68fcb)) (q (w 0x1fb637a89548fd3 0x1d5a3f7c4f91519 0x2e123abc54b0a9a 0x3942e047f187e6) (w 0xb8418447f381c2 0x7e40fe85ba8feb 0xb544af8bb68ff3 0x38c07385be8ff7))) (q (q (w 0x257e1b784e890c3 0xc224bcc41716ad 0x7f40b2497f859e 0x99c165498d83f2) (w 0x4c3d24a0d8592 0x201a513c80d002e 0x7c42464a53882a 0x140427f87dd101e)) (q (w 0x2594544c8111446 0x26c42aa4a8d86ae 0x19ec1c884110826 0x4bc21b8805100e) (w 0x2004031877f0e0e 0x13f43ee84fb1016 0x203c4088905102a 0x2a3440984fb09f2))))) (q (q (q (q (w 0xd1c1eb8a531032 0x7c42f74a5386ae 0x193c40345ef8056 0x4bc3d18801100a) (w 0x1f743bf80630e0e 0x17bc295881309fa 0x241440a84bb091a 0xd5c52983d7101e)) (q (w 0x204c1ab8a88951b 0x2a26546881109f2 0x24b40df85090591 0xb3416a86850ffa) (w 0x1ffc09889d90882 0x14ac3bf81f70432 0x20443ee89651032 0x13ec27f85031026))) (q (q (w 0xd5c1eb8a531512 0x17bc2464a539012 0x203c27c88130a56 0x12942f7c81109fe) (w 0x203c27c88131812 0x289a544c81109fe 0x17bc3d284a90486 0x1f742a2806700ca)) (q (w 0x203c27c88130a02 0x2d922f7c81109fe 0x2b7a546c54d082a 0x1d640748a93882e) (w 0x289c17882fb0ffa 0x4bc54688190b5a 0x62c40b80630e0e 0x122424784a50952)))) (q (q (q (w 0x17bc40a84570722 0xcfc1de83bf076e 0x202440288071512 0x1f74409880f0efe) (w 0x204428084f909fe 0x294c1eb880d1006 0x289e0068a268bdf 0x88c18a82f50536)) (q (w 0x1cc438387ff0eb2 0x4ac0978131024a 0x154c544c11d101a 0x202420a877f100a) (w 0x17bc1eb87a31002 0x2f922a9c807102a 0x25942758b71094a 0x154e2f785531032))) (q (q (w 0x2a361df83b70a81 0x254c20a8c010ff9 0xedc5c685451032 0x20344018339077e) (w 0x7bc26d4ab187ae 0x2ac419f84ed0a52 0x2024544806500ce 0x203c28187dd0efe)) (q (w 0x17bc529880d1006 0x1ac2544c553100e 0x154c5448451151a 0x17bc529880d1006) (w 0x2a342c687d48aa7 0x1ac648284510d92 0x13bc3fe82f30b5d 0x24b440c87591296)))))) (q (q (q (q (q (w 0x1a142078415082e 0xe1409784450986 0x201440388090e0e 0x1e8c40080630efe) (w 0x1b2627e87dd0976 0x252c2d686ef0ff9 0x1a1420a892d1032 0x1c1c09784370986)) (q (w 0x1f743d1880100c6 0x2014404877f09fa 0x201c1df83bd0976 0x1ac440a86c9067e) (w 0x294c1eb84fb101e 0x204c2f78803101a 0x6fc16444c38aa6 0x17be2288a8c8aa7))) (q (q (w 0x16b2358c54d0b05 0x105421f46c984ce 0x27e605389f894a7 0x122a544c4150b35) (w 0x103c2204ab18302 0x1f461db87d0957f 0x262e220898b080d 0x2b8e20689e9079d)) (q (w 0xffa575c2410589 0x289a1fec3fd066a 0x92c16343ff901a 0x2c4e17a83fe944f) (w 0x2bca5a3c1a30321 0x15942a14b5189ee 0x6040fa4b598482 0xb2404782c496b7)))) (q (q (q (w 0x42602c810896cb 0x28ba5b6c4a50919 0xa6c1ff4a2f81be 0x36c08b4b6f852a) (w 0x2e56166830a96e3 0x14ca5ccc1370ea1 0x28ec13c4b9b8466 0x28ee2c9854b0a62)) (q (w 0x123c24881730dcd 0x99c1804bb18912 0x26864d0830c978b 0x9325e5c08b02b9) (w 0x2f362a4854104d2 0x2e225e8c8f90b09 0x68c0c74b89837a 0x13725efc489091e))) (q (q (w 0xd5c2464be5838a 0x16ac1ba843297cf 0x8cc29a4be98b5a 0x2fb6360853497d7) (w 0x9d25f8c60d03c9 0x116c5254bf38466 0x266c13a4bf5863e 0x1a843494bf78c5e)) (q (w 0x300e015848e8d27 0x1672602c6c10a6d 0x5ec4534a45948a 0x303e2a288ac981b) (w 0xae2608c4a50915 0x14aa609c22d05b2 0x14c5254c15946e 0x25c07c405180a2))))) (q (q (q (q (w 0x15843ea405381ba 0xf9206eca8d012f 0x2abc2c9826508ca 0xc8404980dd182f) (w 0x3762b085430a82 0x202260cca8d0fa9 0x2dc1e84c0d981a 0x307617287669837)) (q (w 0x20fc3c1812f0e15 0x4740368951183f 0x308e05b89629843 0xc840498c19182d) (w 0x1d4260bc5430a82 0x29d431f4c198272 0x1c8410b884a94eb 0x4c006868c984b))) (q (q (w 0x343d44c27917e 0x7d2614c8290026 0x4c006815b02b2 0x1e440094c2b82e2) (w 0x30be3c8800c985b 0x30b66178c2d0d11 0xac0258b650d11 0x2cda617c2c903ea)) (q (w 0x30a259bc1f50096 0x5c40ad4c29802e 0x30ce5b28b369863 0xb22615c0171855) (w 0x1e446154c339866 0x1e4400b8c2c986b 0x16ac1e08578985b 0x29142c24c378b5e)))) (q (q (q (w 0x4c00b87ac948b 0x255a61cc843001a 0x161a61dc5430776 0x114424749099212) (w 0x30fe228848a987b 0x7d2620c26b0589 0x31160d28c438342 0x15e2623c3b9073d)) (q (w 0x9946204a7994f2 0x15de53c85769883 0x29e620a84170eed 0x312641284170eb5) (w 0x149a625c4170eb1 0xa740064c4d89d6 0x105440c4c4f852e 0x1d9421288a098a3))) (q (q (w 0x15343904a7994f2 0x15842d54c538e4a 0x241e48385fc98ab 0x13ca62bc449101d) (w 0x16ac0df8c5986ea 0xddc02c4c5b8b5a 0x13721bbc1070216 0x152c56d4c5d837e)) (q (w 0xba46228c2a95b7 0x28ae53c8a2a98bf 0x1512630c1bf1889 0x16b2631ca270122) (w 0x1a72632c5ab18b2 0xc1a633c3f30276 0x8546164bf797ee 0x21c0c4879298d3)))))))) (q (q (q (q (q (q (q (w 0x1a22635c50109fe 0x72a636c05d00c2 0x30b2637cc45009a 0x2d3c5324c718442) (w 0x12942934b4f89d6 0x15bc17885aa98e7 0x74c1b38be298eb 0xc2422184810996)) (q (w 0x19ec49086a3061a 0x244c2d983f10c72 0x1ca409c891d0c7e 0x284414b82990f06) (w 0x1e3c3c2877916b2 0x132e3ca84ff04ae 0x132a5f1c6c30a6d 0x1e4c22985930922))) (q (q (w 0x10cc1d183bd15e2 0xe8e07a840f0f0e 0x1e32229c6e51485 0x12bc5ae87510746) (w 0x15bc3c887870a56 0x13ac26f8bb906ea 0x23cc22043a398ea 0x1ca43c1813d0997)) (q (w 0x164c1eb8baf052e 0x103c2b787910f0e 0x7dc291878d11e7 0x2ee463a83750746) (w 0x31de2588c068747 0x14aa1cac3950a65 0x31dc6164c79842a 0xe521d1c3a318f7)))) (q (q (q (w 0x1e4c1198a1109fe 0x684148848b0efe 0x1e1c5e3879508ae 0x15843cc854b0962) (w 0xe5655783a30f02 0x1bb263ec56f0b25 0xdc404c834d07c6 0x3e422184410466)) (q (w 0xaec35e805301f6 0x188433585e512f6 0xc2431786310c6e 0x1e2c3a882d301be) (w 0x4f42d6840f16ba 0x1e0c394877f0f1a 0x9ac14b8299050e 0x1e3c3c287910f0e))) (q (q (w 0x16aa029c4af0ade 0x14c63e409989d6 0xe8c3c08395185a 0x1e0c0998b2480a7) (w 0xb3417d82f70ea2 0x13c45d787290b5a 0x13fc3c387910b52 0x1e4c2c68a650f2a)) (q (w 0x7dc29440f9894a 0x16ac17b878312f2 0x1e2c3a8833f09e2 0x1e3407c8b5d077a) (w 0x12c4257858d185a 0xe8c3c087910f0e 0x23ca029c05307ae 0x13c43c6852b03ee))))) (q (q (q (q (w 0x3e60298c7b0a4a 0x3ee57486a10999 0x14e0298c071859 0x15bc1b8c26b0b59) (w 0x14e07c8053072b 0x16b207cc4170f15 0x6c426643a385f6 0x179620a878a8b1b)) (q (w 0xd5c48246bd8882 0x23ce0088be486af 0x1d82603c4ad0915 0x129c19f476187d2) (w 0xccc5a844ed89da 0x2d462b484ed0972 0x8f42a183bb0aca 0x7045798bdf185a))) (q (q (w 0x68c3c887870012 0x31ee4828451091e 0x714049818b0d11 0x15945ac85410a86) (w 0x1a240c581c498fb 0x15042a180930482 0x31fc2b58b5098ff 0x1e443c38c2d18fa)) (q (w 0x2414228848f0346 0x16ba5a8caf318f6 0x2d4426e4c7b881e 0x4f44314b5188a2) (w 0x248e49185b298fb 0x31fe40b83e90e61 0x320639683e90d65 0x320e1f083e90e7d)))) (q (q (q (w 0x320c3a683e3115d 0x21fc1f9873a990b 0x32261f98728990f 0x9a429e809304a5) (w 0x3214643888c84a7 0x22a41f187468a7b 0x1d2c1f188ac990b 0x13602681f49917)) (q (w 0x30b2646c37900b1 0xa5c6164c8f843e 0x1e62649c29d1923 0x325e3c98c9596a2) (w 0x2f4a64cc4b10a55 0x5c35a4bd3823e 0xa5c45b8c4f0026 0x26f42204c4f853a))) (q (q (w 0x11941fd85929937 0xcdc2348c9d867a 0xb240de8bca993f 0x181432b4ca1858e) (w 0x1bfc09f878c8c0b 0x29cc290465792a2 0x87c1ff4951881e 0x328e10e83fe94e7)) (q (w 0x253a652c573067d 0xce41fd494f8a02 0xc8c22b4ca78666 0x32a61458b6e88af) (w 0x321a60fc657183d 0x5c1f24c839906 0x125627d849487cb 0x13b20abc15717e9)))))) (q (q (q (q (q (w 0x285c32244ed88ce 0x1bb618e86ec8c8b 0x2ef22adc4610ab5 0xc6c3284bbd87c6) (w 0x1e7e09c879e8ca3 0xf9224bc45d092d 0x92c63143e582e2 0x1636280858c97eb)) (q (w 0x1fc25c4c0111711 0x86459147f1827a 0x22c4092877698c7 0x30a64148c28990f) (w 0x32ae1dd857d0a85 0x25c2656c1871751 0x11242404caf85ca 0x11946158aac9963))) (q (q (w 0x25ec2204cb38a56 0x7d402681ca996b 0x32de1418c2a809b 0x2ab265cc691089d) (w 0x29fa65dc2890506 0x119c2934cbd91f2 0x8f461c4cbf88ca 0x330e2488a009983)) (q (w 0x1f52662c0670d11 0xc3c2d54cc78f66 0x12865bf84a09993 0x1aca5bfc067140d) (w 0x332e0068013002e 0x17f443f4ccd9186 0x33464568ccf9122 0x222c669c54d111d)))) (q (q (q (w 0x14941bc87b499ab 0x30be0df8c2e8f6b 0x167a66bca350551 0x2fa4c9cb4d1326) (w 0xde402d4cd98052 0x336e031814886f3 0xb1a66ec2e91855 0x1b941634cdf8112)) (q (w 0x2c6e2758b1a99c3 0x14a2671c4d50a4d 0x152c5e84ce589d6 0x33a61238c3a99cf) (w 0x231a298c3910a61 0x33ae46188bf0a9a 0x1acc43d854d184d 0x33ac0068013002e))) (q (q (w 0x4c00b815e99db 0xf92677c463001a 0x5c0ac4cf18476 0x237c2a688da99e7) (w 0x1dcc20d889c99eb 0x18ae2fa862a99ef 0x205467cc54d102d 0x33f605385fc99f7)) (q (w 0x152267fc1bf1865 0x3542e04d018122 0xe1422140d581ae 0x340e67882ca81af) (w 0xc52682c2470589 0x2f643234d07828a 0x342e1f485fc9a13 0x15e2686c48d0f25))))) (q (q (q (q (w 0x6d66328c37036a 0x6d22bcc3851215 0x7b42474d0f84da 0x12c0794d1188ae) (w 0x31a663481f49a27 0x167a68acafd0f15 0x14aa56dc40915b6 0x346610f8d178952)) (q (w 0x1df468dc21116b5 0x1e5c4ff84fd1282 0x4d414d87289283 0xba461682eb0ea2) (w 0x347e27d87929a3b 0x31a24a0c7971282 0x13fc3be8795037e 0x68c25487930a06))) (q (q (w 0xabc4a0821f0a56 0x2c824a0c2e9185a 0x2abc2a58b219226 0x3452634cd1507ae) (w 0x31a43cd878907c2 0xba461682cd1a3a 0xbb43ce878d084a 0x25064a082eb0ea2)) (q (w 0x31a63cc8b510f29 0x1b9a68ac1bf1a35 0x9da373c3e90156 0x31146774d1b8466) (w 0xa5c6774d1d9882 0xa446774d21853a 0xbc41634d23850e 0x18d631a83069a4b)))) (q (q (q (w 0x1d0c00980170e59 0x1ad2693c743001a 0x22dc00b8013001a 0x5c006815a9a53) (w 0x9ac0d081711a57 0x33bc6554d2d8502 0x1204349858c9a5f 0x1404464469382f6)) (q (w 0x3643b24d318a06 0x34d608b894b1a67 0x34ca69bc60d129d 0x1a4c6144d3381d2) (w 0xc4461582c51646 0xffc0b8815b09be 0x13fc2918491051a 0x1a34252868b0892))) (q (q (w 0x278c0098017001a 0x34a4677846707ca 0xc4614e829709d6 0x5ec2c68a7104e9) (w 0x30a465982330d27 0xa341ff84df05da 0x129434584490a46 0x4c00b800d0d1a)) (q (w 0x33bc23383e513c6 0xa7414b84eb1a52 0x148c188831494e3 0x318c0fa431194e2) (w 0x340ad8159155a 0x119c00b81710026 0x1a4a538c29d052e 0xb12349c2330892))))))) (q (q (q (q (q (q (w 0x1a4c6148b2385da 0xc4453884890d16 0x34a44f1868d02b6 0x4c1f28017001a) (w 0x13ac1ff8cef02e2 0xa3414b846709be 0xea459d4311853a 0xd2c0cd84a306d6)) (q (w 0x121426985370a66 0x6c434981e50902 0x24844cc85030892 0x185c360861b0d46) (w 0xd2e0bd823304ea 0x12161a58a61189d 0x278c6138b231852 0x56c33c862d0d16))) (q (q (w 0xffc2bf850702ba 0xa740b88cef051a 0x121461344a3852e 0xabc4ae81c513c6) (w 0xa341ff857f0a0e 0x76414b829d19de 0x121617685aa838b 0x217c45a81c51052)) (q (w 0x128c006846908b2 0x716188829d052e 0xd2c6278cc91899 0x30a44ae89e3184e) (w 0x119442f88b5090a 0x714009846908b2 0xffc188857f0a0e 0xa5c14e8cef051a)))) (q (q (q (w 0xa7c19b8c9c838b 0xa740e2801708d2 0xa7467789cd052e 0x32fc61541c5852e) (w 0xa5c0e28aad0432 0x195440241c5853a 0x29439d43118e76 0x5ec2e34337816e)) (q (w 0x1d2c1f9891c8697 0x105c3de4459915a 0x5c00686af0f82 0x343e044a38026) (w 0x1622e3c013002e 0x11e088810b008e 0x642088c0db0eb5 0x1a4e0d086798056))) (q (q (w 0x1ccc3c080a71041 0x1cc4053880490bf 0x4ac38a4337866e 0x24e44a54a71824e) (w 0x4c00d4c4f83ce 0x171e45285c698c7 0x4c00b800d0d15 0x5c6134c9d916a)) (q (w 0x28660bd8a189967 0x18fa5f8cbf10c7d 0x208c664c5011a6e 0x4bc6274d379132) (w 0x1c843cc85010362 0x240c5e94d3991aa 0x34ee05b82789207 0x2dda69ec0d917a5))))) (q (q (q (q (w 0x6ac0f24d3f8482 0x3506094830883cb 0x350e16380d30235 0x46a6a2c66d1699) (w 0x78413c4d47925a 0x188c4c08935057a 0x35262f485eb0b92 0x42c08380570861)) (q (w 0x41e264893480af 0x282a218c66719a1 0xe445f544c98402 0x16142378bf297d7) (w 0x244c31f86d10c3e 0x15d64b285749a97 0xaec29a84010b3d 0x353631186c11382))) (q (q (w 0x353e23484650b25 0x81654382051091 0x163234bc69712a9 0x85c18a4a8789c2) (w 0xc8419886449aa3 0x106c4c943318646 0x91c2a2464585ca 0x186630c840a9327)) (q (w 0x162c0cd80211495 0x23e418680c707a6 0x19fc31c85e31362 0x110416886850cf6) (w 0x177c33f4a4b8fe2 0x26c1b680c5088a 0x16d433b85d30852 0x39407080e90fe6)))) (q (q (q (w 0x23a42ee442981b2 0x8406386778232 0xf441e983a70852 0x292c20788a1167e) (w 0x224c42a87bb014e 0x4a407080e501d2 0x292e4b683088853 0x29c094842905aa)) (q (w 0x98c2ef80c48853 0xb3c4bf899d0c66 0x21f444880a70852 0x30c641812901d2) (w 0x28c4d182808853 0x6844748621022a 0xb3c4bf82ad0c5e 0x30c153812904ae))) (q (q (w 0x23a408b42a78606 0xc246aac62f1aa7 0x16b26acc1291aaf 0x45a53ec40f14fa) (w 0x2c142204d5b925a 0x1b6a6aec129160b 0x223c6ae8a7d1ab6 0x356409482cd05aa)) (q (w 0x10a40618c8310fe 0x1efc1be8af494fb 0x173c2fa832b0066 0xb4c168809b0baa) (w 0xd540108077063a 0xc3422e819b076a 0x3141e883d30612 0x18bc2c58587018e)))))) (q (q (q (q (q (w 0x23a447c85df1356 0x29f40538ab50bd6 0x15fc6418429054e 0x2cc2019c1290186) (w 0x313a153c805066e 0x1f22214c5010362 0x23ec18345cf85c2 0x108424b47c98b16)) (q (w 0x108420e8646892f 0x2cc620a887c94fb 0x123a627c18b091d 0x8fc1634d598312) (w 0x357e66a85849abb 0x25da250c2e30941 0x18c3884d6181de 0x359617887b89ac7))) (q (q (w 0x2e6e4458cd51735 0xe5a6b3c4511109 0x17fc0be4d6981d2 0x17fe01185bb02fb) (w 0x110a522c3051489 0x13e43814d6b882a 0x2a2c21287628e07 0x25da6b6c2cd05d6)) (q (w 0x28c415c4d6f80ca 0x7545a04a318a66 0x16841d28367069a 0x1b8420484430882) (w 0x189c310867112f6 0x3a43fd82bd0c32 0x186609882d5082a 0x3942da47fb90fa)))) (q (q (q (w 0x35ce074887c9ae3 0x35de3108d75857a 0x35e641d8131148e 0x1144603c181180d) (w 0x139e2f984e69af7 0x20ec0d582d51af1 0x22244f8852a8be7 0x3ea6bec46b1af3)) (q (w 0x18fa6bfc4f909c2 0x17cc43f46958d2a 0x22222f9c8210f12 0x8543dc4d819652) (w 0x36160988b249b07 0x137c6c3cb310b41 0xc2431889c109b6 0x362643f82d50262))) (q (q (w 0x1e226c5cd8510fd 0x362a6c4c83b1b12 0x2bf443e4d8b85aa 0x36266c488869b1b) (w 0x8c22587f30d21 0x9d468d82bb1736 0x21444cd86211466 0x8cc16a85950f6e)) (q (w 0x14345a040239116 0x7541d6835306e6 0x161c2c28b9d0b3a 0x18bc36886e112aa) (w 0x21444468cd50046 0x20ec16a85951102 0xaea011c8051116 0x20ea0eac6211ae6))))) (q (q (q (q (w 0x35da1a9c7891b16 0xb546c382d50982 0x4c418486311382 0xdce43f883b05aa) (w 0x18ba260c13110fd 0x130416a830906e6 0x36243c483531076 0x1bca1a9c8210be6)) (q (w 0xdce3c4887d01d2 0x17ce2a483bb073d 0x1bb2379c17304f5 0x110c1b383a5069a) (w 0x19ec56e84090882 0x17a4474806f13ce 0x194033894b12ee 0x1bb620a80e91102))) (q (q (w 0x1e2443e852d10fe 0x279c56d4d779042 0x24dc4a54adb9382 0x1ee26c4c87d1b0f) (w 0x363e14a8d8b8536 0xaec31385c91295 0x363c1534d9181d2 0x222c3c4887d01d2)) (q (w 0x35de1a98d771042 0x364e0958d8f0e75 0x263e15e898f0235 0x1e246bb8d9310fd) (w 0x14f448f435386a6 0x14f42bc4d7790fe 0xe146b5457990fe 0x365620d887c9ad7)))) (q (w 0x75618581d50c5d 0x16d26c8cd9110f9 0x36455d4d978166 0x85c6834abb85ba) (w 0x3a420a8b8a9b33 0x221c61f88849b37 0x67c44484f909f6 0x6cec215034e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,125356406538375),(9,125356406538379),(11,125356406538387),(13,657604719695413264),(17,337600321027116741319271068132989670481951),(25,544971292999409689),(33,15680065752117033402379),(35,66498447197151379519078544),(38,1053944579198673062),(40,16616688715103144019930474951534026758),(41,139104932995102),(43,623985859804967667872587481233),(67,1425454),(75,1139547611231699156),(76,1139544862318485692),(106,123615100178952994481725446),(107,12987016787981905428497),(110,139104933011682),(124,53332555317277),(125,495455339820105770),(131,60475287265306),(132,544755278406032920444406988938),(136,6862891406993494630427),(167,80273610948643),(171,29922832695026112912244742),(172,873790146729820294),(173,873792345753075846),(174,873796743799586950),(175,124804368777350),(178,14905419600110310195234),(179,873791246241448070),(180,873797843311214726),(184,13087703208),(187,108203325463027739284398121),(190,14352026281799475060742),(194,1139547611231781084),(199,819750800968704134),(200,1035927981128999046),(218,76473708765688922161774772),(219,2028384577127457100133599765872650),(220,10994736874783114616842),(221,10994736881380184383498),(226,139104932995265),(227,128655344124075),(228,128654538793098),(229,128655344099466),(230,1053944579064422538),(234,212945334015529173720911577119),(242,11142603596533210669094),(258,8855301942176215605295),(282,14757656497436332810258),(283,127558852821161),(284,11289920815357093109778),(294,837769598330101906),(295,1089973376620331187),(296,1089971177462849682),(297,134704335896755),(298,1089973376620322962),(339,450656117724162254930811543578),(341,1441187618040840209),(347,309514329630174497402702397472),(392,6715299437255992803359),(404,37783396492985339442855968),(405,14794739153262386675778),(408,138555110088899),(411,100065758928919),(418,1468229558448218118),(421,33249297426078882108661782),(425,837769597994115158),(427,1094503917571219657),(433,1486246156249423882),(434,127558852468871),(440,139104597278901),(441,495443242037764146),(443,56825417187140972093505674),(444,130302598029450),(458,139104932823221),(459,12470404365078758055954),(460,12470512451469814947858),(461,12470512453668838203410),(462,16242082003),(463,14228807826),(464,16242073746),(465,1139544860908757149),(477,133605831123122),(483,73449401725068866288173190),(493,122408203798455938494070850),(498,125356406628520),(507,34759975017706602023346201),(510,16644776088),(511,100067639099446),(532,32342123247851515010088991),(536,1932177287492075542),(538,16913244316),(539,12987016787981636993041),(542,8966176081197418266670),(549,194620672491619),(550,194621209362531),(551,194621209395299),(553,1053945129290023083),(554,16242229475),(555,16242262243),(556,73145620441881707230756896),(578,1139544861982597307),(586,13577312604388663763017),(587,170161290163813531935665755039884986646562),(588,309521584070648515997811310680),(591,2271889873848535090615370251567138),(592,170161124010311583847022587192187034075170),(593,1026919682362540125),(602,12765561280205473407007),(603,1117020816129196200),(604,1117024664621220008),(608,47283362340895),(609,119309226336310),(612,2398288416358994722833),(613,3579082729848245190688),(627,2271899778577775211286597128749090),(628,13429788193594314162220),(630,72846525446946367144100034),(633,131957302051020),(634,138554371817676),(635,138554573168844),(642,14352071353534306369582),(644,157240564908063),(651,13872496542763753250865),(654,36574175502952482124341280),(664,13651113095330339184727),(668,1693419987324608565),(670,16644243545),(671,1666430276136091730),(681,1058449279075868826),(682,56826565873199333472240387547522990146),(685,297140974714950986839901093940),(686,13724936101522781667380),(687,13724936103172250435636),(689,134156727894067),(698,74962440810706743259365588),(699,9150688575525389566132),(700,614064203131328517781269512209),(701,1135041812513849524),(702,1135043461982617780),(710,13355929156955920621615),(729,3473518),(730,14351864145614343323654),(731,2941038),(732,11584965138294637936671),(733,14315123789751604543522),(734,2312442300355490579888528234397714),(735,14942159955973048975366),(736,15089733908562725388294),(737,15089887040847405711394),(738,231450889044006),(739,12080971872),(740,3514655),(741,3547451),(742,227052842532886),(743,123617277192009961460531234),(744,262474119589653374185372729350),(747,3350805),(749,3318039),(751,3449113),(752,3514649),(753,3547417),(754,68725987057694),(755,1396163716932059167),(759,1094503917571219669),(760,4612122915974116802589),(761,133605830836370),(762,14794739135668052885538),(763,14499591248083033849922),(764,238046415151126),(765,14905473675745592918062),(766,12618090910408166268950),(767,2069053383298060412922936460328983),(768,3186987),(769,563013732478582844),(770,2711851),(771,1022595298862823700555704303647),(772,166579703005222),(773,60476361138214),(774,3547439),(775,3186995),(777,14942313105852063088706),(778,12618090910408166268998),(780,170159794802593255868650828357602610855967),(783,3547447),(784,3383611),(785,3416379),(788,3121467),(789,11695686131284848214050),(790,80273610948675),(794,4058576463180450881574),(796,3547457),(797,3187043),(798,2028448957264014187361744988487686),(799,3539054),(800,14647165200672710262850),(801,3187015),(802,37783211917454912755327005),(803,15052993570294320398402),(804,1288077324331507737),(805,12064621030353373036610),(806,3318087),(807,156547503123621811077211596800598703620128),(808,32040223946946570214768650),(809,1139547609687883957),(810,247725469443809305),(811,9664208929),(813,3187027),(814,3318099),(816,5132066196407620016681475903127746),(818,66527836307544),(819,3514711),(821,3383643),(822,2842911),(824,3514715),(827,154483531440150),(828,126456052383911),(832,1139544311153000629),(833,1139544312226742453),(835,3285347),(836,80273610948638),(837,1035908187906162790),(838,1089951383434608754),(841,15436529831),(842,495428948319354906),(843,37782916774043986845720624),(845,111829918476953286232129607),(846,279807698323468961896357691409),(848,3416427),(849,3481963),(851,16174129257),(852,1099011915513651378),(854,1080944184179867760),(855,702641815480746012),(856,13872514559911175979096),(857,1116972981198831736),(858,1053922586415644778),(860,3481969),(861,15705358563),(862,12987070831177165439006),(863,1860050425496748082),(864,3416435),(865,3449203),(868,1139544860908757171),(871,139101174456473),(874,132506721984687),(875,3579060201952221806617),(878,86441553801713006451875865),(879,1441187618846146589),(881,3121262),(882,128654538793115),(883,4464580488031405129753),(886,3549731200106828606501573938642975),(887,57128644878783260614418486),(888,563013732478582876),(889,1396207697397170198),(890,2629742),(891,563010433809350716),(892,32039522930116279035576326),(897,563012083009585200),(898,846779546028163211),(918,684627416971264024),(938,3394610782210772688922),(939,63475320946320323218677814),(944,4464634531228745654297),(950,8486340029205837258813),(957,231455318671448),(975,4612122915974116933661),(976,1058448728716075162),(978,819735405792378934),(980,837749804301860922),(982,864771402066083904),(984,86441553801710807428620317),(985,133605831188693),(986,1135039612953886861),(988,12080971862),(990,80273610948698),(992,80273610948704),(993,1012721393541574235948188950538),(994,64080595611984007657504902),(996,4464580488581832212528),(998,616566985867709920896671514656),(1000,14564352151),(1002,134156727894228),(1003,931027628072796170682523721760),(1005,138550546071676),(1007,8855256846250518388753),(1010,37783396470472290852929561),(1012,309514329630138468605683433504),(1014,563010430923399216),(1015,13577366650333239574576),(1016,4464548965583463874585),(1017,123615100291544634567647238),(1018,1441220604597805088),(1020,117269494144196338226946082),(1021,170159794802593255868466360916865515339807),(1071,102264782405655),(1072,122407096840658888262115334),(1073,60477501997088),(1085,1134987379708313724),(1139,131956831797359),(1140,3383583),(1141,2629919),(1142,495431697165582368),(1143,10551947470165694996502),(1144,86447346525242053827764246),(1145,1058470169729679507),(1146,157784281055264),(1147,102816283074587),(1148,3449209),(1149,3088705),(1150,176479737380968),(1151,4464634540573453582368),(1152,837722313356206107),(1153,299616551602705522768417603609),(1154,133606435258599),(1155,284755528881373903497283764246),(1156,4464634536726975152160),(1157,4464634536726706651168),(1158,12986944725439260139551),(1159,2892063),(1160,194065950040086),(1161,3383406),(1162,3088695),(1163,495449291499372576),(1164,66528239009880),(1165,4612181467718820167712),(1166,495449291499438112),(1167,495449291230937120),(1168,3481959),(1169,495452590436827174),(1170,3088494),(1171,9150666051479402201288),(1172,4464580488581832114208),(1173,194071923425368),(1174,3547423),(1175,102814672461867),(1176,1441214007527989280),(1177,1080949679992873053),(1178,3506286),(1179,2351214),(1180,2482463),(1181,86441553801713007995387935),(1182,708131022280062442320593084447),(1183,11806618818198368641056),(1184,106115557187614),(1185,886420383052296136777274245190),(1186,15839617219),(1187,12987016787981636935697),(1188,131956831281259),(1189,1288079525166710815),(1190,10551974509357860085791),(1191,1360145915297792047),(1192,911200340408615246573121175600),(1193,8965991420966902775942),(1194,1441220604597854256),(1195,138555110105300),(1196,14020088512500382261301),(1197,1288082823433150489),(1198,102266796662930),(1199,13429788193594314203180),(1200,1445688469694595114),(1201,247725469443809302),(1202,139104396075240),(1203,1044962122311065775),(1204,1139547611231568050),(1205,139104396075234),(1206,176473763995670),(1207,2398346971950310744086),(1208,4612208486566060326944),(1209,3121505),(1210,1139513522008596634),(1211,80273610948694),(1212,29319808829428677921341469),(1213,3514721),(1214,2892097),(1215,1441187618846318624),(1216,3449143),(1217,231450888945686),(1218,1292586425543950368),(1219,3121473),(1220,4612181467718618447901),(1221,29319845736440270149992480),(1222,122105197422654854925770786),(1223,2213875024314985824278),(1224,707150362641645626),(1225,1099011913835569335),(1226,2028448957264014187371642338213922),(1227,3440750),(1228,3481903),(1229,3383607),(1230,4464634531777360658464),(1231,2629943),(1232,2398324453952576552982),(1233,1414228693312036890),(1234,188569935560726),(1235,157783609884694),(1236,16980418780),(1237,3449175),(1238,2810143),(1239,26599578080260235488083990),(1240,3383639),(1241,3088727),(1242,157783609982998),(1243,1558330689396105298),(1244,1040432131183337622),(1245,136345415245854),(1246,136351656386614),(1247,2892119),(1248,3416445),(1249,7121294490094010843182),(1250,106115422691452),(1251,14315123807345938333762),(1252,8892393559566422908960),(1253,16980418748),(1254,136905372786914),(1255,13282155690358707970088),(1256,133606032556210),(1257,16309330098),(1258,1139516821147631770),(1259,103366643826827),(1260,29319845722916825407553568),(1261,6899852479376994861102),(1262,1058448728581857446),(1263,129758144192687),(1264,1400652473420890154),(1265,1139547611231699122),(1266,1094504467595583658),(1267,3416411),(1268,2842967),(1269,1094503917571162290),(1270,12765664863547799822362),(1271,1139547611231748312),(1272,1121524407836917846),(1273,139104395829424),(1274,63227757748254),(1275,132506654728361),(1276,3247018808625517027353),(1277,2809966),(1278,131956831969391),(1279,131957099716638),(1280,127558852468911),(1281,1134992872366907451),(1282,8929061886975671803965),(1283,96217066422302),(1284,15503745190),(1285,292760366205886486),(1286,102816485294234),(1287,1053905541636317214),(1288,1089999759597133854),(1289,1053905541636317280),(1290,85768349671451),(1291,16309330130),(1292,272377940511996783909891465238),(1293,132502963691687),(1294,131957099716711),(1295,495428397959561242),(1296,60475287265302),(1297,132505715417264),(1298,131957100232815),(1299,1094478076094660755),(1300,128654538301536),(1301,16912711773),(1302,1085494518286459016),(1303,94905289007702009469853725),(1304,35063091961346952054325290),(1305,3383667),(1306,16174678185),(1307,105564995960976),(1308,209461327659040),(1309,5050894460773731803735194545209366),(1310,103366643761203),(1311,103366642786347),(1312,226507516346456),(1313,12550840474),(1314,309521584107519482296655028257),(1315,226503757889568),(1316,16616688732438838669006218255830958086),(1317,292766963275653142),(1318,206723823378548),(1319,1693419988130209817),(1320,1135043453391888414),(1321,12987070831177367224400),(1322,175934544551968),(1323,15200959387733858983968),(1324,6272586602632224104499),(1325,129207784136843),(1326,15772434571),(1327,194071923327064),(1328,1139543212648317098),(1329,139102985822269),(1330,1139544862318485724),(1331,13651108582383788974135),(1332,139102986403957),(1333,139100838338653),(1334,139104060407989),(1335,11585073225236054728730),(1336,79167052046361),(1337,8892199938323725557814),(1338,495428948319420458),(1339,132506990731465),(1340,138548934877277),(1341,495446542653210650),(1342,123315045737123898500644930),(1343,206723823378520),(1344,1693485962854604888),(1345,1139544860908855483),(1346,1080959577744744497),(1347,109412398870107956040917039),(1348,14020088509751603503195),(1349,14020088508102268911676),(1350,133605831155925),(1351,3449191),(1352,9150670557827942875336),(1353,29319808829438021958082586),(1354,1693419988130127897),(1355,102815746965555),(1356,1914090317993599018),(1357,106115020226720),(1358,74960522106096258303393944),(1359,9298280542513307254996),(1360,1094477526070509718),(1361,1094477526070542490),(1362,139104060383445),(1363,1035875196986581031),(1364,85767678812187),(1365,869297544366366874),(1366,98967724818478),(1367,136905573990569),(1368,1044962122311000233),(1369,1292586425544015904),(1370,10551929440923711389721),(1371,1094498968359362743),(1372,27808651491856696322809878),(1373,4611951758295341195293),(1374,563016481593213016),(1375,1585388571379564576),(1376,4612181467718820184138),(1377,1441220604597633053),(1378,1085497268072095913),(1379,13356005721448725102666),(1380,136905372786864),(1381,29319698144468883111936022),(1382,2028466291749516060052333485178886),(1383,16174678121),(1384,16174096433),(1385,113650834045416353091297312),(1386,134702725243050),(1387,1292586425275514912),(1388,10551803340134145040406),(1389,1032515441575152628765896966170),(1390,12765709902292852490266),(1391,29319845736440270149648410),(1392,86441553675596823252877329),(1393,27506309415048039130251290),(1394,1099011914909311159),(1395,133606435250346),(1396,3407982),(1397,1094478076094881962),(1398,2029367045683685834774),(1399,136905372827879),(1400,1121530463808970968),(1401,133606502392039),(1402,29319698112917294823981078),(1403,60476830924822),(1404,188568391901206),(1405,3247018815222586794006),(1406,4612181467718820233248),(1407,4058720595413641199645),(1408,26599578080272879938953242),(1409,4058720595963397283865),(1410,3579082729846030458906),(1411,1085494518957400233),(1412,10551929453568162258970),(1413,495443791457959967),(1414,4058693556221140877343),(1415,102816283967515),(1416,136904701657257),(1417,7121294492848293650486),(1418,2515308503280075497729613917339700),(1419,544997684701618264),(1420,4058720595963329904665),(1421,9335137998014611202235),(1422,3210026233041032314911),(1423,495413553277386774),(1424,563013732478451772),(1425,1139516821147631786),(1426,60477502095392),(1427,1292583676697788442),(1428,16174678125),(1429,14020610960294868123708),(1430,69293514628534381390676508779802746962),(1431,104576400452743212436971546),(1432,68725987057750),(1433,1139544860908806301),(1434,12618009843415447429145),(1435,7158129430352400441490),(1436,1012721393541574235948188950557),(1437,13318999627365622546498),(1438,4464503924087350042641),(1439,103674724075314193145274400),(1440,2271899778577775247328590166507564),(1441,2271899778577775247328590166507581),(1442,10589516532345838510112),(1443,1049465169229701254),(1444,1288114707726852118),(1445,103375185313602399407587400),(1446,12765709898993713274909),(1447,1139543212648267957),(1448,133606435250206),(1449,103366642786331),(1450,132506990731433),(1451,29319845722916825340444701),(1452,1121529913046163637),(1453,1040428282691272873),(1454,9335079443521531822237),(1455,76473265980758765432438941),(1456,1441205211435073561),(1457,1121529914053189863),(1458,103366643761299),(1459,1103485275349622938),(1460,1558361475721682970),(1461,1085473625686147217),(1462,136905372786854),(1463,106115087147062),(1464,1288079523354763293),(1465,132506721984657),(1466,623996742166823858302160109778),(1467,1139544311555596466),(1468,846853145309220565352855535686),(1469,2515266406971510306941989988876316),(1470,114859759342610675168288800),(1471,11745247262),(1472,1715924790516842528),(1473,37783211944482009621430304),(1474,3579082729848245288992),(1475,8633918497494601515146),(1476,8929066404873044705419),(1477,29319845686869884500394006),(1478,76473450479740094625972418),(1479,170436315242518),(1480,846779545692643467),(1481,1058449279075721355),(1482,1441255788969852960),(1483,4612181450124486377504),(1484,702614870398582801),(1485,916151800326586246175534833719),(1486,14020088512500852293692),(1487,134698295476312),(1488,792358097817846389696899850272),(1489,27808651527870649867649046),(1490,37782916796576829731733536),(1491,1139544862318362829),(1492,8929061901822569136274),(1493,132506923581645),(1494,136904701657289),(1495,9187505488733100589209),(1496,8523413642095958089750),(1497,626468692683010984654203797692),(1498,1441220604597854240),(1499,11806479192865622065184),(1500,1139547609687875765),(1501,8929070911221921120426),(1502,3579060207452397232153),(1503,522480786076352594),(1504,842273746773524627),(1505,842273747780214938),(1506,1135012671898673308),(1507,1139547611097555113),(1508,139104396075113),(1509,873796744135131270),(1510,8966135548799832473746),(1511,616566985867709920896671506464),(1512,231455318769768),(1513,10551785325185745502233),(1514,1094478076094898330),(1515,1121529911972421813),(1516,123616834470152191827386402),(1517,170436315242534),(1518,122406174359336165880971270),(1519,1040455770951762054),(1520,170157800149216527664253339389831789232134),(1521,1896078671618916402),(1522,1058470169729679498),(1523,127008157278374),(1524,1139544860371943580),(1525,111829918476942290041921591),(1526,1878064824006098994),(1527,1288077325875019807),(1528,495422350444281894),(1529,1396179110363324454),(1530,1099011912359174291),(1531,2398346975799809540134),(1532,15503507561),(1533,15975290227836303171606),(1534,517249969341432039186687935647780430217282),(1535,34712057846538332384453968760861426198826306830402),(1536,29319845736440268606144543),(1537,15503999111),(1538,1878064273109434418),(1539,1121523315976298665),(1540,16644776141),(1541,132506655146185),(1542,1035927976296177703),(1543,1098993769745629280),(1544,1121528813870399654),(1545,11585118260682304167978),(1546,1085495066431438992),(1547,136905574211810),(1548,702614872546091038),(1549,12617969311018801094687),(1550,702630267789516861),(1551,12886081569),(1552,7084342434813826048031),(1553,391843407506702367),(1554,8929021365024385925136),(1555,1089970077145645170),(1556,102266662355002),(1557,1026919682899566760),(1558,12080971806),(1559,8670816494189584703518),(1560,6641598074440494694534),(1561,7158183480145401471146),(1562,810744701695361054),(1563,9335169527061367193780),(1564,105565197238336),(1565,1135043461848514738),(1566,133606435250342),(1567,1094503917638443174),(1568,12550840490),(1569,96768768688297),(1570,11745444009),(1571,14832787602),(1572,837755298839748666),(1573,6715317457704702402614),(1574,1139543212648366256),(1575,127008761045127),(1576,9297978721614351261750),(1577,9298248963432396005392),(1578,1139547611231781052),(1579,8486321992267675230262),(1580,131957302051037),(1581,76473561182700542774075563),(1582,129207784399023),(1583,68915893012529460567990442),(1584,129205167055017),(1585,68915413302585409808678928),(1586,1139544862251368636),(1587,299615645720236278105166258193),(1588,127001244287006),(1589,824250548479680542),(1590,9799082014),(1591,128655344132265),(1592,1085466478122246174),(1593,1121528814205984944),(1594,1139547610761617589),(1595,16712081577),(1596,132506721837225),(1597,139104060145757),(1598,495449289687171097),(1599,9150404799260976144438),(1600,74959009283906837427200087),(1601,10201538649),(1602,1053925882802675799),(1603,1134992876326101023),(1604,684613670324084766),(1605,1089954680358510679),(1606,130301792723082),(1607,1085473625149415454),(1608,136902151045150),(1609,16711688222),(1610,129208119345182),(1611,129200267509790),(1612,136905372336297),(1613,106394622530856391981580320),(1614,126455918166118),(1615,16711983256),(1616,58639839069350577686372486),(1617,7121262966551994310710),(1618,76473598022154291630325941),(1619,14564303000),(1620,12953264182),(1621,9298276039463032750258),(1622,73146875099735434166681735),(1623,4612208486566060097565),(1624,108203104102101054196080678),(1625,1089996466230198386),(1626,1932097572630626336),(1627,8412584592956764577960),(1628,224308023345251),(1629,106115154427950),(1630,231462835003480),(1631,16175112368),(1632,8965982411568625025088),(1633,127005875363945),(1634,96217066455070),(1635,134156727894237),(1636,58827831902255),(1637,1117018063994421368),(1638,136351522816120),(1639,1540294300922478614),(1640,1540364119910842390),(1641,1134973634403524694),(1642,1135040155125456982),(1643,9150670528137773056152),(1644,10201784466),(1645,96218073235608),(1646,68915893012529460567990440),(1647,846779546229465235),(1648,8633923006042299809963),(1649,8892389116999019921579),(1650,139104396075184),(1651,231463640309864),(1652,9298276039463032807607),(1653,1135043461781430389),(1654,9298276038910189830261),(1655,15235186856),(1656,1026923531660058792),(1657,68915929865474765376012422),(1658,9298249016208954138736),(1659,1089956880120168541),(1660,9150404784419448447030),(1661,9150675031733708955702),(1662,103367400738063698075312153),(1663,8670843516337842946223),(1664,1094498966211616915),(1665,8412557571358597644442),(1666,1094478076094898346),(1667,869298093987963025),(1668,18777373889419200718953653516160606242),(1669,103367622207080622914215958),(1670,127554489729054),(1671,76473708779200820958544060),(1672,8929278100993700389035),(1673,10470252690),(1674,8671010152272834715817),(1675,132506654736553),(1676,132506654875817),(1677,1396179110363324438),(1678,124807120543914),(1679,126451421405214),(1680,16711966913),(1681,16711966903),(1682,1139513522210095258),(1683,98967322034200),(1684,128654941421674),(1685,8412589094906788905098),(1686,68915745411550324989280394),(1687,9298276039459945726120),(1688,128658296397871),(1689,85765866643483),(1690,1288115259294613535),(1691,1053944573426270255),(1692,4908922523547625601238539262361647),(1693,1396163716931960863),(1694,10551803352778528759833),(1695,1139544311555645621),(1696,1441187618913247257),(1697,10552384389708092006422),(1698,10588994098295986184221),(1699,238046348001302),(1700,86742641432381106170314774),(1701,299616552599077440315355258935),(1702,1032479775976032695517148831794),(1703,16711983320),(1704,869298093920878737),(1705,227051298873370),(1706,176473763995674),(1707,292766963275653146),(1708,127008761110703),(1709,238046415151130),(1710,846779546430816403),(1711,13873086583584708165718),(1712,6899789433930282745942),(1713,11744755728),(1714,1139514622124294230),(1715,1094503917301842006),(1716,836873461561465615949014196242),(1717,106390084321065885076029457),(1718,7707793551371443539972945437532246),(1719,96217066422358),(1720,963137300016918435382201303046),(1721,47282959671323),(1722,11584942620846860877855),(1723,9150269668182209462304),(1724,1121493071755526230),(1725,9187573052624927580329),(1726,1121523312620339286),(1727,563012083009732650),(1728,96764540330070),(1729,1085466478122491990),(1730,495449289687269407),(1731,495445990749503519),(1732,495443241970434079),(1733,106114952929366),(1734,4612181467718618890272),(1735,12953264214),(1736,3173110229094633832479),(1737,869248060168085535),(1738,68725718564893),(1739,963137299869344482792256454666),(1740,869298093920854161),(1741,309514329630138465305336471574),(1742,8965914853175496400982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076534,get4 s2076534 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076534 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ea6cfc2fb0f71 0x12a46264da18612 0x354e6b98d529b47 0x13ac0268a2d0d25) (w 0x2212349c353111e 0x221c02684ff0302 0x369e2948da589d6 0x36a644281811879)) (q (w 0x222427c84fb110e 0x7dc4314dab9b4e 0x152c5264dad9076 0x36c6259852a9b5f) (w 0x15126d9cc6f0f71 0x18bc3358db596d2 0x103c43e830d01d2 0x7dc3dc85690b5a))) (q (q (w 0x14aa6cecd9d1b3e 0xd6e511869306b6 0x13ec442845116ed 0x10bc1ad888909e6) (w 0x15a42d685ab16ba 0x36746d58d9f0f72 0x223c41088531106 0x169c294435b86a6)) (q (w 0x21fc6c2883a89e7 0x20ec3c4835b059a 0x15a42758db28b4f 0xd4c44785ad0b5e) (w 0x3676253852a8d27 0xac6ce8b470a55 0x2d7429484eb009a 0x223c42988830d26)))) (q (q (q (w 0x24942c2469386a6 0x31bc6d48493124b 0x152c2b0888d0f72 0x223c2d685691112) (w 0xdec6844d9f86a6 0x245c1f582cf1b53 0x152c48c88631b0a 0x214462a85ab111a)) (q (w 0x36ae41d87b71102 0x252c2f489e71b69 0x21fc6d585a301d2 0x103c5ae887d068e) (w 0x169c34988891b3e 0x214c441835b1b5a 0x20ec1a9888f1042 0x3646aa435b8f12))) (q (q (w 0xac5a345a38616 0x3641698d568b4f 0x20841ad87631076 0x23bc43e435b8f12) (w 0x292e1668a4a8d27 0x2c7c5a3c2b315ed 0x367e27d88849aaf 0x36ae368819b0b09)) (q (w 0x13e427d8d67110d 0x8cc0ea883a9acf 0x1e240fb88051116 0xea61d4855e83ab) (w 0x157e16685ad111d 0x346c23981970bfd 0x2204446858504ea 0x201444582330f6e))))) (q (q (q (q (w 0x65e41d82cf05a2 0x221424581a70f71 0x2fcc223817308f2 0x152c29981970ade) (w 0x266c51988f90abe 0x8cc447862f0c66 0x76418688051116 0x1e246c4883b03ee)) (q (w 0x83c6b141d583aa 0x15bc6d387b888f3 0x17fe15087b88abf 0x291a6d6c4ff1109) (w 0x354e41d88211aa6 0x221c4428bad1765 0x15b444484f909f6 0x14cc0cb84470abe))) (q (q (w 0x28cc47c85ad0a96 0x220c31786331336 0xd4c44781d910a6 0x2084402888b0466) (w 0x36744424197859a 0x221c2b984ff067e 0x369427884eb0f72 0x1afa2afc8531106)) (q (w 0x161434886d10896 0x2234186851117b2 0x13e441d87b71102 0x15bc2ff451189f6) (w 0x223c2af88890a22 0x2014445823306a6 0x16b42d7854b1042 0xb341a9888f032e)))) (q (q (q (w 0x208441d8d53059e 0x65c6c48820832f 0x1e241a9882103aa 0x354c3c4419786b6) (w 0x14460a08c8c83ab 0x9a4085810f0b62 0x93c008808f010a 0x1444087424f84aa)) (q (w 0x4404780850216 0x16bc29d8253179a 0xb4c3b1824f0b5a 0x20840cb81d5059a) (w 0x21641d8353111e 0x8ac119835b1115 0x258a0cbc8051042 0x2144028789066e))) (q (q (w 0x36443c44085832e 0x93e0748d5483ab 0x2f6432c820b070d 0x184c32385f702ca) (w 0x110422183a506ce 0x279c33d84b50812 0xc344a585e911d2 0xd1c43f80e9049e)) (q (w 0xb3c3b18b5d10fa 0x21440ea82d105a6 0x214c3db88831102 0x21420787891076) (w 0xd4c4478821032e 0x21641d87890982 0x16b20cbc0ed143d 0x2b8443e41d58ac2)))))) (q (q (q (q (q (w 0x93e6c7873b066e 0x31ba129c26d0b59 0x15e212ac1a9189a 0x1ee412a888914d2) (w 0xc540a2871104a6 0xd4c44782f91b1e 0x21443f8d93111a 0x94e17b8252868f)) (q (w 0x208406c8da7020d 0x1cec29e890286b7 0x16b42a587b90536 0x364129888d100a) (w 0xd4c44783470ec6 0x13225ac0851042 0x223c53284c19436 0x24b4349451186a6))) (q (q (w 0xcdc29e84410d0a 0x1ee22afc87f081e 0x35a129c21104a6 0xd6c6ad88890d0a) (w 0xd6e41080d9082e 0x15e644782f71b15 0x22142a184510099 0x2224249822b02e6)) (q (w 0x14442c5827704f2 0x222c2a588f91302 0x34f415389030bd6 0x15e439d853d066e) (w 0x1d8c17b80d90f72 0x20146c98347096a 0xd4c447808504a6 0x1e24446887f1042)))) (q (q (q (w 0x364c6c7855e84a7 0x21fc410808504a6 0xbdc32942538f12 0x21fa1a3c2110f72) (w 0x1e2443e8d6306b6 0xbdc17c87b90ec6 0x223c129834706b7 0x21fc3c48d9306a6)) (q (w 0x35cc1534347810a 0xd1c0ea829f1116 0x21fc41087891b26 0x2141a9888f04a6) (w 0x1a14496824e854f 0x85c38883850886 0x364c0e28889081e 0xd6a127c78910fe))) (q (q (w 0x93c3c4887f1b26 0x223c0428253054e 0x2e2a1a3c82106a6 0x21f438880e9070a) (w 0x336c3c4840f028a 0xd1c18a829f066e 0x208443f8d93049e 0x21412981c51112)) (q (w 0xd4c44782a70f12 0x13740d587fa810b 0x2214011824f88a2 0x13f42808503110e) (w 0xb5444088511b0a 0x140c6c240239076 0x22145988bce84a7 0xa9e27e85031112))))) (q (q (q (q (w 0x4c444781f7172d 0x2e5a1a3c83b0f12 0x94c6bc83538406 0x4c401182a7068e) (w 0x20ec16a87e710fe 0x2144108789111e 0xa9e4f082748047 0x222c1a3c4511875)) (q (w 0x2014153822b0466 0x140c4428501110e 0x170453e85a086b7 0xfbc05684df0076) (w 0x162c13b8af317ca 0x188447c89810dc2 0x8ac24882b90c4a 0x214422883470916))) (q (q (w 0x208440287b71102 0x22142808887111e 0x223404287e70a06 0x144647c8a4c896b) (w 0x111c312855f8916 0x33541198a310572 0x208440284b51116 0x1f9c281888510fe)) (q (w 0x273a25ac88d010a 0x5e425a457987de 0x2084402835b02e6 0x21f21adc0850fce) (w 0x8cc5f986171a9a 0x223c573888b19aa 0xd6c0d581e1111a 0x14044438821100a)))) (q (q (q (w 0x2143f38503110a 0x18240f1435b8f12 0x16c60b9848e896b 0x22142288805096a) (w 0x8ac28088870a06 0x140444383470c13 0x2143f38503110a 0x161c2bc85848c4b)) (q (w 0x112c5cd8a330da2 0x22042e186910d3e 0xb6c28185010f6e 0x15e666a888f05b2) (w 0x8cc2bc81750969 0x201441086251116 0x223404287e710fe 0x2cc2e844b586b6))) (q (q (w 0x1b0408d8b9b015a 0x214430e86170b92 0x2b9c4458bf30f6e 0x6ac0f081af056a) (w 0x2014410835b096a 0x221428088870f12 0x223404287e70a06 0xd1c479895c86b7)) (q (w 0x2214280888708a2 0x12d604287e70a06 0xa9c4cd8dab0af1 0x33540ef81dd17e6) (w 0xd6c25a888b0466 0x21fc4108805111a 0xc421adc0850fce 0x2dcc388812f053e))))))) (q (q (q (q (q (q (w 0x2414445823310fe 0x27c44028887110a 0x1404281888906b6 0x2143f3882109fa) (w 0x125a188c7890046 0x16844ac84810aae 0x137c223817b0b3a 0x2b9c26d84dd110a)) (q (w 0x21446ba81ab035a 0x22343f388050f6e 0x244c370863f0b96 0x223c43f8997151e) (w 0x22140bd81ea86b7 0x2143f38805092f 0x114452e8be4896b 0xac413a4579810a))) (q (q (w 0x15e444284b502f6 0x208404287e7100a 0x15e60ba8274896b 0x183404284b506b5) (w 0xd6e410863f0c3e 0x12d644381b11ae9 0x11345438d810b19 0x7dc0ba85c30d22)) (q (w 0x1edc440894f03d6 0x304c57486a10c1a 0xb6c31f85cb0362 0x3841188a1e8ba3) (w 0x125c23585d08c2f 0xd6c44381b1096a 0x2143f388050a5a 0x223c31f85cb0c1a)))) (q (q (q (w 0x5d40ab435b9042 0x39416d81eb02f2 0x304c30b8a1f0572 0x55e31f85cb0c1a) (w 0x1a442e1817517e5 0xdcc16c8d4b0896 0x187c3db88810976 0x8cc0ab81ad0c7e)) (q (w 0x6c444342d98f12 0x2e6c119815705b2 0x1b0c1ad888b19aa 0x1f9c402888d132e) (w 0x223c3c48821010a 0x3846b841578622 0x256c14f873a81c3 0x16ea16cc9350b92))) (q (q (w 0xb6c0bc817501c2 0x287c15c8c1303d6 0xd6e31f85cb0c1a 0x21fc18882d902ad) (w 0x8e3c48023100a 0x29220abc0ad1b2d 0x6b40d7817902ea 0x14040d88a7485b3)) (q (w 0x170465c81768623 0x1e220bbc2311492 0x94e41d887f04a6 0x1f9a1b9cc4d1111) (w 0x2bca129c08504a6 0x2224443849789d6 0x2143f384fd0a02 0x13ac4f244b58046))))) (q (q (q (q (w 0x7ac0d581b1110e 0x183418382031112 0x208425a863f0c72 0x174601180850fce) (w 0xa9c30f81dd0c7d 0x222c1198bf317ee 0x1f9c40288210ba2 0x36143c442a7810a)) (q (w 0x1746442887f096a 0x77c0f08961060d 0xae40ed83068c2f 0x2ba431f86230c72) (w 0x174444582330c2e 0x1f9c4028821054e 0x94c41d8885010a 0x7dc1018d7884a7))) (q (q (w 0x17462758aee854f 0x185e44284fd1112 0xea629983a90a6d 0x170c31d86cd0896) (w 0x114406e46258b76 0x1a7e15881ea8d27 0x183430f86bf84ea 0x1fee281817b0c7e)) (q (w 0x11442a18daf0915 0x13a4101894e91e7 0x221c26984cd06d6 0x1aac11582b111e6) (w 0x1edc16888810b86 0xfc5ee4903859e 0x221c0d884d3143e 0x11344818af7187a)))) (q (q (q (w 0x5d40b285bb0c76 0x23e435f817302f2 0x265c350860d0c3e 0x14b425a8ae90c7e) (w 0x1fec44282cf05a2 0x165441d8253111a 0x201404287e70046 0x214444087b71042)) (q (w 0x2d7425385748d7f 0x13ac2d785ab085a 0x13f42808889110e 0x65a2bac8531106) (w 0x1f41cb85bf035e 0x1b0429985370a9e 0x133a0cbc65d15d2 0xfc6bb893112be))) (q (q (w 0x2e42df80c3027a 0x6c450f80e100f2 0x18ec35581970896 0x5942dd85c30bb6) (w 0x187c5f9857902f2 0x18fc57b86a10c72 0x222c119857515d2 0x21443fd88850d7e)) (q (w 0x1f9c40287b71102 0x21fc0118595010a 0x1d8c16782d1059a 0x20ec410825305a6) (w 0x31f439d4397911a 0x22242c98203175e 0x1aec24084eb0922 0x10b421787d5088e)))))) (q (q (q (q (q (w 0x220c2b08c5503aa 0x140c235887f10a6 0x2fcc44544cf82f6 0x265c30f8a8f099e) (w 0xb34281817b0c7e 0x1a92267c2d30ec6 0x1cec2c6813d196a 0x11441eb8baf110e)) (q (w 0x12ac3ea8593088e 0x103c2168b5d085e 0x158462a81d509be 0x221443f88531106) (w 0x140430b88868957 0x185e076887c8a9f 0x19762df80eb10f9 0x112c0d88a1f0c2e))) (q (q (w 0x170c31d86cd0752 0x5e40ba81650b76 0x18fc360861f17e6 0x222c119854f15d2) (w 0x220442884cf0956 0xb4416685950f6e 0x15fc1698763059e 0x208441d8253072e)) (q (w 0x8c04287e7100a 0x5ec28181ea84a7 0x12442498372872f 0x940f4848303ee) (w 0x6b40bb82790a06 0x21444438397035e 0x5ec28187b71102 0xdce0d881ea82ef)))) (q (q (q (w 0x5da1cbc17b04e9 0x2a3c1b983970466 0x18fc4cb860d0c3e 0x1ee20bbc50302f6) (w 0x9b42bb439785ee 0xe5c241c5ab0753 0x222444384eb158a 0x1f9c27e8501096a)) (q (w 0xe5e1298023010a 0x221c0f581ab15cd 0x221431f860d06e6 0x29dc5ae437382ee) (w 0x138c2d788890957 0x1a3c226858d09be 0xbe430b85bf1492 0x23cc15e88871552))) (q (q (w 0x2144115823105b2 0x214c3db88831102 0x5e40b988850a5a 0x147c44444b582ea) (w 0x122c53084df0922 0x76c267c45113ca 0xc4415c88870356 0x22141b98173096a)) (q (w 0x2ba4350862302ee 0x244c35b899711f2 0x112c2a8853286e7 0x197425ac68f02ca) (w 0x6bc0d68bf302f2 0x29bc18882b90af2 0x187c1b9888b0466 0x2ba431f86230d82))))) (q (q (q (q (w 0x21440bb8885072e 0x201441087b71102 0x94c01180850fce 0xa743dc4177911a) (w 0x18340f54373852e 0xce43d9866089c7 0x34843ea8577866a 0x15840e288531106)) (q (w 0x278a2bcc0230d26 0xdcc129465d9a42 0x24c126417782ee 0x5dc3fd8820849b) (w 0xdce04287e7100a 0x1a7a271c4e30c7d 0x22141cb863f0c1a 0x2143f3817706e6))) (q (q (w 0x187c40282751042 0xdcc44283970c7e 0x1a7e0e9894e8cc3 0x13a44a7854b0a2d) (w 0x134c26f836b0b56 0x18ec355844d0b1a 0x221c34f85bb0b86 0x8ac11682b111e6)) (q (w 0xb342ca87b71102 0x14b40ba8173110a 0x287c6b98788845b 0x76c26788868563) (w 0x8b415881ab0362 0x183457486a1110a 0x1adc4cb88f90c7e 0x293a116c1731226)))) (q (q (q (w 0x1a4405c85c304c2 0x65c2df844b01ca 0x79c0e984b50bb6 0x1edc440885100f2) (w 0x18fc3068ae90d82 0x8cc50f899711f2 0x8cc50f84bb168e 0xfac6b480b88563)) (q (w 0x98448c8535149e 0x74c32f85d90b76 0x253c2e080070b6a 0x22044288d1b00f2) (w 0x183457486c10f6e 0x265c47c863f0c3e 0xac444386170466 0x2e64458233143e))) (q (q (w 0x14d434885510b85 0x12d40cb807d0896 0x1e220cbcae90d82 0x12d42df81970236) (w 0x6c40d781ad056a 0x8b444582330172 0x1b04330817902ea 0xe5c49a8ae90b92)) (q (w 0x1edc4408851111a 0x2143f388051042 0x22140bb887f0046 0x197444540b986e6) (w 0x65e402822b0466 0x8b662a8c5903a9 0x221405c857904a5 0x187c13a42b186e6)))))))) (q (q (q (q (q (q (q (w 0xa7c19b42b58c7e 0x201450f8b470f12 0x346a1b5c54f032e 0x112c34885c100fa) (w 0x189413085330a6a 0xdac0d881af035a 0x222c15a817902ea 0x1b0430f81970562)) (q (w 0x22044288ae90c7e 0x165440288210f6e 0xdcc2a7857f02ee 0x8c05c80850fce) (w 0xcdc3c4402384a6 0x10540748ada80fb 0x2e6376887c810b 0x140c443824f1109))) (q (q (w 0x220442884fd0a02 0x12f4236844a82ef 0x2e441041978d1e 0x21fc3c481310a5a) (w 0x1f9c0bb88208173 0x1e2409880b9164a 0x208444782d510fe 0x2e746ad86ea8173)) (q (w 0x4c416a841501d2 0x222c410887f10fa 0x223c05c8789111a 0x3a44d180848173) (w 0xa1c14887b8810b 0x6b625887b882ef 0x9745a081b10571 0xdbc1d7855b02c6)))) (q (q (q (w 0x18844e085a10b3e 0xadc3178631069a 0x105416a830b0fd2 0x6be4e08b2a82c7) (w 0x8843dc424f8c62 0x8c0bb80b884a7 0xac616a8d848173 0x20ea15ac5031649)) (q (w 0x4c43c440b98172 0xa3c14287b8856f 0x8c41080330e76 0x123a019c789111a) (w 0x9ac2d542b988ae 0x95610a825486d7 0x14da1b5c26d06d5 0xcc41d43738892))) (q (q (w 0xe5e05d89768067 0xce01981770045 0x13f40bbc6f51261 0x112e0d38964875f) (w 0x1136228823d16ed 0x16ba236c4a912c9 0x7dc67244b5957e 0x133e68b87b8897b)) (q (w 0x13a62d981ab1531 0x2d7a28bc56f18c9 0x1a84269455194ee 0x6a4293457995d2) (w 0xd4e27e83528bb3 0x30022a7c5030a9d 0xa243dc45db882a 0x185e01180330506))))) (q (q (q (q (w 0x18864a48a1d1191 0x1ffa312c20113b1 0x24b432ec78317de 0x105444f46618d0a) (w 0x161a348c8e50d1f 0x1a7e36883090b32 0x59411f819307fd 0x2e1416682e3058e)) (q (w 0x1bc07380b50b7e 0x1dfc3d281170232 0x202c3d18801100e 0x1a1431c87f5125a) (w 0x1ed4087406f8882 0x124404e8797185e 0x162c5bf820f059a 0x1bc5f7830d0612))) (q (q (w 0x24b431c806700ca 0x110433f88f90d0a 0x1104342892d0cba 0x23a41158a5680df) (w 0x1e2c32ecbef1846 0x1bc20a883d100e 0x1a9617783fe80df 0x1244355c52b0f2d)) (q (w 0xc342c5820f0d7f 0x206432e879c8ddb 0x1102037c06f109e 0x2fbc474867b0d1e) (w 0x197647288170f36 0x2fbc347c4151565 0x21ec4c887a50f67 0x3c4077806716fe)))) (q (q (q (w 0x1be157865d00de 0x16841668c8d021d 0x237404e852909be 0x19c20a8d6b0d66) (w 0x23d232ec89f00ca 0xb8c17085c30416 0x18bc2218a7d0612 0x1ed65f788e90cf6)) (q (w 0x19c32e80ef0d65 0x23a44e0867b00ca 0x23943cd8bef0bd2 0x47403783e1137a) (w 0x9041ff406f8296 0xb1c40a852b0952 0xb343278813101e 0x189428084fd0a06))) (q (q (w 0x201c3ff841515fa 0x1af2312c7a31002 0x18dc474897b17de 0x1ecc41e465d8c5e) (w 0x1af632e82ab0f06 0x189420a80d31609 0x189635e88070efe 0x34c08b868f100d)) (q (w 0x1fa61008b1c8d1f 0x189442788190f3a 0x21343f4879a8c4b 0x21c31283e1137a) (w 0x14d2037c11d00de 0x205467d86258722 0x204c10a83ff0482 0x6fc115881109f2)))))) (q (q (q (q (q (w 0xb3451982c9058e 0x2bf422089d90cf6 0x1a3c40381f7082a 0xc32347c7ff0efe) (w 0x24b45f7465d8cba 0x105433084408ff7 0x7dc347865d107a 0x206458e879c8cbb)) (q (w 0x10542654661909e 0x1af43ff88070997 0x7dc330865d010e 0x213458e879a8cbb) (w 0x7dc32e83e1137a 0x78a037c11d00de 0x193c64b465d82e6 0x1a3e28085030f2a))) (q (q (w 0x2bf2464c1bd1721 0x1de43c584150d1e 0xfc328468f8f0a 0x18fc20384090a02) (w 0x14a426f8bfd0722 0x35ac22188dd06fa 0xf641ef889f082a 0x19cc1f088c110ea)) (q (w 0x1102479c6eb0d0a 0x161c18489038b32 0x23a447c862f0cf6 0x2fbc37f49498bd6) (w 0x1c9408e87071292 0x5924a7c3e10e16 0x82c31786130fea 0x2c74474837d040e)))) (q (q (q (w 0x1c8a103cbef0f6a 0x30c2037c06f129e 0x1945e081f500ce 0x9f40f982ca8f6b) (w 0x1ed64a485090f6a 0x253e5e08aa1184d 0x61c0f689910595 0x153420a894f04fa)) (q (w 0x23e44bd85870882 0x7dc18686330c6e 0x1ed461a494f855e 0x226a3dac11d129e) (w 0x10dc2488415182a 0x23e44bd858b0882 0x80418686330c6e 0x52c08e87b5010e))) (q (q (w 0x4c0ac82808f6b 0x33c40b88017001a 0xf843da88c7129f 0x32c61c8ccd0f6b) (w 0x25660378285051e 0xa144ac8719129d 0x1be065806f051e 0x2c2422080f70611)) (q (w 0x266c2e4897b0c5e 0xc0416340f78c3a 0x7dc29588de92b3 0x162c18684910a36) (w 0x17ac47488f90c5e 0x228228dc11515ea 0x1e7405b851b01b6 0x1a124afc8190eee))))) (q (q (q (q (w 0x268e22089618ff6 0x278631788e917dd 0x10944d149e59586 0x21343ae87ff07c2) (w 0x204a50dc783109e 0x7dc101867d035e 0x1094172879f0882 0x4620d7c3e10eb2)) (q (w 0xf840d780b71292 0x6bc2f88750835f 0x6be1f0895f07c2 0x7aa4afc4870a55) (w 0x247249cc1191272 0x14044894a1d8a02 0x28c65f78758943f 0xf842f887511292))) (q (q (w 0xa3c142894e9493 0x17c43b58a49149b 0x2d3441e4a4987c2 0x153442589930712) (w 0x19ac47c85870a96 0x1094220867b0cfe 0x29243c1875d1436 0x290c4ac4a1b87c2)) (q (w 0x146c13b80d30456 0x213c1f080b701ee 0x293440c4a498eee 0x286c463879d1492) (w 0x29265f788169437 0x292414782851999 0x1e6c561862f11d2 0x286c42688e50eea)))) (q (q (q (w 0x47403781410196 0xb344f0830880df 0x308c3c64a49858e 0x8ac524878c94af) (w 0x19c0434a5794ae 0x23a431782ab14bb 0x3c40778b090f82 0x1e344048a5701a6)) (q (w 0xa3c2e34a57907e 0xa142e34a758476 0x47452b8a77851e 0x2a1e0a5806f0e2a) (w 0x1d9c3c689e51011 0x65a4f2c8b1107e 0x14cc2ce858507b6 0x2e742a68329084e))) (q (q (w 0x244c4e088f9115a 0x18cc11582471466 0x2b0c4ac862f0c62 0xb9442c88a3050a) (w 0x65e458883f0ece 0x65c0698d551585 0x5043b3878d13ca 0x20fc45788b1150e)) (q (w 0x204a037c11d00de 0x201a0cbc3ff0962 0xc741ea43db97de 0x8044b744278632) (w 0x2a6605b8a20950f 0x1104222838314f9 0x110c1b7859a9553 0xf7c1ec8a7d0c8e))))))) (q (q (q (q (q (q (w 0x82e105830c95c3 0x82c2e18ae11551 0x2b8638988930f76 0x2b9e25f850b1681) (w 0xd9c1ef83d908be 0x2b7422084430b36 0x2b865be8ae1082a 0x21a582c4bf1681)) (q (w 0x2d4468f4b2b8a06 0xc225afc9ff0f2e 0x82c3238b7d8b9e 0x18bc1ef83d906fa) (w 0x10544898afd122e 0x2e4628080868417 0x1e143bc820b0f15 0x26d45844b9b8f1e))) (q (q (w 0x156c57049b5816e 0x102421387f50722 0x27044d5862f0cf6 0x17ac474837d13ce) (w 0x2dc5848b8b0bd2 0x2ece20a83d907be 0x152c2c984651855 0x7dc0ef8ae1010e)) (q (w 0x109c184830d05c2 0x26ac317867b1a76 0x23a44f389c11302 0x2dc58485e90bd6) (w 0x474069810707fe 0x18bc05b85cc95c3 0x1736166830907fe 0x1241f2833b00b1)))) (q (q (q (w 0x8ac2e682c9021e 0xc244f083fe8093 0x2b8402482c7059a 0x33c0668c2d023a) (w 0x50403782990542 0x16631582e68093 0x1f6a066c64b0689 0x1bc02482990542)) (q (w 0x43e20a859e8093 0x122173c39114f5 0x1d62024c06f0526 0x88464c45cd816e) (w 0x4541e48b4c8c57 0x2b0c31788e90cd6 0x192e3ac88070be2 0x65428984bf09cd))) (q (q (w 0x109c3a9893517fa 0xf7c56e83671a76 0x1da43b282e305c2 0x2b0c18683090882) (w 0x26044d5862f0cf6 0x23a42e489e71382 0x2c245c585e90bd6 0x139e515864b016e)) (q (w 0x18bc56189ed0ec9 0x2c242f488e913ce 0x15fc515864b09ce 0xa6415087db01a6) (w 0x139e024806f023a 0x30b2325c063010d 0x2f6614c8ae18542 0x306a273c06f09ce))))) (q (q (q (q (w 0x8ac6114bdd9362 0x2564609c3ff17ef 0x1bc08e82990542 0x1e5a60ac4e70092) (w 0x140c27e87930f9a 0x2c940a5864b184f 0x192e08e875105ca 0x1ba617c06102b5)) (q (w 0x192e60a80490c96 0x192c618c4250ea1 0x1e72325c049182a 0xa644ac822b1846) (w 0x139c3258819023a 0x1bc149806f0092 0x277c2818aac8093 0x14944238845034e))) (q (q (w 0x12fc5eb8aef0a52 0x21245fe884b09be 0xd9c1c183890722 0x2e2c20484411ad6) (w 0x270433d89350816 0x23a42e4841513ce 0x34c08a883d0bd2 0x139e41b88410afe)) (q (w 0x1e0c1158c230ffd 0x305620a883c8c97 0xb1c17782a11871 0x1ffc05b84e70c96) (w 0x50442787830e16 0x36c4da44e7823a 0x1d7408e822b107a 0x2b6c0eb8ae68c97)))) (q (q (q (w 0xd9c1ef884b17fa 0x102c220838b0722 0x279c4e0867b169a 0x2c7c5c585e911d2) (w 0x20dc42080db0f62 0x192c41e80b7084a 0x213c3ae857f023a 0x1bc3ff84e70f06)) (q (w 0xa4c03740498092 0x229a024c049084b 0x308a273c8ab15de 0x8ac404878d023a) (w 0x22ac0b98b6c8c97 0x140c27e81e3114e 0x62c2464ae78402 0x13fc45588a7094a))) (q (q (w 0x21c0df88a909f2 0x17b40d5899915ce 0x45458f87c1058a 0x34c07880ef01fa) (w 0x129463c40fd823a 0x13e427f88ab114e 0x21c0df8a211152 0xb3417785c7150e)) (q (w 0x47407e82cb058e 0x52c05b864b0f1a 0x202441f806f0f1a 0x1bca037c0490e2a) (w 0x28544da40fd8456 0x2d341c888ac8317 0x8ac2f489e715b6 0x224450a818b0f62)))))) (q (q (q (q (q (w 0xb943b388b11456 0x1e3408e88b10ece 0x20fc404806f0282 0x2dc2024c4250092) (w 0x13e444d406f925a 0x227c1f089a28317 0xf8455987b0884b 0x1bce46e87710c97)) (q (w 0x2b9e220890f16e1 0x2e2e4de8759100e 0x3166515822b1846 0x316263cc3e10881) (w 0x323614f8143023a 0x1e5c5af84990f31 0x99414d8c34992f 0x1a3c3be4c358432))) (q (q (w 0xf8448e8c97186a 0x32343ce879b1862 0x30d60a1811d053e 0xe241c889eb11c1) (w 0x233c4728775169a 0x140428183e111ae 0x279c33d89350882 0x2fbc2f488e90b92)) (q (w 0x21c5158b8b084a 0x2b6c0eb8b049717 0x2b741c888e117fa 0x36c5a68d6b06fa) (w 0xf6446087750e46 0x110c22083e107be 0x26ac33d8935084e 0x23a42e489e71382)))) (q (q (q (w 0x10945f785e90bd6 0x161a212c11d016e 0x2b7c47c83890eae 0x201c22080db0cfe) (w 0x10944de8759102e 0x2282212ca2b023a 0x23943bb88190c96 0x109608e8a2b084a)) (q (w 0x1a3c04382191501 0x247464b867f11f2 0x1e6c61883e10882 0x30d414f84250f3a) (w 0x10960a38143023a 0x244422044278516 0x109e21380488c97 0xa6c3abc2950b8d))) (q (q (w 0x1232024c049084e 0x19c4a94427895a 0x2c161be863c895b 0x212c1f089071079) (w 0xf8444f4c31909a 0xb1a646c441186b 0x10d465ac10101fe 0xa6408e8c129973)) (q (w 0x304e0248cb90542 0x18e429587df0619 0x1c1c4de84410d0a 0x4740a08c230ffe) (w 0x6941158049081e 0x304c13282a50352 0x1bb2152c049086a 0x1a1433f863911f2))))) (q (q (q (q (w 0x6943cd83e10882 0x50437f8c2d0542 0x10d43c1840f023a 0x12465c8265054a) (w 0x3332376c293054b 0x314c49547df8476 0x1f7c1f087b50882 0x50411d840f023a)) (q (w 0x91c14780cb0092 0x8ec61c82a50dda 0x12421a82a5051e 0x10d2065c0491972) (w 0x12406582a58286 0x295c0a087148197 0x10d6065811d13ca 0x10d2376c62f0555))) (q (q (w 0x12465c80cb14ea 0x241a024c049054a 0x105459040cb882a 0x3c0c78a08854b) (w 0x1ed627e889a886b 0x1f7e19b80ab0e51 0x24ae41e80cb1095 0x34aa52bc20311d9)) (q (w 0x94253ac1710026 0x3bc07f8bb903aa 0x308c4034b2185e6 0xa841f24c138f16) (w 0x32e602e80f298a7 0x33c6a7829918a5 0x347e31c82aa99f7 0x34863d884171565)))) (q (q (q (w 0x2ee4695c2a114e9 0xbcc65a82c51396 0x19c41e484089a7b 0xa6469582c49a97) (w 0x5c00980f29a9b 0x353c14c82a11aa7 0x355469582ca9aab 0x1e5c27e8a569a57)) (q (w 0x272c6a64d5580a6 0xbc46a78d2a9a9b 0x12467d8d3d1a9a 0xbc42e34cfb819e) (w 0x13f41c2891a9a57 0x140c0bd860a9a9b 0x28cc299888a8c17 0x18bc223853b0a96))) (q (q (w 0x33c15589cd15e2 0x3534444860b110a 0x804115811d100a 0x33e149888f010e) (w 0x80459084e90591 0x33c14982f30a9e 0x33e04381410e22 0x18bc274c8e916e1)) (q (w 0x14ee3b182e50612 0x20ec3c4811d111e 0x1bc31f4b2190fa 0x358e16084da9ab7) (w 0x1d8c3c48d5b10f9 0x33c590811d0a9e 0x21fc41d887d010e 0x266432e40cf99f6))))))))) (q (q (q (q (q (q (q (q (w 0x6ac08b85ed091a 0xb3416382c501a6 0x22244f888850f9a 0x1c441008d4d0c16) (w 0x10543c4811d0282 0x21fc08e853b10fa 0x14ee3c4887d1076 0x223c29d82931009)) (q (w 0x14ee0678cfb010e 0x21c2a78d5b0f11 0x34f43b1854f90fa 0x33ec067853b023a) (w 0x14ee08e8c12819f 0x16ac1348af3186d 0x204c407881109d6 0xbcc27e85030a02))) (q (q (w 0x2c8668f863e8cbb 0x47461187070cba 0x33232ec22b010e 0x5ec1c5837d0706) (w 0xf441e9844502f2 0x26044d5867b04f6 0x2dc5f785eb11d2 0x213438587ff07c2)) (q (w 0x47432e8841106e 0x1102066c22b010e 0x25ec32ec58714d6 0x29ae319863711f2) (w 0x1bfc1f08c138556 0xbcc06687830f36 0x14ec024811d0282 0x33604380cf0456)))) (q (q (q (w 0x10241c88af311c1 0x1d6420b8ae699f7 0x2fdc6a6c9bd1a7b 0x35a61f08d2097ef) (w 0x35c6426875d0ffe 0x24c42c581f70d7d 0x19fc31c88f9061a 0xf8420b84410d0a)) (q (w 0x2fdc3c1879b0ea2 0x21c08e853b019a 0x2262066c22b019e 0x14ee28087b509d6) (w 0x1afe04387131642 0x2fde46e84eb11ad 0x18fc6b9c4fd0a02 0x1c726bac7231a3e))) (q (q (w 0x304c6bbc71f09d6 0x304e1f084fd0a02 0x103c5cfcb9f0b59 0x304c1f08d79923a) (w 0xbcc61b80871aea 0x212427588469b03 0x14d26c4c4fd0a02 0x2474361840f14d2)) (q (w 0xf841c88d89132e 0x14d641e884d1096 0x14043cb84eb0f29 0x360429a4a6989fa) (w 0x4740a082f3186e 0x19641c34535810e 0x160c1a785f71262 0x107c21185ad0a96))))) (q (q (q (q (w 0x247c31c88f9081e 0xe1e31f8997123a 0x22542fbc28f19e1 0x360620b864e8cb3) (w 0x23543b788690f96 0x1f3c4368d808f97 0x1f2c275877111b6 0x332a6c0cbf707c2)) (q (w 0x230c46e88cf16aa 0xf8426d87ca96ab 0x360461b82c116aa 0x91c27e85030a02) (w 0x356c3ba4d8b8476 0x364e6ad876e9b23 0x15522fbc4670bed 0x185429b83490892))) (q (q (w 0x1d7c3b487730722 0x1b0c20b84130822 0x265c48e891f0cce 0x30da2aacd93126a) (w 0xf842aa85f71ac6 0x47432c8d8b1b22 0x8ec1158049010e 0x91c11d8535048e)) (q (w 0x33c024822b019a 0xf846c58afe8aab 0x15543cd878b0ea2 0x334123823b0a6a) (w 0x33c043811d0456 0xf8434e40cd8092 0x2dc1f08bb08a6b 0x29a4473881311ba)))) (q (q (q (w 0x14d4424455589fa 0x218c426870b0a6b 0x13ac26a82050aaa 0xb144eb84df0392) (w 0x50465a82f30b5e 0x27222aac087023a 0x20f429d889b07c2 0x33ea2fbc4fd113e)) (q (w 0x105c06d85e913ce 0x2fdc46788d717de 0x196640b879b0eea 0x1dba34ec4170c95) (w 0xf8467dc8111a42 0x204c20b86f29ac7 0x358c27586f38ee2 0x358e28084fd14d2))) (q (q (w 0x2722379c6f30f2d 0x140432c83e11ac6 0x21c27e86f30a06 0x105c5798c308cb3) (w 0x36244228847016e 0x19643c1875d0ffe 0x21c28185010bee 0x1b6c5fc858a9863)) (q (w 0x5cc0bd88970ff6 0x1d941f080f71a76 0x1e2c44f8807107a 0x2fe66c8879a81ef) (w 0x7f40fc825d00b1 0x218c48c8d851846 0x34843a987690b2a 0x1da61f08d3d07c2)))))) (q (q (q (q (q (w 0x162c0fb8acf0de5 0x18e447c830d1262 0x105c22086850cfe 0x2fe41f087690ea2) (w 0x1e0a379c087055e 0x30c407b86f31ae2 0x33c043811d0aaa 0x16ba2aac0cd0092)) (q (w 0x50465a82f30d7e 0x27243da46bf823a 0xb346c24acf8a76 0x1e2c043838717f3) (w 0x1a43b288551126 0x136e0e184da870f 0x1afc0a58acf070d 0x47444f883d07c2))) (q (q (w 0x33402480cf010e 0xf846098918870f 0x362429a46bf9aea 0x81435f884d0e16) (w 0x152c26f81c909d6 0x16b416289d70b5e 0x4740a08cb505e6 0x352c58f4535810e)) (q (w 0x13542a446bf926a 0xb144eb80f30122 0x1afc48e4acf858e 0x1e6c08e8d908d7f) (w 0x16aa69ec0871ae6 0x358e1788d4b84da 0x364427e850316a9 0x4743cd8d3d1ac6)))) (q (q (q (w 0xa3c6774b55810e 0x15142a4826d1a7b 0x105c06d8adf0712 0x16943544d718ede) (w 0x35c42758acf11ce 0x140c2808a691b02 0xf42567c08709fa 0x247458f86670802)) (q (w 0x36061f08d75926a 0xf846c08aff0ea1 0x119c5678a4d0146 0x35c43e54acf87c2) (w 0x1f2e04385010a06 0x293405e80bb0d5d 0x285c45f4d718ed6 0xe241c88a4d142f))) (q (q (w 0x36c34e8adf0146 0x1f2c26d8d71082e 0x152c20789088f97 0x2fe46b8c5ab0b5e) (w 0x1f2e1f087cb07c2 0x1e5c3ca8c7119c9 0x24745fcc4fd0a02 0x1f2c3a88d63082e)) (q (w 0x4745aa83e1159e 0x28c52647cb810e 0x1d741f0869d159f 0x1f2c4218783109a) (w 0x15541c385350296 0x124067811d019a 0xc340ef89348093 0x17244c0862f1a76))))) (q (q (q (q (w 0x1d9c3d885eb11d2 0x2dc26487150282 0x33641f811d1012 0x28a427e84eb1155) (w 0x171c1108ce4870f 0x14d651484fd1156 0x1e344488a770199 0x2c12024c0870092)) (q (w 0x110c07383eb07de 0x23a44bd81170882 0x18bc31b80b3015a 0x94a2aac2ab0992) (w 0x222456d824f0482 0x25c427e863119aa 0x36c1728d5b1586 0x155438881410ec6))) (q (q (w 0x2204428811d100a 0x1054446883b0f6e 0x114457247cb911e 0x2d0256dc54b19aa) (w 0x2b6c2cf859b05c6 0x140c2808885110e 0x18fc447888110a2 0x110c1f583ef06fa)) (q (w 0x1a143758d6b0882 0x2b9644784151a3e 0x2b6c2cf806f0dd5 0x1404442888700df) (w 0x1d8c1728b250a06 0x1f2c57287110282 0x20ec08e888f082a 0xfbc31e47cb911a)))) (q (q (q (w 0x152c08b858701ce 0x2b42d688e911f2 0x103c20984110166 0x1324179862f0c66) (w 0x1c440a582ab0aaa 0x1edc4408851023a 0x2b63c4883b10fe 0xbc43198ce70b55)) (q (w 0x12440fb8253061a 0x221c275896519ca 0x2b6e27e85011112 0x2b40a087631ab6) (w 0x223441d811d100a 0x21fc43e87890f96 0x2b604380cf0092 0x15d42d782471969))) (q (q (w 0x2224442888709d6 0xbcc27e85030a02 0x1c440a58d1f0c7e 0x1e243e5883b023a) (w 0x33c024887f10fa 0x94a056c0ad010e 0x221c2758ce51ac6 0x356c27e85011112)) (q (w 0x1f2c05681410ec6 0x12443f887d0f12 0x12608e8087019e 0x32ca056cce10589) (w 0x29d426c40cf917e 0x904629414b99de 0xa6412847cb88ce 0x2c1616481c90022))))))) (q (q (q (q (q (q (w 0x2d564e583e5058d 0xcec19e84331351 0x1c9420a871298a7 0x17962f2879c9967) (w 0xb2a5b3c2ef16cd 0x6ea65ac3e514ea 0xa642ff403d807a 0x338620a85548377)) (q (w 0x2dea673c2e51649 0x181c3174d6b9126 0x29d46a982ca8c0f 0x181e303830c9b03) (w 0x107e211841f0c8d 0x22821a3c247068d 0x2a1a211c76519ce 0x2284673c2d5016e))) (q (q (w 0x362e41188070e26 0x237c45c886d02c5 0x20b20b1c82f040a 0xf926c9c82b16c6) (w 0x268c2614d978532 0x159467749a387ae 0x10241c485450a92 0x3a44a585e913ce)) (q (w 0x14042818d931b2e 0x268c1508d4f010e 0x23445b188d89347 0x14b40b189a3082a) (w 0x140c27e8d8b0afe 0x176a0b1c0870a02 0x205447180e91766 0x364e6c588310e42)))) (q (q (q (w 0x1ff46cbc7e90e11 0x3a4593894a9b3b 0x1fa440c4b279b3a 0xe445938cb3082a) (w 0x362c2bf81631b26 0x339c4124163810e 0x1fa645888090e2a 0x20d2593c0e90d7d)) (q (w 0x207441387090416 0x2c846594ce78f4e 0x1fa40b18ce7164e 0x124043811d1b16) (w 0x1ed457788969b27 0x28926d2c5030a76 0x268c6d3c8e70d26 0x21ac5d78af09347))) (q (q (w 0x61453284f11a62 0x369c4d1840f1352 0x61604385010ac2 0x2352102c2050619) (w 0xafa4d1c8cd0ba2 0x2dc119827b03c2 0xa6415083fe83c3 0x61410289a303c2)) (q (w 0x23a431189810c5e 0x3a44a585e90bd6 0x140c2808da51b3a 0x2a644034185810e) (w 0x268e0748b1e840b 0x361c6ceca990ff9 0xcc0c282051b57 0x13f41c384e6830b))))) (q (q (q (q (w 0x2dc1008a210c16 0x4740c288090e2a 0x1240198d93010e 0x2e6c16a8c2689cf) (w 0x1e4a5cdc79d0bca 0x140c534879715de 0x2e6c5908d9389fa 0x139c3c686ff0f02)) (q (w 0x1240198087023a 0x1ed45e7889689cf 0x21c28188231142 0x20ac17287cc9737) (w 0x36be41a875b105e 0x18bc15e81dd0615 0x36ce2f488e90c46 0x36de0748db5822e))) (q (q (w 0x140c5cd8daf1406 0x1d6a5cdc08709fa 0x2c926d7c8231ab6 0x28ac5cd8daf1406) (w 0x20ac2e8882c9737 0x1a4c5024db9905e 0xb4c3b681e10ede 0x17ac6d986231302)) (q (w 0x1404281893b0bd2 0x1744408469381d2 0x3694349880f1026 0x13f428185011b72) (w 0x36ee06c8b1e8d27 0x36f64038765016e 0x105c3ac80b7163d 0x36bc6de8b2701d2)))) (q (q (q (w 0x34ea349c0870d26 0x260415d82bd05b2 0xb4c2f485eb0c46 0x224450a88251276) (w 0x1efc42c88090ece 0x21c5cd86931146 0x309c59246938066 0x2e6c6aa879c9737)) (q (w 0x1d443c082d3082e 0x504349878d0f16 0x124043811d09ce 0x2e6e4758ac289cf) (w 0x309e10180530f2d 0x1c2441a83e10d79 0x1c926aac7fd1066 0x18bc6d982d50556))) (q (q (w 0x23bc07488e9163e 0x1a3a6dec0b71b16 0x36fe3cd879d07c2 0x36f440c89bd0bb5) (w 0xcc6aa8dbf1b16 0x35543f4878c9aab 0x365c3c047e98066 0x13243894d558ffa)) (q (w 0xc340ef8d3a9b17 0x23a431785eb1302 0x24d405b8d8b1276 0x2dc6c5893b0b92) (w 0x29a44e487969b2f 0xf84100886309fa 0x365e6cb879b0dfe 0x252c376c8e90dd9)))))) (q (q (q (q (q (w 0x365c403877f0e0e 0x1e3406688909b2f 0x4743f48d551b2e 0x12401984e7010e) (w 0x20cc6b4875a819b 0x36cc6188a028fd3 0x1fa4074893b163e 0x1fa605b808701ee)) (q (w 0x285449d82d31a91 0x1fa441287671122 0x1afa3f4c087016e 0x3a416984171b6a) (w 0x20243fe8759100e 0x1fa601980870fd2 0x105c5c2c3e11709 0x1e343c0878b05a6))) (q (q (w 0xcc3f487510f36 0x47427380cd0282 0x2d8c42540cd8092 0x7844248845108e) (w 0x139e27e85030a02 0x17ac51086231302 0x3a449d80b70bd2 0x4743ff883d0f06)) (q (w 0x211c579884a8fd3 0x14046c481e1108a 0x288431189810a06 0x213c05b85e90bd6) (w 0x1af43c180e91276 0xf8440d8087107a 0x21c08e87e9109a 0x30e20f0c81b0ffe)))) (q (q (q (w 0x1fa615086bd8532 0x20fc01981e10e15 0x356a0f0c049019a 0x26042f4862309ce) (w 0x20f406c8b090bd6 0x20f2273c7830ffe 0x139c42683e11a42 0x5043c187ff0eba)) (q (w 0x33441f881b03c2 0x1240198087023a 0x1c4c6598b26819b 0x1e742f28bce83c3) (w 0x140c6c987970f26 0xb5459244e789fa 0x139e273879d15e7 0x3325e7cc690f25))) (q (q (w 0x8042654c318526 0x2dc43ad4c6987c2 0x31a438481411aab 0x10542208685125a) (w 0x30a26cbc3e1023a 0x103c5a78dbd851e 0x370624b88310c9e 0x20ac4168d97106a)) (q (w 0x13f42818501105e 0x20743d38087023a 0x1c226cbc3e11046 0x370e08e80871642) (w 0x5043ad8c4915cd 0x208c1f08d971b86 0x124019811d1066 0x252a6cbcc31019a))))) (q (q (q (q (w 0xb544508dc391ea 0x1c9430c87129b8b 0x8040ee870d0e2e 0x2aa20eec50109fa) (w 0x215445087f307c2 0x227c38988930f76 0x23a44bd894d022e 0xc2c05a862f0c6e)) (q (w 0x77430ccdc512de 0x34d46998db283bb 0x4740ee81411406 0x784100861883bb) (w 0x29e4593842283c3 0x4740ee81e10282 0xa3c142814a83bb 0x140444a853b1132))) (q (q (w 0x2a146bb852883c3 0x7846e181f70402 0x365c0ee80cd023a 0x140427e80331862) (w 0x128a066c049010e 0x2d5c254840f169e 0x225c44c83e112ca 0x140c44f87650f6a)) (q (w 0x25e2251cc530a02 0x186646e877107c2 0x28142d7840f0c9d 0x1dbc24b83e109d6) (w 0x1db43af87530eea 0x253238bc2cd05a6 0x3a430c87171b66 0x140428184fd0946)))) (q (q (q (w 0x14ec29444a3810e 0x1dc229dc1f70f6a 0x3a46d982d30e2e 0x5042518d350a76) (w 0x13f42818501019a 0x30c46cb81dd023a 0x33602480870066 0x227c1f082cd1af1)) (q (w 0xf8448c44a391da 0x128e6e184a28c33 0x1c5e49a85c91299 0x128e25182010e26) (w 0x1c5c3b282d30b45 0x22640d886948b47 0xb4c06c852909d6 0x80c0fb87651136))) (q (q (w 0x244c2488a408ea7 0x25e61f0876d8a56 0x2c9c20b87750ee2 0x168c0fb82030ea6) (w 0x77406684a30282 0xcc043811d1b2e 0x36da066cc310092 0x128e6c381dd85aa)) (q (w 0x2244412811d1b85 0x28a445584bd0092 0x22c46c3808709fa 0x33441288910946) (w 0x3360248087023a 0x168e3b88ce50edd 0x1d4e230845d0b05 0x16bc2a582cd1339)))))))) (q (q (q (q (q (w 0x1e64327840f14ca 0x1e5c3c9879516a2 0x13f4281850114d2 0xf843c287790f16) (w 0xaac37f4a038f36 0x18bc20b87510282 0x36fc5018913123a 0x4743c5879b07c2)) (q (w 0x30c40248033010e 0x336066878d019a 0x2d3c4b284a90295 0x103c4248845108e) (w 0x110421b85030a02 0x213c33d89351b12 0x252c2ed88e90b92 0x20fc421811d0e16))) (q (q (w 0x1d7420b8c009483 0x47441e8a410282 0x21341f0881b010e 0x20fc02480331862) (w 0x2f244244049819a 0x33402487828283 0x4c458e88068093 0xa4c04387130402)) (q (w 0x2d8c12840cd90fa 0xb1c1bb809f013a 0x32cc3e6409f9726 0x27c16682f30e4a) (w 0x18bc1558086813f 0xdde098811711d2 0xe442fe83d71475 0x1234390844702e6)))) (q (q (q (w 0x2dc2528b630912 0x1c7c38d871d0e0e 0x140c27e83770e22 0x26ac06680870a02) (w 0xdde09881170bd6 0x1f3604381310555 0x18bc4748bef0375 0x33ba0ddc1310f9a)) (q (w 0x129415084890532 0x140c27e880f1026 0x27c38e47cd810e 0x1f340dd871f0e36) (w 0x13f4098837701a6 0xa4c04385010a06 0x2dc403409f8092 0xb3430341bb90fa))) (q (q (w 0xdde09888ed0262 0xffa3e6c60b1009 0xa6415087b9016e 0x28ee09889370232) (w 0x2c82520c2cd1649 0xa4c51d4a858262 0x6ec6c5409f813e 0x2ecc4de4a3b8262)) (q (w 0x4c420a844107c2 0x2aa60988117121e 0xf6443a88c1040d 0x5441f089bd07be) (w 0x266433d81e30882 0x80409885ed11d2 0x31a440b4151882a 0xb240d5815117de))))) (q (q (q (q (w 0x28ec0988aa901a6 0x78e09886ec82a3 0x204c40884eb1ae1 0x78c5f789bd102e) (w 0x13f409881510cc2 0x16ba0a8c2010a02 0x103c20a888f09d6 0x223444488870aaa)) (q (w 0x214444087b7100a 0x140427e813102a2 0x105464d41519476 0x223a0f1c661016e) (w 0x1edc402888d19c2 0x25ec0f188511102 0xbcc543830b0c6e 0x4c41008151059a))) (q (q (w 0x35dc2d741519476 0x192c2078cb305e6 0x1c1c39180b707c2 0x13f409881510e22) (w 0x2b3c26441518a02 0x78e0988087112a 0x10542208a3711e5 0x4c40438d1f0d0a)) (q (w 0x198614287da840f 0x78e0f18207051e 0x23745fb8551119d 0x81e17989cb10ee) (w 0x81c1f08c130969 0x140c27e81e305e6 0x21c68f86850a02 0x2c1c00b41e38262)))) (q (q (w 0x358c12384510be6 0x2b9427582f30aea 0x22144468889110e 0x4c40f1888310fa) (w 0x544280850309fa 0x1c820f1c087013e 0x1c4c659864f068e 0x1c7438d87010e1a)) (w 0x103c72307c2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,125356406538375),(9,125356406538379),(11,125356406538387),(13,657604719695413264),(17,12483739734),(25,12886425686),(30,10994736881380184383515),(33,15680065752117033402379),(35,66498447197151379519078544),(36,105564794527897),(38,1053944579198673062),(40,16616688715103144019930474951534026758),(41,139104932995102),(43,623985859804967667872587481233),(44,2515266397298923014271456770277404),(55,188590255636271347804293187685117495517689831015833629),(62,100065759379479),(66,8458542304514273450104985848602655),(67,1425454),(75,1139547611231699156),(76,1139544862318485692),(79,41376116054491576423704620863979003935),(86,1053945679448522926),(92,138551351525462),(101,309519770017737215563647942678),(102,616546733482624871502682005535),(103,133052987932786),(106,123615100178952994481725446),(107,12987016787981905428497),(110,139104933011682),(112,117570471193471488694116358),(123,5030513005692580464679752128913440),(124,53332555317277),(125,495455339820105770),(126,1396214301983170582),(131,60475287265306),(132,544755278406032920444406988938),(135,14020088509750865256508),(136,6862891406993494630427),(160,9335110952770098503744),(165,1062978719977996456),(167,80273610948643),(168,337592013250731047249431131760272838352927),(171,117570471175457090184601610),(172,873790146729820294),(173,873792345753075846),(174,873796743799586950),(175,124804368777350),(177,188591534015338119678372198736889498026701949015162911),(178,14905419600110310195234),(179,873791246241448070),(180,873797843311214726),(184,13087703208),(187,508967235394854944),(190,14352026281799475060742),(194,2821383220756821959800906261373158071633969183),(197,131948845293658),(199,819750800968704134),(200,1035927981128999046),(203,9187527987488172671030),(214,1121528814004240470),(215,5111617877447092339188143103533088),(218,76473708765688922161774772),(219,2028384577127457100133599765872650),(220,10994736874783114616842),(221,100061598179351),(226,139104932995265),(227,128655344124075),(228,128654538793098),(229,128655344099466),(230,1053944579064422538),(234,1139547611231649980),(238,309518560870439562514044026911),(240,9334876744148931264559),(241,261367932029210242802852850676455686004753),(242,11142603596533210669094),(258,6715110288273149526047),(259,343045835717439029025623116059610976616464),(261,170159462373892422564000564205969522032657),(278,9335174031211019190460),(282,14757656497436332810258),(283,127558852821161),(284,11289920815357093109778),(294,950361788171845811),(295,11843895159597141033020),(296,1089971177462849682),(297,1085466478122246230),(298,1139543209359564969),(338,4612208496463812714556),(339,9186937963152710967343),(341,1441187618040840209),(344,4612181467717075165215),(346,463906499773980704),(347,53332085841953),(348,133056612327590),(364,2028404386284037923464322595741730),(371,4243246583495850123290),(392,481918149437308975),(404,37783396492985339442855968),(405,14794739153262386675778),(408,138555110088899),(411,100065758928919),(418,1468229558448218118),(421,33249297426078882108661782),(425,4612194960923368480800),(427,1094503917571219657),(429,170159462373815660608977650023685861687327),(433,1486246156249423882),(434,127558852468871),(437,16980476085),(440,139104597278901),(441,13651108587333000773682),(443,56521340787565031223320607),(444,130302598029450),(451,9335119950073681412143),(458,139104932823221),(459,6752197464743073595478),(460,12470512451469814947858),(461,12470512453668838203410),(462,16242082003),(463,14228807826),(464,16242073746),(465,1139544860908757149),(468,1117027414004564156),(471,62126769430560),(477,133605831123122),(483,73449401725068866288173190),(493,10552357314777906937887),(498,125356406628520),(507,34759975017706602023346201),(510,16644776088),(511,100067639099446),(527,123314123386407213708361757),(529,9297861635170663669792),(530,76169447898677743029330007),(531,136904701190310),(532,32342123247851515010088991),(536,1932177287492075542),(538,1040438728521531560),(539,12987016787981636993041),(542,8966176081197418266670),(549,1139543212647915689),(550,9335147005214604058805),(551,194621209395299),(553,1053945129290023083),(554,16242229475),(555,16242262243),(556,73145620441881707230756896),(566,1139543212648358057),(572,788192062968700977),(577,1139547061408858300),(578,1139544861982597307),(586,13577312604388663763017),(587,1139544312562671847),(588,309521584070648515997811310680),(591,2271889873848535090615370251567138),(592,170161124010311583847022587192187034075170),(593,37782289463144991374442527),(597,626470506366937860170722066589),(598,8965991420966903079050),(603,1117020816129196200),(604,1117024664621220008),(606,139104396075057),(608,8892384588107202551977),(609,119309226336310),(612,2398288416358994722833),(613,37782510941183410327388192),(615,1085494515870335062),(621,129758144192651),(625,60476293988390),(627,623997039011063785929463562270),(628,1860036676030816285),(630,72846525446946367144100034),(633,1139543211708489904),(634,138554371817676),(635,138554573168844),(642,14352071353534306369582),(644,157240564908063),(648,231462835003508),(651,9335174029561348718773),(653,41873197185626512008709881683991805974),(654,36574175502952482124341280),(664,13651113095330339184727),(666,76471199702197887944097839),(668,1693419987324608565),(669,1139471734660276271),(670,16644243545),(671,1666430276136091730),(679,9335173993267531612189),(680,626470506366937860168910078109),(681,1058449279075868826),(682,11053721301619726183210795354219865268137601785873),(685,297140974714950986839901093940),(686,13724936101522781667380),(687,15533198965833320046708),(689,134156727894067),(699,5132066197314535769347329586012354),(700,495454789460115498),(701,1135041812513849524),(702,1135043461982617780),(710,13355929156955920621615),(721,9334845220600874352668),(723,128108541165735),(728,15503999015),(729,3473518),(730,14351864145614343323654),(731,2941038),(732,11584965138294637936671),(733,14315123789751604543522),(734,2312442300355490579888528234397714),(735,14942159955973048975366),(736,15089733908562725388294),(737,15089887040847405711394),(738,231450889044006),(739,12080971872),(740,3514655),(741,3547451),(742,6715317452202982998039),(743,123617277192009961460531234),(744,1139547611097555175),(747,3350805),(748,132506990280873),(749,37782510941183409924603935),(751,3449113),(752,3514649),(753,3547417),(754,138544975421470),(755,1396163716932059167),(759,1094503917571219669),(760,4612122915974116802589),(761,133605830836370),(762,14794739135668052885538),(763,5132063706015893121460216164376608),(764,238046415151126),(765,14905473675745592918062),(766,12618090910408166268950),(767,136901278507094),(768,3186987),(769,563013732478582844),(770,2711851),(771,465521976111946423859302105119),(772,601693871821921604457302712362),(773,56628540211247),(774,3547439),(775,3186995),(777,14942313105852063088706),(778,12618090910408166268998),(779,1523798),(780,544999333969010775),(783,3547447),(784,131957100691567),(785,3416379),(786,13651113095329869389874),(788,3121467),(789,136905372278929),(790,80273610948675),(794,4058576463180450881574),(796,3547457),(797,3187043),(798,2028448957264014187361744988487686),(799,3539054),(800,14647165200672710262850),(801,3187015),(802,37783211917454912755327005),(803,15052993570294320398402),(804,1288077324331507737),(805,3579082729846030458902),(806,3318087),(807,156547503123621811077211596800598703620128),(808,32040223946946570214768650),(809,1139547609687883957),(810,247725469443809305),(811,9664208929),(812,344406965083688455567473029287981556965408),(813,3187027),(814,931037304349631298645458092064),(816,1135007722686849148),(818,66527836307544),(819,3514711),(821,3383643),(822,2842911),(824,3514715),(827,154483531440150),(828,126456052383911),(832,1139544311153000629),(833,1139544312226742453),(835,3285347),(836,80273610948638),(837,1035908187906162790),(838,1089951383434608754),(839,37782510927672060481372190),(840,1135043453593067613),(841,5050795416506117532223615166316575),(842,495428948319354906),(843,37782916774043986845720624),(845,111829918476953286232129607),(846,29319808829410534100279318),(847,1020159311048953521966351392800),(848,3416427),(849,3481963),(850,6973711533059362496566),(851,16174129257),(852,1099011915513651378),(853,127555160899614),(854,1080944184179867760),(855,702641815480746012),(856,13872514559911175979096),(857,1116972981198831736),(858,1053922586415644778),(860,3481969),(861,15705358563),(862,1121501871607062592),(863,272376128488520100194845712410),(864,3416435),(865,3449203),(868,1139544860908757171),(871,139101174456473),(874,132506721984687),(875,3579060201952221806617),(878,86441553801713006451875865),(879,1441187618846146589),(881,3121262),(882,128654538793115),(883,4464580488031405129753),(886,1292568830337613841),(887,57128644878783260614418486),(888,563013732478582876),(889,2821381858796505629230582999242140094642528288),(890,2629742),(891,563010433809350716),(892,32039522930116279035576326),(897,563012083009585200),(898,846779546028163211),(907,4058720595412097916959),(918,684627416971264024),(937,206716307021912),(938,3394610782210772688922),(939,106114147623008),(944,4464634531228745654297),(948,23112024220464272444208738496989994243448610488351),(950,1085464275340607576),(957,231455318671448),(975,4612122915974116933661),(976,1058448728716075162),(978,819735405792378934),(980,837749804301860922),(982,864771402066083904),(984,86441553801710807428620317),(985,309514329630174509497061736479),(986,131948845154351),(988,12080971862),(990,80273610948698),(992,80273610948704),(993,1012721393541574235948188950538),(994,64080595611984007657504902),(996,4464580488581832212528),(997,9187573053721486450841),(998,819711762802016303),(1000,14564352151),(1002,134156727894228),(1003,931027628072796170682523721760),(1005,138550546071676),(1007,819738700904062999),(1010,37783396470472290852929561),(1012,136902083813440),(1014,563010430923399216),(1015,13577366650333239574576),(1016,4464548965583463874585),(1017,123615100291544634567647238),(1018,1441220604597805088),(1020,117269494144196338226946082),(1021,1950106471098482719),(1071,102264782405655),(1072,122407096840658888262115334),(1073,60477501997088),(1085,1134987379708313724),(1124,846779546028187787),(1139,131956831797359),(1140,3383583),(1141,2629919),(1142,495431697165582368),(1143,10551947470165694996502),(1144,86447346525242053827764246),(1146,157784281055264),(1147,102816283074587),(1148,3449209),(1149,3088705),(1150,176479737380968),(1151,4464634540573453582368),(1152,837722313356206107),(1153,106390084339080283384422432),(1154,133606435258599),(1155,284755528881373903497283764246),(1156,4464634536726975152160),(1157,4464634536726706651168),(1158,12986944725439260139551),(1159,2892063),(1160,194065950040086),(1161,3383406),(1162,3088695),(1163,495449291499372576),(1164,66528239009880),(1165,4612181467718820167712),(1166,495449291499438112),(1167,495449291230937120),(1168,3481959),(1169,495452590436827174),(1170,66528239009896),(1171,9150666051479402201288),(1172,4464580488581832114208),(1173,4908818530841300756292857697140758),(1174,3547423),(1175,102814672461867),(1176,1441214007527989280),(1177,1080949679992873053),(1178,3506286),(1179,2351214),(1180,33247194222517308220497942),(1181,86441553801713007995387935),(1182,708131022280062442320593084447),(1183,11806618818198368641056),(1184,106115557187614),(1185,886420383052296136777274245190),(1186,15839617219),(1187,12987016787981636935697),(1188,86745039788356957804961824),(1189,1288079525166710815),(1190,10551974509357860085791),(1191,8412557571359268733078),(1192,911200340408615246573121175600),(1193,8965991420966902775942),(1194,1441220604597854256),(1195,138555110105300),(1196,76169411027718040785748122),(1197,1288082823433150489),(1198,102266796662930),(1199,1085494519024451751),(1200,1589818500908843039),(1201,247725469443809302),(1202,139104396075240),(1203,1044962122311065775),(1204,1139547611231568050),(1205,139104396075234),(1206,176473763995670),(1207,2398346971950310744086),(1208,4612208486566060326944),(1209,3121505),(1210,1139513522008596634),(1211,80273610948694),(1212,8892123343590257336407),(1213,3514721),(1214,2892097),(1215,1441187618846318624),(1216,3449143),(1217,231450888945686),(1218,1292586425543950368),(1219,3121473),(1220,4612181467718618447901),(1221,29319845736440270149992480),(1222,122105197422654854925770786),(1223,2213875024314985824278),(1224,707150362641645626),(1225,1099011913835569335),(1226,2028448957264014187371642338213922),(1227,3440750),(1228,3481903),(1229,3383607),(1230,4464634531777360658464),(1231,2629943),(1232,2398324453952576552982),(1233,4058693556219932827670),(1234,188569935560726),(1235,157783609884694),(1236,16980418780),(1237,3449175),(1238,2810143),(1239,26599578080260235488083990),(1240,3383639),(1241,3088727),(1242,3209981194294905790490),(1243,1558330689396105298),(1244,1040432131183337622),(1245,136345415245854),(1246,136351656386614),(1247,2892119),(1248,3416445),(1249,7121294490094010843182),(1250,106115422691452),(1251,14315123807345938333762),(1252,8892393559566422908960),(1253,16980418748),(1254,136905372786914),(1255,13282155690358707970088),(1256,133606032556210),(1257,16309330098),(1258,1139516821147631770),(1259,103366643826827),(1260,29319845722916825407553568),(1261,6899852479376994861102),(1262,1058448728581857446),(1263,129758144192687),(1264,1445703312832987167),(1265,1139547611231699122),(1266,76169411005186843005870112),(1267,3416411),(1268,2842967),(1269,1094503917571162290),(1270,12765664863547799822362),(1271,1139547611231748312),(1272,1121524407836917846),(1273,139104395829424),(1274,63227757748254),(1275,132506654728361),(1276,3247018808625517027353),(1277,2809966),(1278,131956831969391),(1279,131957099716638),(1280,127558852468911),(1281,5132063681534628720380168655601694),(1282,8929061886975671803965),(1283,96217066422302),(1284,15503745190),(1285,292760366205886486),(1286,102816485294234),(1287,1053905541636317214),(1288,1089999759597133854),(1289,1053905541636317280),(1290,85768349671451),(1291,15369650290),(1292,272377940511996783909891465238),(1293,343045835818860984192707420194339572867104),(1294,3948040131521139826720),(1295,27716837423),(1296,60475287265302),(1297,132505715417264),(1298,131957100232815),(1299,1094478076094660755),(1300,128654538301536),(1301,16912711773),(1302,1085494518286459016),(1303,94905289007702009469853725),(1304,86444911419898189041623068),(1305,3383667),(1306,16174678185),(1307,105564995960976),(1308,209461327659040),(1309,55011437891657502040645663),(1310,103366643761203),(1311,103366642786347),(1312,103911231332384),(1313,12550840474),(1314,309521584107519482296655028257),(1315,226503757889568),(1316,463043377573694097418489167903),(1317,851216065848664086),(1318,1026923531659845782),(1319,1693419988130209817),(1320,1135043453391888414),(1321,12987070831177367224400),(1322,175934544551968),(1323,4169459592355524239392),(1324,6272586602632224104499),(1325,129207784136843),(1326,1105966),(1327,194071923327064),(1328,1139543212648317098),(1329,139102985822269),(1330,1139544862318485724),(1331,13651108582383788974135),(1332,1139541005302095902),(1333,97025631923318545212702752),(1334,139104060407989),(1335,11585073225236054728730),(1336,79167052046361),(1337,8892199938323725557814),(1338,125356406562984),(1339,12282175584),(1340,138548934877277),(1341,495446542653210650),(1342,123315045737123898500644930),(1343,206723823378520),(1344,1693485962854604888),(1345,1139544860908855483),(1346,4058720581117238566929),(1348,14020088509751603503195),(1349,14020088508102268911676),(1350,133605831155925),(1351,3449191),(1352,9150670557827942875336),(1353,29319808829438021958082586),(1354,1693419988130127897),(1355,102815746965555),(1356,495443791457812511),(1357,106115020226720),(1358,74960522106096258303393944),(1359,9298280542513307254996),(1360,1094477526070509718),(1361,1094477526070542490),(1362,139104060383445),(1363,1035875196986581031),(1365,869297544366366874),(1366,98967724818478),(1367,136905573990569),(1368,1044962122311000233),(1369,1292586425544015904),(1370,10551929440923711389721),(1371,1094498968359362743),(1372,27808651491856696322809878),(1373,4611951758295341195293),(1374,563016481593213016),(1375,1585388571379564576),(1376,4612181467718820184138),(1377,1441220604597633053),(1378,1085497268072095913),(1379,13356005721448725102666),(1380,136905372786864),(1381,29319698144468883111936022),(1382,2028466291749516060052333485178886),(1384,16174096433),(1385,113650834045416353091297312),(1386,134702725243050),(1387,1292586425275514912),(1388,10551803340134145040406),(1389,5131912663126590922524454142992416),(1390,12765709902292852490266),(1391,29319845736440270149648410),(1392,136901278507038),(1393,27506309415048039130251290),(1395,29319845736440266794197021),(1396,3407982),(1397,1094478076094881962),(1398,2029367045683685834774),(1399,136905372827879),(1400,1121530463808970968),(1401,563010430923399200),(1402,29319698112917294823981078),(1403,60476830924822),(1404,188568391901206),(1405,3247018815222586794006),(1406,4612181467718820233248),(1407,4058720595413641199645),(1408,26599578080272879938953242),(1409,4058720595963397283865),(1410,41377130291342355047355483327560892569),(1411,1085494518957400233),(1412,10551929453568162258970),(1413,495443791457959967),(1414,4058693556221140877343),(1415,102816283967515),(1416,136904701657257),(1417,7121294492848293650486),(1418,2515308503280075497729613917339700),(1419,544997684701618264),(1420,4058720595963329904665),(1421,9335137998014611202235),(1423,495413553277386774),(1424,495431696293036049),(1425,1139516821147631786),(1426,60477502095392),(1427,272376128488520100196657659935),(1428,16174678125),(1429,11677851751),(1430,69293514628534381390676508779802746962),(1431,104576400452743212436971546),(1432,68725987057750),(1433,1139544860908806301),(1434,12618009843415447429145),(1435,7158129430352400441490),(1436,1012721393541574235948188950557),(1437,13318999627365622546498),(1438,4464503924087350042641),(1439,103674724075314193145274400),(1440,2271899778577775247328590166507564),(1441,2271899778577775247328590166507581),(1442,10589516532345838510112),(1443,4058558448232655183894),(1444,1288114707726852118),(1445,103375185313602399407587400),(1446,12765709898993713274909),(1447,1139543212648267957),(1448,133606435250206),(1449,103366642786331),(1450,9334899280843396939930),(1452,1121529913046163637),(1453,1040428282691272873),(1454,9335079443521531822237),(1455,133606769811486),(1456,1441205211435073561),(1457,1121529914053189863),(1458,103366643761299),(1459,1103484725190959258),(1460,1558361475721682970),(1461,1085473625686147217),(1462,136905372786854),(1463,106115087147062),(1464,1288079523354763293),(1465,132506721984657),(1466,623996742166823858302160109778),(1467,1139544311555596466),(1468,846853145309220565352855535686),(1469,2515266406971510306941989988876316),(1470,1012731670813146649328397598752),(1471,11745247262),(1472,1715924790516842528),(1473,37783211944482009621430304),(1474,36573585126071831024336928),(1475,8633918497494601515146),(1476,8929066404873044705419),(1477,41875712355470533529755884903651868703),(1478,76473450479740094625972418),(1479,170436315242518),(1480,11677851755),(1481,1058449279075721355),(1482,1441255788969852960),(1483,4612181450124486377504),(1484,702614870398582801),(1485,1292601816894406685),(1486,14020088512500852293692),(1487,9335043396577268711512),(1488,792358097817846389696899850272),(1489,27808651527870649867649046),(1490,37782916796576829731733536),(1491,1139544862318362829),(1492,8929061901822569136274),(1493,132506923581645),(1494,136904701657289),(1495,9187505488733100589209),(1496,8523413642095958089750),(1498,1441220604597854240),(1499,11806479192865622065184),(1500,1139547609687875765),(1501,8929070911221921120426),(1502,3579060207452397232153),(1503,522480786076352594),(1504,842273746773524627),(1505,842273747780214938),(1506,1135012671898673308),(1507,1139547611097555113),(1509,873796744135131270),(1510,8966135548799832473746),(1511,62679277158430),(1512,231455318769768),(1513,10551785325185745502233),(1514,1094478076094898330),(1515,1121529911972421813),(1516,16711360542),(1517,170436315242534),(1518,15237406969485557424159),(1519,1040455770951762054),(1520,170157800149216527664253339389831789232134),(1521,1896078671618916402),(1522,1058470169729679498),(1523,127008157278374),(1524,1139544860371943580),(1525,111829918476942290041921591),(1526,1878064824006098994),(1527,1288077325875019807),(1528,495422350444281894),(1529,1396179110363324454),(1530,1099011912359174291),(1532,9334863228952002289694),(1533,15975290227836303171606),(1534,517249969341432039186687935647780430217282),(1535,34712057846538332384453968760861426198826306830402),(1537,15503999111),(1538,1878064273109434418),(1539,1121523315976298665),(1540,16644776141),(1541,132506655146185),(1542,1035927976296177703),(1543,1098993769745629280),(1544,1121528813870399654),(1546,864759854442192960),(1547,136905574211810),(1548,702614872546091038),(1549,12617969311018801094687),(1550,702630267789516861),(1551,12886081569),(1552,7084342434813826048031),(1553,391843407506702367),(1554,8929021365024385925136),(1555,9335173933341664993310),(1556,102266662355002),(1557,1026919682899566760),(1558,12080971806),(1559,873792345753133194),(1561,7158183480145401471146),(1562,1116946039942357079),(1563,9335169527061367193780),(1564,105565197238336),(1565,1135043461848514738),(1566,133606435250342),(1567,1094503917638443174),(1568,12550840490),(1569,96768768688297),(1570,11745444009),(1571,14832787602),(1572,837755298839748666),(1573,6715317457704702402614),(1574,1139543212648366256),(1575,127008761045127),(1576,9297978721614351261750),(1577,16980418716),(1578,1139547611231781052),(1579,8486321992267675230262),(1580,5111781293392435924909946780778527),(1581,76473561182700542774075563),(1582,129207784399023),(1583,68915893012529460567990442),(1584,129205167055017),(1585,68915413302585409808678928),(1586,1139544862251368636),(1587,299615645720236278105166258193),(1588,2535600811265774689945009487347729),(1589,824250548479680542),(1590,9799082014),(1591,128655344132265),(1592,1085466478122246174),(1593,1121528814205984944),(1594,1139547610761617589),(1595,16712081577),(1596,12987052816778924843040),(1597,139104060145757),(1598,495449289687171097),(1599,9150404799260976144438),(1600,74959009283906837427200087),(1601,10201538649),(1602,1053925882802675799),(1603,1134992876326101023),(1604,684613670324084766),(1605,1089954680358510679),(1606,106394622148047674742071328),(1607,1085473625149415454),(1608,136902151045150),(1609,16711688222),(1610,129208119345182),(1611,594249002253457507842127495198),(1612,136905372336297),(1614,126455918166118),(1615,16711983256),(1616,58639839069350577686372486),(1617,7121262966551994310710),(1618,76473598022154291630325941),(1619,14564303000),(1620,12953264182),(1621,9298276039463032750258),(1622,73146875099735434166681735),(1623,4612208486566060097565),(1624,108203104102101054196080678),(1626,1026923531458642074),(1627,8412584592956764577960),(1628,85772310036625),(1629,106115154427950),(1630,231462835003480),(1631,16175112368),(1632,8965982411568625025088),(1633,127005875363945),(1634,96217066455070),(1635,134156727894237),(1636,58827831902255),(1637,1117018063994421368),(1638,136351522816120),(1639,1540294300922478614),(1640,1540364119910842390),(1641,1134973634403524694),(1642,1135040155125456982),(1643,9150670528137773056152),(1644,10201784466),(1645,96218073235608),(1646,68915893012529460567990440),(1647,846779546229465235),(1649,8892389116999019921579),(1650,139104396075184),(1651,41874454751971109560475923759684337696),(1652,9298276039463032807607),(1653,1135043461781430389),(1654,9298276038910189830261),(1655,15235186856),(1656,1026923531660058792),(1657,68915929865474765376012422),(1658,9298249016208954138736),(1659,1089956880120168541),(1660,9150404784419448447030),(1661,38883610661525986256790174604684689439),(1662,103367400738063698075312153),(1663,8670843516337842946223),(1664,1094498966211616915),(1665,8412557571358597644442),(1666,1094478076094898346),(1667,869298093987963025),(1668,18777373889419200718953653516160606242),(1669,103367622207080622914215958),(1670,127554489729054),(1671,76473708779200820958544060),(1672,8929278100993700389035),(1673,10470252690),(1674,8671010152272834715817),(1675,132506654736553),(1676,132506654875817),(1677,1396179110363324438),(1678,124807120543914),(1679,1950094375933706257),(1680,240187873930778806523334483997),(1681,16711966903),(1682,1139513522210095258),(1683,98967322034200),(1684,128654941421674),(1685,1139514622124294240),(1686,68915745411550324989280394),(1687,9298276039459945726120),(1688,128658296397871),(1689,85765866643483),(1690,1288115259294613535),(1691,1053944573426270255),(1692,4908922523547625601238539262361647),(1693,1396163716931960863),(1694,124806852149401),(1695,1139544311555645621),(1696,1441187618913247257),(1697,10552384389708092006422),(1698,10588994098295986184221),(1699,238046348001302),(1700,86742641432381106170314774),(1701,139104060145845),(1702,614073271366162132170052993055),(1703,16711983320),(1704,869298093920878737),(1705,1026919682362540187),(1706,86445058993852979486130207),(1707,33247710807921911602077718),(1708,127008761110703),(1709,495445988937555997),(1710,846779546430816403),(1711,13873086583584708165718),(1712,6899789433930282745942),(1713,139104060137653),(1714,1139514622124294230),(1715,1094499511604994134),(1716,299610809315886946104511815709),(1717,307037240588872625725987373084),(1718,7707793551371443539972945437532246),(1719,96217066422358),(1720,76473265800571343117942816),(1721,9335169524304802865199),(1722,272376128451613101248544497686),(1723,9335119933581074186256),(1724,76471494611393044653211680),(1725,9187573052624927580329),(1726,1121523312620339286),(1727,563012083009732650),(1728,8412557569709867073692),(1729,1085466478122491990),(1730,495449289687269407),(1731,495445990749503519),(1732,9335119959969285799983),(1734,4612181467718618890272),(1735,12953264214),(1736,74959156740750440743043103),(1737,1139547602371862558),(1738,68725718564893),(1740,869298093920854161),(1741,309514329630138465305336471574),(1742,56221765722366878559764511),(1743,126451421405270),(1744,1441257439646679072),(1745,9335137998015349260457),(1746,1139547602372214831),(1747,9335174031211018698863),(1748,153824247165813226898073070772647151149090),(1749,56221765722369079529177119),(1750,126451287154774),(1751,6862891417438855102495),(1752,132504641470633),(1754,274842335979798185815526596634),(1756,76473745406905113113313338),(1757,4058549426188382871574),(1758,837770148085702714),(1759,76171476657679193709215774),(1760,104090266943430787814397664033383227294577861520671049882546749472),(1761,3357600187829731983391)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076534 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81c1798d771ae1 0x78c388872307c2 0x13f4281850102a2 0x54604f8131010e) (w 0x2bf439282f31af1 0x21a0f1c72307c2 0x78c3894207950a 0x27c0a882070e22)) (q (w 0x13a43ac409f8262 0x132415580b70c5e 0x21c06681518262 0x78e0988a98819b) (w 0x1c82066c09f0199 0x1c6c38e839116c6 0x356c28185010812 0x279c31789310e3e))) (q (q (w 0x36c20b85e911d2 0x1c4c38386fd17de 0x27c0988087019a 0xb942a7888e819b) (w 0x2dc4474862f0616 0x1c4443e87630402 0x27c0988087019a 0x1d8c20b8554819b)) (q (w 0x214444087b7111a 0x1bf20a8c13102a2 0x54438887231ad2 0x21c0668a3b1a9a) (w 0x2ce2066c09f0262 0x24341c1841f11ea 0x1d9444f8c8d07c2 0x4c444987bb10aa)))) (q (q (q (w 0x52a0a8c0870402 0x2d3c2d18965034e 0x11043bb840f09d6 0x1dc43b783e118d2) (w 0x13f4098876b0eea 0x114455b42078a02 0xf8447088cf11ae 0x102422083890722)) (q (w 0x140410380db082e 0x347c34286730a06 0x5440438a850262 0x4c40438d1f0d0a) (w 0x1d8c3768b7082a3 0x21c149815110fa 0xf8457341518262 0x1bf420b82930e46))) (q (q (w 0x4c40a887110e26 0x2d0a04fc09f019a 0x3362cd859f06de 0x12220a8ca750589) (w 0x260469d42078646 0x2fbc50585eb03be 0x12d609880b7068f 0xa84274c29907fe)) (q (w 0x267c69d454f810e 0x15d6275814a8aab 0x6ec2d1c1311441 0x80c1bb46ed8a9e) (w 0x14ac12b81968e03 0xddc43081f7131a 0x20043d1880b016a 0x168c08380b71026))))) (q (q (q (q (w 0x153c04381310e02 0x90405643778dda 0x13f409881768a9f 0xa6431587b88ddb) (w 0x21c1bb86ed1112 0x288425a808686ef 0x27a376c131016e 0x1554186437786ee)) (q (w 0x88421a45558262 0xbcc2758ce50aa2 0x170405783d0886b 0x160c1a78647159a) (w 0x104c20885ad0a96 0x247c47c89ab081e 0xc322c1c997123a 0x2d42da87018ff2))) (q (q (w 0x45c08c80e701c6 0x1a1431c892d0fea 0x38e09884150882 0x204c40784351021) (w 0x203427e85030a02 0x45c0738582886b 0x18fc510892d016a 0x206417984350b07)) (q (w 0x201c4de881701c6 0x1bb440587a31002 0xddc04f8131010e 0x279c1b3840a886b) (w 0x1bb62098ae9122e 0x282c2f581df1305 0x182238ec1310232 0xb241638cd50356)))) (q (q (q (w 0x45c22180d3019a 0x18dc47489c112f6 0x4c4186862f0c62 0x140427e888110a2) (w 0x18261f583ef111e 0x14ac12b84a90f71 0x1edc44081f70ff2 0x13f44448503110a)) (q (w 0xbbc129824e8e3f 0x4c41868609059a 0x93e44784fd1112 0x34401a8d611485) (w 0x13b401d87b90142 0x14ac29481570952 0xf5c12781f70e3e 0x201442987b710a2))) (q (q (w 0x14044438503110a 0x223c20a84fd1112 0xc3201dc0a310fa 0x39c31c81570e3e) (w 0x252422081170d0a 0x223c20a871d0076 0x1edc428813115b6 0x45a01dc80510fa)) (q (w 0xb84496898d10c2 0x4c4592863f10c6 0x23e429c80588143 0x14ac24889971b0a) (w 0x80c0fc81fd1112 0x223c179860703ee 0xec2d180b30142 0x1edc43e8805111a)))))) (q (q (q (q (q (w 0x3d421a88511102 0xabc09880870092 0x3da01dc377013e 0x28609880870de6) (w 0x3dc05081af1b21 0x21c25a8131010e 0x6bc32c87688143 0x21c07b80a1102e)) (q (w 0x223a050c2af0262 0x4c456d8b711736 0x21f444687631ab6 0x21c1bb803b0142) (w 0x41a01dc09f0262 0xea050c13101a6 0x356c3b140f78526 0xa3c142800c82af))) (q (q (w 0x3bc2f9846302be 0x32aa0d7c24701e2 0xb1c177824f9a7a 0x193a0d7c247035e) (w 0x1a34316814f07c2 0x1844c8414f8d66 0x53e030814e86ef 0x53c20a806110f5)) (q (w 0x3c40778377029f 0xdde2808503055e 0x2f0c44a8a751a05 0x10d402e814e886b) (w 0xcf4696414f851e 0x25416382cb073a 0x44122809d0176 0x14042818377029e)))) (q (q (q (w 0x3c46b04095835e 0x6be12984ce829f 0x2214030814f1786 0x13f428180951112) (w 0xa146788150812b 0x54617989cb051e 0x2521bbc28f16a9 0x1840af409582a2)) (q (w 0x3bc07882470be6 0xe76098810682a3 0x93e5e18247049d 0x10d667686191999) (w 0x10d2267c3e115f9 0x14e61278bc3051e 0xdbc309898d0619 0x18e417083ef07d6))) (q (q (w 0xa9448e89170de2 0x223c66a84150c7e 0x22043db887d111a 0x4c4127853910a2) (w 0xbcc1bb45398142 0x2540508bc30a72 0x137204ac131010e 0xa3c0278d2919de)) (q (w 0xdde0438501050a 0x2ec29cca1b1999 0xa3c142837701e6 0xb9403743778262) (w 0x1d8c4478885110e 0x29e41bb887d111a 0xec07b80950262 0x21c2808503013e))))) (q (q (q (q (w 0xb9605d8a4c80df 0x2540378c531972 0x1be04f803b01ee 0x4c421186bf02ad) (w 0x354a0abc0d314f2 0x55c629828f050a 0xec07b809500de 0x14e43dc406f813e)) (q (w 0xa3c142895904fe 0xec07b80950262 0x3602037c06f013e 0xa3c142815787ca) (w 0x3dc04a806f18a6 0x254a01dc03b013e 0x2af2037c2c71726 0x5c631409587c2))) (q (q (w 0xbc465a409f801a 0x9fe13483e481ef 0x28920b1c13102c5 0x237a1bbc8e708a2) (w 0x4c43da882f03ba 0x18ac27441dd89fa 0xcc043816303ba 0x2bf440c41638076)) (q (w 0x231c25188948847 0x282274c1311052 0x273434540a182c6 0x3400b8cef0026) (w 0x3a467345398532 0x8160988205073a 0x1ef43d484a310f5 0x181e07487fc873b)))) (q (q (q (w 0x2abc3ed82b11851 0x15c08583f50782 0x4c25187bc80af 0x4c43ed8c29001a) (w 0x2c9c3d4410b89d2 0x174030840f0f7a 0x4c41ce405d821a 0x81402e805500c2)) (q (w 0xbfc04381310066 0x17404e805680bb 0xcc024820505fe 0x2840b182990076) (w 0x236c11989b480af 0x13f40988da71026 0x273445a405d81d2 0x174315853908c6))) (q (q (w 0x4c40c28db91b4a 0x140428184fd0066 0x15e02b803b010e 0x361202ec0290181) (w 0x30a41ff80b71aae 0x4c401982990542 0x15e149803b00ae 0xec02b81310d25)) (q (w 0xf8432540578526 0x20cc05b8415013b 0x4c43fe88351046 0x30625188e48143) (w 0x4c440c84a3100d 0x28404384b5021b 0x2840f1810c82c7 0x286019808702c6))))))) (q (q (q (q (q (q (w 0x20b4086c4eb1391 0x168c27e8501105e 0x1ff441980b707c2 0x103c5a741638262) (w 0x2054254864f07fe 0x203c408849712ca 0x1e8c40089bd1026 0x140c28085f7096a)) (q (w 0x21c050803309fa 0x361c40341858262 0x21c0b1818503c6 0x28605080330262) (w 0x208c41983e101c5 0x1e9c40e8827106a 0x4c4060889e81c7 0x228416a896e8183))) (q (q (w 0x128c28d41638262 0xf84098816301d2 0xd3c3588b7882c7 0x1fcc32f8a7d0692) (w 0x23e44bd890d022e 0x18dc20e88e91362 0x2edc4ec862f0c66 0x1eec42a88a105aa)) (q (w 0x2d41f081311126 0x6142518660830b 0x3040988163051e 0x6163bd85ea82c7) (w 0x78e1f081310232 0x42a102c1311b69 0x3843fc8257002e 0x215445082d5040a)))) (q (q (q (w 0x38627488930f76 0xa3c07081851299 0x14ac24881e3016a 0x3041f0816303ee) (w 0x30604381dd01c6 0x20ac41683e11b81 0x20744118833105e 0x370c0f040e18f4e)) (q (w 0xc32071c131010e 0x38c070410b94d6 0x13f428185010182 0xcc02b80a1010e) (w 0x1dd2071c1310076 0x35cc46e88cf0aa2 0x140c27e88c310ee 0x58c1f0865c82c7))) (q (q (w 0xb3416988f90cf6 0x253410285eb11d2 0x384071853b01d2 0x13f428185010182) (w 0x2840198131010e 0x20ca060c03b00ae 0x38641a8823099e 0x227c4728415164d)) (q (w 0x4c457988a081c7 0x58e09880e10e2e 0x247462482fb0b05 0x20cc1f0828f1852) (w 0x1e9c40e88271046 0x227a0b1c1630262 0x4c443141858e2e 0x80c3b6889a83bb))))) (q (q (q (q (w 0xf8404381dd03ee 0x3040b181850e2e 0xec02b80a10066 0x9d451f81ea8077) (w 0xb140778c2e80af 0x2e4c611822b058e 0x132438a885b1452 0x345a050c087016e)) (q (w 0xbbc2e340c18442 0x34ac6a540a18142 0x2844f28535070e 0x288428188a70182) (w 0x132438a83af1156 0xec0438809016e 0x28601d887f14ee 0x290c077806102d1))) (q (q (w 0x28a42e3885b1726 0x3042e382ef0182 0x13f428188ab114e 0x8ac1668d4282c7) (w 0x171c12b898c830b 0x22ac08d80c110c2 0x229c0c283070406 0x187c69d817902f6)) (q (w 0x18fc57b85c90c72 0x21c4488163126a 0x195c42c87bf1146 0x202405b81230ece) (w 0x28601d80a110fe 0x58e07880ef0f81 0x286050803b14ed 0x61649a85c90235)))) (q (q (q (w 0xb540eecd490235 0x202444880e9010e 0x154445341e18076 0x13f428183871156) (w 0x22c40c2885b114a 0x21c40480b703c2 0x209444880e910fe 0x22420f0c03b0142)) (q (w 0x125c1d441e38946 0xe1c45588a70b56 0x81627e85031452 0x78601d8a7703c1) (w 0xaec15e82d904f1 0x17a42f586231302 0x228c04380b70f62 0x3a443f88590f7e))) (q (q (w 0x28441282d31122 0xec0f087670246 0xa4c1028d5a8563 0xac440481e31162) (w 0x21c0f087670246 0xec05088251122 0x3a40ee808683c3 0xb3405088251122)) (q (w 0x21fc40480b703c2 0xee01d8a770076 0x31c2050c1a9046d 0xc1a0eecac90a9e) (w 0x18e42ac80b117c2 0x2c631f891915ee 0x14e20f0c03b0f15 0x13f43cb87910542)))))) (q (q (q (q (q (w 0x78e01d877d0a06 0x816295829918e1 0x1de460f820b0dfd 0xb12105c78f0f0a) (w 0x187c5f881ab17b6 0xb8425042378c7e 0x138454583810a3e 0x244c37086b70e06)) (q (w 0xac40ee87968563 0x8dc0bd81750f26 0x15fc3c787790f2a 0x26dc16441dd96a2) (w 0x79c3cc81ab0722 0x82c338860d03ba 0x10540f189350c7e 0x1df43bf860b0f26))) (q (q (w 0x8ac05841dd8076 0x5d43ca82c50366 0x7a45a881ab02f2 0x2af4306879903ce) (w 0x1e3c3c287790c7e 0x5a058c60b0f26 0x30463680ef1aba 0x4e40588751192e)) (q (w 0x1e6c6df83e10cae 0x1dfc305879303ba 0xec3be87890f22 0xec3ce81e1082a) (w 0xb12058c03b0f02 0x315406e84d50f96 0x5d60b982b881bb 0x2bc4248851f0f2d)))) (q (q (q (w 0x137c1ba8baf0b26 0x5d42b08c5503aa 0x8dc35b817b0f26 0x364c3c389cb1226) (w 0x5ec213879282eb 0x6ac5f88a7502e6 0x5d406e82991776 0x1e4a06ec9cb1b26)) (q (w 0x140c53487970aa2 0x34320bac78709fa 0x124402b817302f6 0x183430f86d10b16) (w 0x1d440ba863f1226 0x1e6c1f0810b0272 0x15e4e5878901ba 0x331a06ecb05058d))) (q (q (w 0x6ce2d585ad09aa 0x1dfc01d80570ef9 0xec05887810076 0x1e640a8824e80af) (w 0x1a3c48c865714a2 0x1e243cd83e10f3a 0x1d443ca85010163 0xa4c3cd83e10f3e)) (q (w 0x1a220a8c79d0f12 0x1a3c32b806105ca 0x1e6c1f0879d0f22 0x1d440a88b930f12) (w 0x1e743cd83e10f3e 0x2b20a8c2930f12 0x272c52641dd848e 0x24d433385fd0146))))) (q (q (q (q (w 0x7743cc81e18f16 0x1404149879b07c2 0x1a220f3c7890f2a 0x70c52680bd0176) (w 0x358c61b41c39a0a 0x8dc53481e0846f 0x1e6c1f081c30f32 0x272c3c481e70526)) (q (w 0x1e0401d877d02a2 0x2e7a02bc03b00ae 0x150a0a8c40f0876 0x152c50881e197b6) (w 0x137c0bd86f10902 0x14a424887930d76 0x1e2c29584151592 0x187c101879703ee))) (q (q (w 0x14042d989210c7e 0x79e3bf879d0f2a 0x79c3cd83e11501 0x1e5c0fb89130da2) (w 0x1e5428087890406 0x309c4bc879a83cf 0x7dc3ca850103ce 0x93e3c482030f2e)) (q (w 0x18ac158c2991859 0x291216cc03b0573 0x12443cc84df14a2 0x36fc2958b510a52) (w 0x1e5c0fb85030f26 0xb963cd879d0406 0x80c3cb81f70eda 0xb6417fc79b07c2)))) (q (q (q (w 0x80437f824f0f12 0xec3be82030f2e 0x7dc3cb824f19ca 0xec3be80570406) (w 0xb6620a88d0849f 0x3421cec3e10b15 0x1fe21d4c3bd0786 0xa4c6df43c38c76)) (q (w 0x244c37085a1060a 0x7dc2f2852909be 0x140410187970f12 0x36fa182c7950f3a) (w 0xae417280b11832 0x1bfc10187970f12 0x15c3c083050402 0xc16127803b0efa))) (q (q (w 0x1b0c50889f50a6d 0x115c58389970f26 0x8ac1238cf10f32 0x1e443ca80ad0a02) (w 0x70c275823687eb 0x1e443cb8c2707ea 0xc1410187890f02 0x15c01d877d049e)) (q (w 0x18fc31c830680af 0x1e5c16684fd0387 0x14040e142378efa 0x82a127c2cd0f2a) (w 0x82e3c4878b0572 0xec11b81e30f3a 0x140c0bd863483c7 0x29443cc8b510f26)))))))) (q (q (q (q (q (q (q (w 0xc1c31988f90b0e 0x93c0f1879b07c2 0x1e243bf82cd0efa 0xbbc61641e38076) (w 0x80415c86fe846f 0xec3be82030f2e 0x78c0f382ff03c6 0x15c01d877d0f12)) (q (w 0x79e17787b883c7 0x1e5c09c84fd11d9 0xf844ec424f8ea2 0xbcc166824e8573) (w 0x105c15c879a85ff 0x1e243a880530272 0xec3be82ff0f16 0x2c9215cc2f3059a))) (q (q (w 0x1d4437f813917f2 0x3400b86ae85ff 0x1141bc43058026 0xbfa022c52900da) (w 0xbc417982b90402 0x1e04166803b0efa 0x78e0f180570076 0x13f405842b98526)) (q (w 0xf843cf87510f2e 0xbfe3ce87890f36 0x140c32b80c10f25 0xf843ce80b10d1e) (w 0xbfc058c7890f36 0x1e743cf8751046e 0xbfe3c4879b07c2 0x1d441bcc1390be1)))) (q (q (q (w 0xfd63cd83e10f3a 0x1e5c1fa80b1046d 0xae43c482ff0406 0x78c02b803b0efa) (w 0x309c029824e8163 0x4e407c89d883c7 0xdc02240f98ea2 0x80c10087970dfe)) (q (w 0x1e6c1f080f903ee 0xb343c48c2d03c6 0x1df405882f305e2 0x1e0402b80490076) (w 0x82c3cb40378076 0x195a022c7ed0406 0x1e4c27384a5040a 0x12627e85030f2e))) (q (q (w 0xb943e486a70d2d 0x1e2c3cb8795082a 0x1e7416a84fd0a02 0x1e5a02bc79b07c2) (w 0x2c60fb820312f2 0x2f643cd80570fda 0x15e3ce82af0066 0x2d2a07cc79102e9)) (q (w 0x190c32381758716 0x124c24e85bb0b86 0xe041bd82d1059e 0x1b4421f8307073a) (w 0x544333897b0c72 0x1e2c49a863f1226 0x1e143bc83e10216 0x12243c9410b8f1e))))) (q (q (q (q (w 0x16345f8844708de 0x137c27587950362 0x152c1ce85ab0922 0x16cc48c86d10d46) (w 0x42c3cb83e11226 0xabc01980f90162 0x2afc2d640b18f36 0x267431b854b12f6)) (q (w 0x1d4409c82d30612 0x2f643cd83e10162 0xcc01d877d00ae 0x1ab202bc037055e) (w 0x2c6009800d002e 0x3e611983910a6d 0x1f3c45c886d1329 0x1e407686f88217))) (q (q (w 0x10242038a53004a 0x19ac4bd86150bfa 0xe4437086e91362 0x10545a88799173a) (w 0x14043c587930f2a 0x1e6c1f087790a06 0x114012c79d0092 0x1e741578033059a)) (q (w 0x7dc10186aa808b 0xe743f680498922 0x244c36880450f36 0xabc01982cd004a) (w 0xdc01d877d0f3a 0x105444c402580ae 0xbec5fc404591b2 0x280c09c86570ea2)))) (q (q (q (w 0xb340e140799b26 0xcc02b8079184e 0x1df40128037055e 0x1241ce41518076) (w 0x244c31c86d1060e 0x544166879b0c7e 0xcc01d877d00f2 0x9402b8037055e)) (q (w 0x150c049895c804b 0x3b42df40338a82 0xec012878c806f 0xde0758036804b) (w 0x187c0bd8d3b0f05 0x1f8441d85030c7e 0x244163403b908a 0x1ffa024c5490be6))) (q (q (w 0x2f7a01dc0250076 0x27342bb40579806 0x37203cc5610faa 0x2bda03cc07905e6) (w 0xb3416380938456 0x1e442784151516 0x1d744e6881b1092 0x46c09280d301d2)) (q (w 0x20e441f88431442 0x1e0c41d80b70076 0x1b8449a85c90ffe 0x211c280883d1226) (w 0x9ea03cc0250fc2 0x3f42a440dd8456 0x17f41c4884b091e 0x1e442683e107a2)))))) (q (q (q (q (q (w 0x20ec05b803b107e 0x24d433387ff0f06 0x140441e863f0c3e 0x1e601287e1108e) (w 0xb12075c62b0d79 0xbcc63240dd81ba 0x1332076c4570ac2 0x10542708a8b125e)) (q (w 0x206c42480ed109e 0x34c074875d01d6 0x288408d8125183e 0x1e0c41d80b7107e) (w 0x1b8449a85c90ffe 0x20f42d986a31226 0x3ae22388470a02 0x134c0d580930595))) (q (q (w 0x34c07484051036 0x21341f083d10236 0x1a8c03c844701d6 0x24d42d985c90cce) (w 0x140441d883d016e 0x1ffc3f0883f108e 0x1fa203cc0250f06 0x290c61c4093804a)) (q (w 0x3a442480c11036 0x46c27e8c1f01a6 0x199c496893517de 0x20f43f085fd0cd2) (w 0xec3c187ff016e 0x20ec049884d07c2 0x15a049c025107e 0x1e4049884b08a2)))) (q (q (q (w 0x30e201dc03b004a 0x9401d8285051e 0xee092875c804b 0x1d7202bc1b10b71) (w 0x4946ad4079882e 0x3ae092869c8127 0x3b607383610819 0x29d207ec17b1961)) (q (w 0xa542448bbb08ca 0x171a0a8c2eb0536 0xbdc67741c38536 0x8162a5861883c7) (w 0x63e247800d031d 0x82e20b898516e1 0x93e092812f0df9 0x150a15cc3e50be5))) (q (q (w 0x227a133c26704de 0x235c4728775145e 0x11a41f242d19066 0xce6778c3b0066) (w 0x1e72172c2950536 0xf9469742ff990e 0x30b458587b887eb 0x2b414d8ca90456)) (q (w 0x2a6c0e1441d85d6 0x70c10f87568387 0x11be14a80248387 0x1bfa24bc16b044d) (w 0x29d2127c24f1732 0x135c26e849d88ce 0x2b62251ccef0943 0xbac0ab44b5824a))))) (q (q (q (q (w 0xa6c14a8315197e 0xc52267c1470446 0xe62269c2eb0286 0x271c001854d0cb6) (w 0x11041d28651019a 0x33609087668007 0x140418280d90d29 0x30a46948c530362)) (q (w 0xb3417b82f9185a 0x1a34280809481b3 0x346948017199a 0x25617287db0026) (w 0x32fc011829f052a 0x366012808701b2 0x2dc0d880e9131d 0x2024412878d1122))) (q (q (w 0xb3401180d91152 0x366012830f010e 0xc1405b81251b75 0xffc6148c2d18a6) (w 0xb9617b82f90b8e 0xcc11988bf0129 0x30a4694829f0622 0x25616682951626)) (q (w 0x1dc43cb80931135 0xbfc28a85a0860b 0xf8448e843f0b16 0x172c36886e105a2) (w 0x24d431f891312f6 0x2545158305053e 0x25601182e5059a 0x22440d880e90d29)))) (q (q (q (w 0x25445488250f1a 0x21c16680d9144a 0x32fc6654095804a 0x226467d879481b3) (w 0x3641f089790a02 0xc5414a811d0286 0x332469440d9838a 0x3640fb82951852)) (q (w 0x9404a8023010e 0x1441b0804281b3 0x59411881790b7e 0x7fc02b81eb05ae) (w 0x188c4cc898f03f6 0x1c542f485ed0852 0x50c0a388ef0ece 0x6c405b80e9023a))) (q (q (w 0x20943c681c31122 0x216451488a91012 0x21c06c88a30f7e 0x34e2021c023004a) (w 0xf842808d37157a 0x1f6c6148d290066 0xa7c0fb8223199a 0x14614a8143062a)) (q (w 0x24746df83e101c5 0xc5414f811d01c2 0x6ec51040578046 0x93c6d78b2701b3) (w 0x38414a8c2c81c3 0x14451580570446 0x21446a40578046 0x2aec2f482330c46))))))) (q (q (q (q (q (q (w 0x2dc16e8125096a 0x204441688d90ede 0x15c28088990f2a 0x10c3ab802300a2) (w 0x10e04a8025010e 0xa7c63282051999 0x8c5128025052a 0x943ab8043012a)) (q (w 0xa7c019843480a3 0x32aa019c023052a 0x8cc456846f053e 0x35fc1ad84470456) (w 0x1e3445588b10362 0x21644548809104a 0x14401988a30f7e 0x940438043144a))) (q (q (w 0xcc14a84a28067 0x4946904033804a 0x146677818e8087 0x15e01286cf0065) (w 0x1d8c3c4809310f9 0x3862b48c64812b 0x24e44a80930ed5 0x250469481570a02)) (q (w 0x1072071c2e905d6 0x21c14a8d290a02 0x920a1c033004a 0x2dc5c74179853e) (w 0x29cc64780ad031f 0x38c2128295062a 0x94043803300ae 0x50c4cb8981012a)))) (q (q (q (w 0x235c1f080428387 0x1e5444c88110ede 0x5e40e18501110e 0x10720a1c0870286) (w 0x28940128033052a 0x63c65441c38286 0x260414a8c2d015a 0x21c01980e3132e)) (q (w 0x2540a18a25004a 0x38e0a18a250386 0x2bdc2a5856319d9 0x2dc6668cef0c32) (w 0x29cc64787b90287 0x63e14a829f09a6 0x21c6df8c591715 0x2540e1c24f00ae))) (q (q (w 0x133c02b818f02f2 0x54204ac0250066 0xa7c38c871b07ea 0x29d20a8c29519de) (w 0xb1461d858719d6 0x308c496822b0db6 0xf840a8812f17de 0x323c67787b9199a)) (q (w 0xa5414f84d314e6 0xc205415185d6 0x279c4e0867b169a 0xdf41c185e911d2) (w 0x1c4406d820b16e2 0x2144440887d111a 0x70c3b18789111e 0x544515824f02f2))))) (q (q (q (q (w 0x141c26780950a06 0x15c0198025010e 0x328a001c0e30976 0x134c61682270286) (w 0xc14a8033053e 0xa543dc802500ae 0x24c0ab4057804a 0xcc02b8295185a)) (q (w 0xa540284033804a 0xcc27e88e71176 0x1d5c01280870006 0x105c3a84003804a) (w 0xa6c00140338f16 0x275c0794003804a 0x44435f4051858e 0xa2c0014057964e))) (q (q (w 0x36fc3c44003804a 0x24e09785da804b 0x256098812b0e69 0x38e39e89a30e65) (w 0x446098813d0e51 0x50e1f180a71ae9 0x11b461c41519076 0x211c42484ab169e)) (q (w 0x140427e8d89108a 0x1a743ae81510a06 0x20e404a80a707c6 0x1e0c39a883b1086) (w 0x5460ec8003107a 0x5e600b8cef0571 0xe0c1b683a71ad5 0x23a433d84450882)))) (q (q (q (w 0x29c3898b3d0232 0x343de418f90aa 0xa0c0e1c0170026 0x63c0a28315043a) (w 0x3d40a18895113e 0x7ae6bc888c831f 0x14f417c8595031e 0x1d320c7c1d90006)) (q (w 0x1cec39b873d0b06 0x14f40c787410e56 0xbe40ec8003051a 0xa346bc879a831f) (w 0x63c3c4872907c6 0x63e17c81d90006 0x7ee616812b1a4d 0x47418a81a50506))) (q (q (w 0x76400182f9031e 0x1d946dd8822831f 0x15a071c0e30286 0x29c393873d082e) (w 0x2bfc43e405781c6 0x15e29e80570ec6 0x2d54071c0d3163d 0x8166bc874c83ff)) (q (w 0x7fc10280a703d5 0x15c17682830512 0x764001828d0a7a 0xcc58c4057831e) (w 0xc02b87890e52 0x1c9a019c18f03b2 0x1d4202bc12b024a 0x15e02b8729026a)))))) (q (q (q (q (q (w 0x764001818f0066 0x2c645d80b08067 0x33bc4b5418f89fa 0xa0c144818f1a52) (w 0xce0a880330a02 0x2c8a0a8c8950385 0x1c6404f418f94ea 0x7ae20a87da8387)) (q (w 0x7fe474867b0882 0x7fc4a5885f0231 0x960ec8003004a 0x7fe3a783f311c9) (w 0x764001853d0049 0x542012c28d0506 0xa0c0fd80250506 0x21f2012c1d90006))) (q (q (w 0x8163c5873d0c92 0xa24012420b925a 0x1d3c1f1888e804b 0x8c665e852a844f) (w 0x14f422081eb02a1 0x7640018283051a 0xae608b878883d7 0x1ee46748ced1529)) (q (w 0xa346938cef199a 0x7ac33f88f90506 0xa2401281d90006 0xa0c14481fa804b) (w 0x960ec8003004a 0x7ae097813b0e51 0x7ac37f812b0df5 0x7ee1f1874483d7)))) (q (q (q (w 0x3a420a8ab31569 0x1cd4427883d0172 0x943c180951036 0x2e60ec80030066) (w 0x1cd405c83e31075 0x7640018033004a 0x24b45a48bc28173 0x110434e86850eba)) (q (w 0x20f441d83e3014e 0x25439a884f182a 0xc01980250f06 0xcc0128c3903b2) (w 0x114458340b98172 0x13f442388451092 0x10540a18a1d0a06 0xf8c053883d1256))) (q (q (w 0x25405c8735109e 0xc01980250f06 0xcc012883b03b2 0xce0a28b6a804b) (w 0x23ba05cc3e513c5 0x2a82168c5fd135a 0x3a445042d78052 0xfb432342dd906a)) (q (w 0x33ca172c37b0702 0xbfe0098171001a 0x4bc38c8295013d 0x1d6c06d8822813f) (w 0xc461c287ee860b 0x122a1adc4e10de1 0xc0c0124361834e 0x1d241f188888733))))) (q (q (q (q (w 0xfd66428886874b 0x107639983e31041 0x109639383e30ec5 0x1faa214c2710fbd) (w 0x22c66f4387870e 0x54e0a981b68117 0x15020dbc45f1681 0x1854428443588a2)) (q (w 0x1bf221fc31910e2 0x63a237c713082e 0x37c549418f87ca 0x1c2409d873281bf) (w 0x12ae27088a88947 0x12d64f386c11659 0x1502267c0a715b1 0x4845b844d38642))) (q (q (w 0x1e5c08f87708243 0x13a61748ccc89cf 0x57228ac17f13b9 0xf84412451b848a) (w 0x1c11a45359042 0x8d66358794800f 0x14e646a84ff1199 0x14ee46c84ff11a1)) (q (w 0x2c22a8cdad110d 0x3343c6456389f6 0x2c5a066c24f0e2a 0xf84447424f89f6) (w 0x13fc41545779162 0x13fc44c4583905a 0x139c3a4458d912e 0x168e08f876689cf)))) (q (q (q (w 0x1dca0a9c04102a5 0x208a2dcc74b023e 0xf942a145bb9aaa 0x16fe2d58cef08ce) (w 0x176e41784fb1055 0x1ee466683e10b8d 0xf2e1e5847e8bdb 0x237444483e11155)) (q (w 0x17c629a883288ff 0x32822fbc417113d 0x182605f80190112 0x158c64e46198052) (w 0x25408887828ac7 0x1ab427d868a8c5b 0x10545c0810e8c6b 0x192620b89068c77))) (q (q (w 0xb24163824502b5 0xee01d87828c97 0x19460df82450595 0x19fc31c88f90fad) (w 0x143c49446578d0a 0x195e32b84450a26 0x147203cc0791079 0x4c43a8451d8cae)) (q (w 0x192a01dc03b0272 0x4c4344465785e6 0x13fc42346598f5a 0xe441b9465d908a) (w 0x1a2c27f86b486e7 0x8540bf81f48cbf 0x244c3178ba08d1f 0x1a56382864a8d27))))))))) (q (q (q (q (q (q (q (q (w 0x1e5234bc2690d91 0x11a34ec79309fe 0x23c6804047829a 0x1aae1db833e8d4f) (w 0x1ac63c881311085 0x149235ec245170d 0x167235fc46508ce 0x10a403e46c99472)) (q (w 0x151a214c27900fb 0x2f322a3c3b90782 0x1ba619183210032 0x19b4379c0e90811) (w 0x29c43c646f991de 0x20f237ec1eb0e7e 0x1d92381c78b0262 0x1e0a382c78b0246))) (q (q (w 0x1c263ae8735023e 0x20e238bc1290e4d 0x1594578471d8252 0x138e0bd84e28e3f) (w 0x2a6a381c7031121 0xa5c2e347258446 0x21631180848eaf 0x48c38b47698bd2)) (q (w 0x12ae25588aa8e2f 0x1dde14a829b19dd 0x20fc3b381230f19 0x269c08a403b8076) (w 0x4746a886fc8efb 0x1ca409987508f3f 0xf92384c7090e2e 0x23241e347178482)))) (q (q (q (w 0x1c5e38b82c6878f 0x2cda3e4c05f078d 0x1f2e07880ef02b6 0x2f5402780ef02b5) (w 0x3bc0af47cf9a0a 0x109e0c084268faf 0x254c077815b0589 0xf1e46483c70fbf)) (q (w 0x22c23ebc0f10fad 0x3c43ef44ab8956 0x1fae0de815a8fbf 0xc240fb82cd1865) (w 0x7960fb81e48fdb 0xc323f7cbd10bd5 0x4c43bf47ed8fda 0x33bc05c47f39012))) (q (q (w 0x2f540278d048173 0xaec3148b9c9043 0x231e620894e8c53 0x71447148f3988a) (w 0x134e19184d2921b 0x1f619b807d0efd 0xf52494c9a507a1 0xa5c615492b935a)) (q (w 0x169c0fa492f853a 0x201450c88848b4f 0xa5c5dd49418f12 0x272c53a494985da) (w 0xbb414e8949052e 0x256613682a29293 0x2fa4aec97d0889 0x18f24bcc0090022))))) (q (q (q (q (w 0x18f2040c3a70102 0x29f2039c3b300e6 0x105444e463d96fa 0x15b62b68af09307) (w 0xe724aec95d0555 0x261647c839d8922 0x263e14d8295019d 0x11024cac285019d)) (q (w 0x13f40a1499d87e6 0xf8414c88e0933f 0x269e45689a59916 0x173a486c90d11c1) (w 0x26de1868309032a 0x20f24ecc415080d 0x1940ae49dd8bfa 0x26cc54a415d80ce))) (q (q (w 0x101a4f2cd0b0a9a 0xf4a4fac66313ce 0x9441f4a03937e 0x282e2a68a94804b) (w 0x9ea037c7df00dd 0x303a3efc9810b62 0x1aea508c3890722 0x199c30a4a19891a)) (q (w 0x2876029879a9437 0x29d2336c66d0819 0x2eea517c26b155e 0x8cc4174a399882) (w 0x28fe25282069477 0x291639a80ab0ffd 0x7460eb81d10579 0x21a494c2331251)))) (q (q (q (w 0x25144354a6b92ce 0x2c445e3845690d7 0x252a4f7c4b113de 0x1f12538c0e90cda) (w 0x4c00684f1175a 0x15bc5778cef002e 0x129410389ef08d2 0xc322b6caf10ada)) (q (w 0x7dc489862f0cb2 0x3432f85c71872 0x31dc2b780170026 0x1afc29589650b26) (w 0xc3432c85c693df 0x1a8424084cd03b6 0x265c574862f151e 0x11246158aad1226))) (q (q (w 0x327432f89e3019e 0x341f28d291872 0x148c67780170026 0x124435f84df09d6) (w 0x171a0edc9ef0962 0xa4c1868d27027a 0x2a3c240817b032e 0x2ab448989970c5e)) (q (w 0x33c2248c390922 0x65e67783e513c6 0x6c431813f0b8d 0x197c35a81970436) (w 0x29d461c8c9d14c2 0x33bc00b8013001a 0x27bc25886bf0a0e 0x4fe0ed852903ee)))))) (q (q (q (q (q (w 0x16342a889e713d9 0x46451085e90a72 0x14c03e870901a6 0x2fa435d8547058e) (w 0x31d42078b5d09d6 0x27bc25786bf1772 0xa1c13582650532 0x28820cbc13f0ade)) (q (w 0x2d7404387091a62 0x1340edc05300fa 0xa642588191072a 0x12bc291813f050e) (w 0x65c27586bf13de 0xe542d381da8a8f 0xa644f784af0d7e 0x4fc0cb81cb050e))) (q (q (w 0x13ac29185470012 0x15b44f7813f06d6 0x1ce414987a4827f 0x197c5108143016e) (w 0x65e00c8015001e 0x19640cb84eb1289 0x216c429868910ae 0x4fc00780150032)) (q (w 0x13fc454413f8ada 0x29409489a0832f 0x12be0df87ec83b7 0x151e1f480a707a1) (w 0xda41b186050371 0x1bcc20681cf0082 0x172c33882bf0576 0x3a429b86c70d8a)))) (q (q (q (w 0x6e60948ab48083 0x18e4496830911ee 0x199c1ea41cf8252 0xafe5f68ae88577) (w 0x36621b1c0db17a5 0x48c3c4456d85d6 0x23a45b887888b97 0xb342e5830b0c5e)) (q (w 0x7644e1883b03ee 0x317c61945cb855e 0x32ba302c1bf0432 0x2dc443e47099b2a) (w 0x2d6c3dc48f78f12 0x21fa4a2c1bf1b06 0x23dc0d78711026e 0x25dc0a78d5c826f))) (q (q (w 0x1cec09a887e91ef 0x21fa09ac7630536 0x1e2215bc83b056e 0xa5439d887f0256) (w 0xc5417581349343 0x185c4d087b9043a 0x1e2209ac2b7023a 0x4d4388887f025e)) (q (w 0x87620a8440826b 0x1b6a15bc0630005 0x31d43dc49a18bf2 0x27b626f84e1111e) (w 0x1ee24f7c4270f71 0x25642c94a7385d2 0xb140d580fa92b3 0x27b46b384470482))))) (q (q (q (q (w 0x5ac5ac8451110e 0x2d6a4f6c26b0046 0x1a8c0fb84cd0356 0x13e427085b311da) (w 0x27be4f689ee94ef 0x20ea301c4e10c05 0x13f43dc829d14ae 0x4d416689ef0fce)) (q (w 0x8b444749ef93da 0x5de09a8176845b 0xb8c56381530999 0x64c2708a7705c2) (w 0x8b42d986a3010e 0x35ec6038887088e 0x4d44408177010e 0x21a0a9c507055e))) (q (q (w 0x54c27e8d67180e 0xa744f780231076 0x5de1d7883a82a7 0x54e4f681530f71) (w 0x105410e858106b5 0x244c33d813510fa 0x16cc35c84e10a3e 0x8b6443887f09f2)) (q (w 0x1c443b1805f078d 0x80c1078ac3010e 0x8c09a88531076 0x10dc6c7853c8b03) (w 0x21fc489867b026a 0x14f44c4876293db 0x27b43888147028a 0x18e409a8581062a)))) (q (q (q (w 0x21fc0fb81530c7e 0xb346b68da08b03 0x1b84116887f0b02 0x4d431f89130c72) (w 0x13e40a9888d0046 0x1232116c88f110e 0x1ee40c085818352 0x262601182ed01c2)) (q (w 0x1cec32a822b0159 0x8c1768805026a 0x8b44c487890006 0x11e4431422d8a0e) (w 0x221c27c81350006 0x147223cc22d1076 0x223409a887f0a7a 0x11e40a9822d1076))) (q (q (w 0x34fc05087b8845b 0x2441cf40a188a2 0x9041338048873f 0xc29e8d8c8093) (w 0x4d4050888f10fe 0x13f4011822d02a6 0xd845ad40a18fce 0x2840df87b90302)) (q (w 0x8c11684510092 0x54e62e80228143 0x8b63b18067078d 0x18f448e8bff122d) (w 0x1ae431f8639092a 0x13ec48986e10b66 0x1edc440857f10fe 0x64c296813510a2))))))) (q (q (q (q (q (q (w 0x1c421b0c83b09c2 0x83c16087630f92 0x218c3f68ac30586 0x18fc31c83611956) (w 0x8c09a88531076 0x2bda1b0c88f09f6 0x201414d847980fa 0x1f266b6887e892b)) (q (w 0x221427d822b0929 0xa7465544958142 0x221c4428361092a 0x284011804902a6) (w 0x1e2403e89a086c3 0x22342a584930b0a 0xbb414e829b18ca 0x125628381350046))) (q (q (w 0x278c63282c11889 0x152c63249898ac2 0x23e41848585059a 0x124c31f89970c72) (w 0x125441d8989111a 0x141c09a815306c2 0x8c050888509f6 0xd8633c81f482a7)) (q (w 0x8c02481530f71 0xba4476883a82a7 0x4d412082c5059a 0x1ee224ac023037e) (w 0x13ec0fb8495188a 0x54c35d81bf110a 0xd8224ac0230142 0x1aec0df84951886)))) (q (q (q (w 0x286050802302a6 0x290a0a9c2e50885 0x1f451042e581a6 0x13f409a8789092b) (w 0x10a233cc7e71b1e 0x19e40bb49898c3e 0x222a0bbc1350fce 0x244a33cc1770142)) (q (w 0x28f24d0c88709f2 0x266c4d08275037e 0x265c12c85c493c7 0x834443805909f2) (w 0xc2418684af03a6 0x3d417989e30c5e 0x4d442987b71102 0x184a2e2c595055e))) (q (q (w 0x110c2048381071e 0x2ba44f384170dda 0xb1c069887d10fe 0x265c4c082750456) (w 0x834443816509f2 0x12bc16681d305be 0x18bc33d8309061a 0x214442987b71102)) (q (w 0x19e42e28763026a 0x8c40281771076 0x244c5ad8d9e871f 0x21f44d081bf0b96) (w 0xe3c4f182f10f72 0x5dc40285c50ec6 0x32ba1c7c83b0046 0x53c3b1841b165e))))) (q (q (q (q (w 0x1e84069887d00ce 0x266c33582750456 0x4d442984af0c5e 0x9e415b807c8b8b) (w 0x18fc107861f0e22 0x171444384f910c6 0x20ec33c838f111e 0x8c0bb8805026a)) (q (w 0x9e46c7807c871f 0x265c4c0838f100a 0x5da2e2c88709f2 0x345422a46798142) (w 0x1bb60df8a7309ba 0x2d944f1c0671add 0x171433c86ed037e 0xe3e1c7802302ee))) (q (q (w 0x25da2e2cb651a25 0x2d94025867980ce 0x6fc0fa89c30aa6 0x8c0bb81d9055e) (w 0x2c7a376c38f02e6 0x13e409a8d8f00fa 0x1e2406986ed110e 0x363c32a873a93db)) (q (w 0xb1c1158805026a 0x27b63c4802313da 0x221c17687c9111d 0x1b8c01189ed0dda) (w 0x1b8e376888709f2 0x18bc41d813514a9 0x145c2ff46ed8dc6 0x245a2ffc5070976)))) (q (q (q (w 0x170c309841f06f6 0xfac1f782df02ca 0x1474184820d0412 0x1edc440888d10c6) (w 0x1b8c41d813510a2 0x54e0a98b0287d7 0xfbe1c083f10889 0xb7c2e18153083e)) (q (w 0x31f4184820d0412 0x22041f585ff0e76 0x20ec09a88510f6e 0x19ec31784f90dc6) (w 0x96423c42df8dda 0xc24106820900b2 0xb7c15b873b18fa 0x201409a87b71102))) (q (q (w 0x1b8c41d8023055e 0x8262ca862f09f2 0x83c1c2895101ad 0x20ec09a82090e22) (w 0x1adc33d84f90dc6 0x83c18842098dda 0x54c1f7863c85bf 0x1cec63e89b7041a)) (q (w 0x223c16f8711056e 0x21443db88810412 0x1b8c41d838f026a 0x1adc33d862f09f2) (w 0x54e25d89a110fe 0xbcc3b185cb10f9 0x18c21382288413 0x141c26e80a108aa)))))) (q (q (q (q (q (w 0x8c0df81f50dc6 0x54c443838f02e6 0x8240fa420d82ee 0xe3c0b98023037e) (w 0x8260bb8153110e 0x25dc0b5805f0451 0x154c5b28bbb0096 0x6fc0fa86e30a0e)) (q (w 0x221c1c781730046 0xae2025c17702a6 0x14ca15cc13501a6 0x1e84115820919aa) (w 0x2234445804b0572 0x12bc3178a3311d2 0x20ec0a98887041a 0x214c09a81770dc6))) (q (q (w 0x5dc22380a10046 0x54c44381bf09ba 0x345a025c02302ee 0x3492050c7b91b06) (w 0x54e050823f0572 0x278a0bbc1bd0cf1 0xc3431788e902a6 0x8c0258889026a)) (q (w 0x8262a8886282a7 0x6fc530420d826a 0xb7c0a9820c85bf 0x54e011804b1112) (w 0x154407dc44901f5 0xc46443888b110a 0x1e221c7cc830ed9 0x1104342892d17a6)))) (q (q (q (w 0x3fc3b1887f1906 0x9b40698a83081e 0x137c18880a11486 0x30cc39d81ab0906) (w 0xc4636782ed062a 0x214c0a9883b0432 0x222416f8805026a 0x54e2bf80230096)) (q (w 0x201409a88530621 0x8c025888905be 0xc460a981f70afe 0x28417881f31865) (w 0x12c4448853091e 0x2860a981f70046 0x13321f5c19b093d 0x1fb40d583ef9652))) (q (q (w 0x244c2d9862f0d46 0x28444285510892 0x54c0fb83111076 0x221c445813510a6) (w 0x8c025888905be 0x31d40d685268143 0x1fb40d584cd09be 0x20ec011813510a6)) (q (w 0x16cc35189130c5e 0x54e0258889038a 0x54c188c1f70619 0x154422489130c5e) (w 0x20ec4438135110a 0x27340258889038a 0x222c16f80a1111a 0x28602588890046))))) (q (q (q (q (w 0x12c44489cd1119 0x79c46488f682a7 0xfc4384876287e3 0x85410c883b00ce) (w 0x12c44481351b06 0x23ec3f644798046 0x29cc248883b0b0a 0x11e46198b5b0a56)) (q (w 0x2224011813510a6 0x18ca23cc88f0096 0x7b441d830d0abe 0x222409a81f70432) (w 0x23f4561449f8096 0xae22afc1351076 0x157c53982c70fde 0xfc43b1888f0046))) (q (q (w 0x25dc11f84911a2e 0x8c025888900ce 0x345c3dc852b037a 0x127c011804b1112) (w 0x2840a98cd508f2 0x14ac248892482a7 0x86415cc1bf0aa2 0x11e62d3852a87e3)) (q (w 0x222401183f10432 0xae401143f18096 0x222423c804b1112 0x2a2443e42b98096) (w 0x137c23cc9c110fe 0xc340df84d90c62 0x20ec15c81f7041a 0x223c011813507e2)))) (q (q (q (w 0x360a15cc1530142 0x8340df83f19882 0xd82106c88903ee 0x127e02588891932) (w 0x14cc13981190f11 0x24b449086c30902 0x18fc2d989970922 0x221c2a8852b0892)) (q (w 0x20ec106849f037e 0x8c4458805026a 0x54c442804b1112 0x24ba106c2b9111a) (w 0x834139c2191106 0x12c44482b9111a 0x12c1398888841b 0x16cc35183ee84e7))) (q (q (w 0x6fc44385510892 0x2224011849f0356 0x153444688850096 0x165c26642b9911e) (w 0x11242d988ed0d46 0x6ac0df88870aa2 0x7dc1f88885026a 0x2234139883b0572)) (q (w 0x223c0a9820d0a9a 0x12c44480230142 0x31044a240a19116 0x6fc025888908aa) (w 0x28601180a108ae 0x14940fb849111fd 0x15bc44681538a52 0x152c41d81350f72)))))))) (q (q (q (q (q (q (w 0x12c44484eb0b56 0x115c2368454841b 0x1ee4178820c84e7 0x2224139820d8046) (w 0x120a15cc4570096 0x13ac15c81c505da 0x12c44484570046 0xc29e89088573)) (q (w 0x2cc4446813510fe 0x2bbc4468cd510fe 0x115402588890142 0x28e21f7c2b9111e) (w 0x8c22b83f189aa 0x24b409b43ef87de 0x223466a859d0dd6 0x2b1414e876309be))) (q (q (w 0xb3453982e905d6 0x12c444802307de 0x4de15c888f08aa 0x223c09a8cd50d91) (w 0x18e4153830a87df 0x21fa153c1350dd6 0x223415385a11662 0x115423584df07de)) (q (w 0xa9e166883b111e 0x22346398253146d 0x94c66a815284a7 0x11543f38135054e) (w 0x13545dd42539076 0x115c09a8cd502a6 0xae409b82531076 0x8c02588890142)))) (q (q (q (w 0xfbe5dd8022854f 0xfbc26a8a3718e5 0x28409b825308ae 0x115415c82a7111a) (w 0x11540d7804b1112 0x35f20d7c04b1112 0x5ac11284550096 0x94e09b80a1035e)) (q (w 0x14ac153c5110c65 0x94c4468cd50556 0x1f9c09a8711044a 0xae402588890142) (w 0x6bc0b581371076 0x161423c86d2844b 0x161a1f7c49104a7 0xc3431988f91906))) (q (q (w 0xadc1f7852b03ee 0x223466a815309be 0x223c0258889026a 0x89409b883b0572) (w 0x115c1f88aee826f 0x115409b826b0046 0x4de0d7804b1112 0x1ee414b8d5f1119)) (q (w 0x24920d7c4910352 0x114c154422599aa 0x14ac3678a390352 0xcda15cc2ed038a) (w 0x12243c489410006 0x4dc05087e7026a 0x12c444852b03ee 0x221409b848887df))))) (q (q (q (q (w 0x2843f383ef0a06 0x33546b285aa87df 0xfc609a81530a96 0x221c2808003071d) (w 0xe3e44687e709d6 0x94e4478cd504a5 0xfc426f8523071e 0x124405080231076)) (q (w 0xfbc252888d0952 0x94a1c7c04b1112 0x137c252888d0922 0x12c44483ef0a52) (w 0x94c27582b884a7 0x12c44480230a52 0x15cc24242538142 0x114e492888c8573))) (q (q (w 0xe3c129852309ad 0x12c444813707de 0x221c280845288db 0x1ee415c8cd508da) (w 0x8c1c782530a46 0x12a424880a10fce 0x22241f784a5111a 0x121466a42b98096)) (q (w 0x221c28084530a96 0x8c129852309ae 0x124409b80a10fce 0x22241f784a5111a) (w 0x140411242538096 0xfc427684f1110e 0xae419f82531076 0x12a425384a5111a)))) (q (q (q (w 0x222444188530046 0x124405087e70096 0x16dc07e425387de 0x3f6281888b110e) (w 0x79667281e514c1 0x45a15cc7cd0fcd 0x1e2428184e3007a 0x1ee412b87f90c02)) (q (w 0x223425882b903f2 0x1edc440883b044a 0x12ec01182af026a 0x18fc30681e5125a) (w 0x5ec1f7849101fa 0x94c4428503100a 0x222405087e7026e 0x18340f281af0096))) (q (q (w 0x3f4489863f0da2 0x94c442850302f6 0x222440283ef0922 0x4dc05087e70096) (w 0x290c27586e4807b 0x28d2050c36b1882 0x12c44487b9043e 0x15145fa8c4681fb)) (q (w 0x9042b481379506 0x8c01e82ed01fa 0x904623854481fb 0x5dc61941af97ea) (w 0x16b45fa81af1b06 0x36c419f417790a6 0x360c2b3888309e2 0x360c29488530ad2)))))) (q (q (q (w 0xf40bb85690f72 0x5de02588890046 0x45c08c80b301a9 0xcfc16083ba8167) (w 0x345c25985a70d76 0xf444188530a56 0x222401182f11b06 0x22245328ba70096)) (q (w 0xbc46c184f30096 0x35602588890046 0x223429382a70611 0x3542a585610b4a) (w 0xb3417887b91b06 0x222409a802302ee 0x3f441d803d0096 0x5de09a815281ab))) (q (q (w 0x1f9c44385010de9 0x8960fb852a83cb 0x12cc0f28253861a 0x5dc27884eb067e) (w 0x152c2b08567111a 0x2224441813510a6 0x3f441d803d0096 0x4d4129417781aa)) (w 0x214c19f84b30dea 0x14042d683751106 0x1f9c2d584eb110e 0x3cb))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1425561),(3,1338782651207984607975840436797446),(6,125356406538375),(9,125356406538379),(11,125356406538387),(13,657604719695413264),(17,12483739734),(18,105565397712943),(25,1085473625686122641),(27,122407096840672632358789126),(29,12886179873),(30,16241836118),(32,2332739577330310856679650824142879),(33,29319808829440772280672285),(34,1135035756072149085),(35,544755279586764154399802687632),(36,133605830910133),(37,12214739030),(38,1053944579198673062),(40,846779546229506194),(41,139104932995102),(43,85772108308513),(44,2515266397298923014271456770277404),(46,12215050386),(55,73450914385105060206190726),(57,16617236399593237087901235419493253126),(60,864776896872423488),(62,12215058455),(64,16617236416925606785221221818539524102),(66,1032515439619671655611281924127),(67,1425454),(69,103366643605651),(73,37782510941183409924595729),(74,864774697848676383),(75,1139547611231699156),(76,1139544862318485692),(78,36573585126071828809506838),(79,58336869591544538423631903),(80,1139543209426722990),(86,1053945679448522926),(88,131953476305008),(89,1012721392766761445256486707229),(92,9335174031210213441704),(96,132506654679185),(101,309519770017737215563647942678),(102,10470162465),(103,133052987932786),(106,139100436160598),(107,12987016787981905428497),(108,819715611361017887),(110,93698687838172068329078806),(111,29319808829438023770046493),(112,9335147007963584495797),(113,698118417529692182),(117,3579078226246335963158),(118,12765628834200420605963),(123,9335079425928473149594),(124,111829881506892948957519927),(125,4243246592293017018410),(126,139101174415446),(131,60475287265306),(132,544755278406032920444406988938),(133,594245071879327059109264850984),(134,76473450479681262095704096),(135,14020088509750865256508),(136,83569393803297),(144,1288079523287638033),(154,704545),(155,76473561196214090502463666),(159,1139547611097399488),(160,9335110952770098503744),(161,33249039117627998951694361),(165,1062978719977996456),(167,842259452384034902),(168,12080971866),(169,8892393559568301957152),(171,1026923531458642076),(172,873790146729820294),(173,873792345753075846),(174,106664641814674),(175,124804368777350),(177,842259452384034912),(178,14905419600110310195234),(179,873791246241448070),(180,873797843311214726),(184,13087703208),(186,846849518089044367295929557064),(187,1139545408114335830),(188,133605965070504),(190,14352026281799475060742),(194,60475220115478),(197,131948845293658),(199,9335079428127496503464),(200,1035927981128999046),(203,128650310377568),(214,1121528814004240470),(215,9003105604188365086901),(217,9335151513212546416811),(218,76473708765688922161774772),(219,277331515939597768003812868140),(220,10551929459065653248025),(221,100061598179351),(225,98967321968656),(226,139104932995265),(227,128655344124075),(228,128654538793098),(229,128655344099466),(230,1053944579064422538),(231,130873119857255742324334617),(232,1414190210337841178),(234,1139547611231649980),(237,2398324453952576544793),(238,8966171565502290649262),(240,11438080337614830231590),(241,1139535513248047272),(242,5132053817308646780873864773288001),(243,851283145185796182),(245,83572548182049),(253,8486186877131357364311),(255,9298275989428407902297),(258,157240364056608),(259,15571148995),(260,8634112101693727834144),(261,238054468698144),(262,9335110952774796640342),(270,12987070831177367224352),(274,16175136817),(275,1134990677303369817),(278,73449401725068867697033244),(280,1896147946086277208),(282,1053942929326727198),(283,851283145185796126),(284,11289920815357093109778),(294,950361788171845811),(295,66528037625944),(296,1089971177462849682),(298,1139543209359564969),(307,133605830926517),(313,1139543762806792361),(319,134705476690088),(338,4612208496463812714556),(341,1441187618040840209),(344,136900473200670),(346,463906499773980704),(347,1253521),(349,1932092074401251350),(351,522480786076221490),(360,284753715345052498618726211606),(363,1094477526070509703),(364,9298194897145512566875),(366,1135009369000501275),(367,9335137998015013806255),(370,12550840347),(371,4243246583495850123290),(383,125356406538407),(386,837755296490446875),(392,175933739245600),(404,37783396492985339442855968),(405,14794739153262386675778),(408,138555110088899),(411,100065758928919),(418,1468229558448218118),(419,274848985256255492614573514774),(421,33249297426078882108661782),(425,4612194960923368480800),(427,1094503917571219657),(429,4612208498113952702556),(432,8486322025807343861928),(433,10551947467966604615705),(434,127558852468871),(437,16980476085),(440,139104597278901),(441,111829881547431942942285874),(443,1094506666081501295),(444,563003285641371677),(451,1139541009530478688),(458,139104932823221),(459,6752197464743073595478),(460,106115153797167),(461,12470512453668838203410),(462,1693481561116909655),(463,14228807835),(464,16242073746),(465,1139544860908757149),(466,1080947480969617497),(468,8154420235271450837128),(471,62126769430560),(477,133605831123122),(481,107295856132375647535620130),(483,73449401725068867697614982),(485,886398317425758371105326424087),(493,10552357314777906937887),(498,125356406628520),(501,2271889873848535090615370587144226),(506,128653061865561),(507,34759975017706602023346201),(510,16644776088),(511,100067639099446),(526,837753100084912186),(527,123314123386407213708361757),(529,623976789983344719590249119776),(530,702645111263797276),(531,136904701239465),(532,1396215950243979302),(536,1932177287492075542),(538,1099011915513651410),(539,12987016787981636993041),(542,8966176081197418266670),(543,1540364119575298115),(549,1139543212647915689),(550,9335147005214604058805),(551,194621209395299),(554,16242229475),(555,16242262243),(556,73145620441881707230756896),(567,702640713217318928),(575,136355548889177),(586,819738702447378463),(587,1080963428250927248),(588,309521584070648515997811310680),(590,130304208887976),(592,129207784341672),(593,6862873421734660751393),(597,1135039063197065312),(598,8965991420966903079050),(599,96722736412686121257410592),(602,1032479775976032704315389599826),(603,1117020816129196200),(604,1117024664621220008),(606,139104396075057),(608,8892384588107202551977),(609,119309226336310),(612,2398288416358994722833),(613,37782510941183410327388192),(615,86441406101644783734988825),(617,16376553667),(621,129758144192651),(625,495452587550957610),(627,1080949682677350433),(628,9150454359204419666040),(634,138554371817676),(635,138554573168844),(642,14352071353534306369582),(644,157240564908063),(650,8670811988390934077609),(651,9335174029561348718773),(653,7158178974346951868550),(654,4464621025927824416800),(664,13651113095330339184727),(666,102262702284858),(668,1089999768120082543),(669,1135035764393869423),(670,16644243545),(671,1666430276136091730),(675,12618117929806504124441),(679,8966171565502290632878),(680,128658296397910),(681,1058449279075868826),(682,29319661151887798518988831),(685,297140974714950986839901093940),(686,13724936101522781667380),(687,58033051572519961340067869),(689,1080990366487085167),(694,869297544165040273),(698,9335137998015147966632),(699,138546787590233),(700,495454789460115498),(701,1135041812513849524),(702,1135043461982617780),(704,15503532198),(705,1053968769125048378),(710,128658296397914),(721,702614320642777113),(723,8597218666330316988586),(728,15503999015),(729,3473518),(730,14351864145614343323654),(732,8928926776787827171359),(733,10552375365458353979423),(734,2312442300355490579888528234397714),(735,9335151513209392234664),(736,15089733908562725388294),(737,15089887040847405711394),(738,846779545692635291),(739,12080971872),(740,3514655),(742,6715317452202982998039),(743,123617277192009961460531234),(744,1139547611097555175),(747,3350805),(748,132506990280873),(749,1080990366889271354),(751,3449113),(752,3514649),(753,3547417),(754,138544975421470),(755,1396163716932059167),(758,136351522816089),(759,1094503917571219669),(760,136351924822074),(761,133605830836370),(762,14794739135668052885538),(763,1116958684795871261),(764,238046415151126),(765,14905473675745592918062),(766,12618090910408166268950),(769,4612208498113952702524),(770,72846451628423431887216815),(771,6863008500583537827867),(772,6936818041062578905222),(773,56628540211247),(775,3186995),(777,14942313105852063088706),(778,12618090910408166268998),(779,1523798),(780,846779546028146839),(783,3547447),(784,131957100691567),(785,3416379),(786,13651113095329869389874),(788,309521584070553912365539541018),(789,136905372278929),(790,105563317608481),(794,8855473063568490938479),(796,3547457),(797,37783211944481459865616416),(799,3539054),(800,14647165200672710262850),(801,3187015),(802,37783211917454912755327005),(803,15052993570294320398402),(804,284755528844466903997535723542),(805,58639839069354975732777094),(806,3318087),(807,156547503123621811077211596800598703620128),(808,8670811988390866796691),(809,1139547609687883957),(810,247725469443809305),(811,626456299680560257235109888134),(812,7084207325725359611937),(813,3187027),(814,1053968769527701568),(815,8634112134683976319087),(816,1135007722686849148),(818,66527836307544),(819,3514711),(821,3383643),(822,1292583126337929242),(824,3514715),(827,154483531440150),(832,1139544311153000629),(833,1139544312226742453),(835,3285347),(836,80273610948638),(837,1035908187906162790),(838,1089951383434608754),(839,1085468127255675049),(840,1135043453593067613),(841,76472675203013761460346912),(842,58639839069354977142194310),(843,139102986346675),(845,111829918476953286232129607),(846,128658296397854),(847,1020159311048953521966351392800),(848,3416427),(850,6973711533059362496566),(851,133605830647955),(852,1099011915513651378),(853,8412692694742863511746),(854,1080944184179867760),(855,702641815480746012),(856,125906967076897),(857,1116972981198831736),(858,1053922586415644778),(860,3481969),(861,15705358563),(862,70729060353993773749002378),(863,1974501),(864,3416435),(865,3449203),(874,132506721984687),(875,3579060201952221806617),(878,86441553801713006451875865),(879,1441187618846146589),(882,128654538793115),(883,4464580488031405129753),(884,133603750527158),(887,57128644878783260614418486),(888,563013732478582876),(889,12765561280206010277919),(891,563010433809350716),(892,27808651527885493341773846),(894,10201727009),(896,960738188240665840963843014688),(897,12885639201),(898,85767947296801),(907,8966144543904526303386),(910,878307482668359705),(911,9187573055923462799541),(914,1085473625216385169),(918,684627416971264024),(937,206716307021912),(938,3394610782210772688922),(939,136902151045216),(944,4464634531228745654297),(948,710651029405472784137509625887),(955,15235293337),(957,231455318671448),(958,2029313002488157388822),(975,869298093920813089),(976,1058448728716075162),(978,819735405792378934),(980,837749804301860922),(982,864771402066083904),(984,86441553801710807428620317),(985,309514329630174509497061736479),(986,131948845154351),(988,12080971862),(990,80273610948698),(992,80273610948704),(993,1012721393541574235948188950538),(994,64080595611984007657504902),(997,58639802126322834567553158),(999,73449401725068868234485894),(1000,14564352151),(1002,134156727894228),(1003,1022419930287661190),(1005,138550546071676),(1007,15533198965825870381078),(1010,37783396470472290852929561),(1012,136902083813440),(1013,7158178969948368552070),(1016,4464548965583463874585),(1017,100059920646177),(1018,1441220604597805088),(1020,117269494144196338226946082),(1021,1950106471098482719),(1040,1094478076094898315),(1071,102264782405655),(1072,122407096840658888262115334),(1073,60477501997088),(1077,15839289450),(1085,1134987379708313724),(1123,8412557571358597644438),(1124,846779546028187787),(1139,131956831797359),(1140,3383583),(1141,2629919),(1143,10551947470165694996502),(1144,86447346525242053827764246),(1145,8412557571358933205142),(1146,157784281055264),(1148,3449209),(1152,837722313356206107),(1153,106390084339080283384422432),(1154,133606435258599),(1155,284755528881373903497283764246),(1156,4464634536726975152160),(1157,4464634536726706651168),(1158,8929309605296813834354),(1159,2892063),(1160,194065950040086),(1161,3383406),(1162,3088695),(1163,495449291499372576),(1164,66528239009880),(1165,4612181467718820167712),(1166,495449291499438112),(1167,495449291230937120),(1168,3481959),(1169,495452590436827174),(1171,9150666051479402201288),(1172,34759864332735813171732502),(1173,1292580927314640918),(1174,3547423),(1175,1121521664494272687),(1176,1441214007527989280),(1177,1080949679992873053),(1178,3506286),(1179,2351214),(1180,33247194222517308220497942),(1181,86441553801713007995387935),(1182,708131022280062442320593084447),(1183,11806618818198368641056),(1185,886420383052296136777274245190),(1187,12987016787981636935697),(1188,9335174030658108874934),(1189,1288079525166710815),(1190,10551974509357860085791),(1191,8412557571359268733078),(1193,8965991420966902775942),(1194,1441220604597854256),(1195,138555110105300),(1196,75264192533143952200892568),(1197,1288082823433150489),(1198,29319698112935437839630353),(1199,1085494519024451751),(1200,1589818500908843039),(1201,247725469443809302),(1202,139104396075240),(1203,1044962122311065775),(1204,1139547611231568050),(1205,139104396075234),(1206,176473763995670),(1207,2398346971950310744086),(1208,4612208486566060326944),(1209,3121505),(1210,1139513522008596634),(1211,80273610948694),(1212,10201784459),(1213,3514721),(1214,2892097),(1215,1441187618846318624),(1216,3449143),(1217,1089939836951601245),(1218,1896143544348581975),(1219,3121473),(1220,1950158704410550310),(1221,29319845736440270149992480),(1222,122105197422654854925770786),(1223,133053860225138),(1224,707150362641645626),(1225,1099011913835569335),(1226,1089971726413144178),(1227,3440750),(1228,3481903),(1229,3383607),(1230,12987052816778924392473),(1231,279803768687320857308079317017),(1233,4058693556219932827670),(1234,8929039345886650114135),(1235,1089970623277113431),(1236,16980418780),(1237,3449175),(1238,2810143),(1239,26599578080260235488083990),(1240,3383639),(1241,3088727),(1242,3209981194294905790490),(1244,1040432131183337622),(1245,136345415245854),(1246,136351656386614),(1247,2892119),(1248,3416445),(1249,7121294490094010843182),(1250,106115422691452),(1251,14315123807345938333762),(1252,8892393559566422908960),(1253,16980418748),(1254,136905372786914),(1255,13282155690358707970088),(1256,133606032556210),(1257,16309330098),(1258,1139516821147631770),(1259,103366643826827),(1260,12765709902292852555850),(1261,6899852479376994861102),(1262,103370241644737440403423254),(1263,129758144192687),(1264,1445703312832987167),(1266,37783396492986990186405910),(1267,3416411),(1268,2842967),(1269,1094503917571162290),(1272,1121524407836917846),(1273,139104395829424),(1274,1544785255830536266),(1275,132506654728361),(1276,3247018808625517027353),(1277,2809966),(1278,131956831969391),(1279,131957099716638),(1280,127558852468911),(1281,1589819052812451862),(1282,8929061886975671803965),(1283,96217066422302),(1284,15503745190),(1285,13872514559911175839769),(1286,102816485294234),(1287,1053905541636317214),(1288,9002812801486598889555),(1289,1053905541636317280),(1290,85768349671451),(1291,15369650290),(1292,128658431565990),(1293,15827824379233628250182),(1294,139104395132958),(1295,27716837423),(1296,60475287265302),(1297,132505715417264),(1298,131957100232815),(1299,1094478076094660755),(1300,128654538301536),(1301,16912711773),(1302,1085494518286459016),(1303,9187577552375257735339),(1304,86444911419898189041623068),(1305,3383667),(1306,16174678185),(1307,105564995960976),(1308,1089974476467519658),(1309,8855274888140710928435),(1311,136905372786883),(1312,103911231332384),(1313,12550840474),(1314,7084369463005371957271),(1315,226503757889568),(1316,463043377573694097418489167903),(1317,851216065848664086),(1318,1026923531659845782),(1319,1693419988130209817),(1320,1135043453391888414),(1321,12987070831177367224400),(1322,175934544551968),(1324,6272586602632224104499),(1325,129207784136843),(1326,1105966),(1327,194071923327064),(1328,1139543212648317098),(1329,139102985822269),(1330,1139544862318485724),(1331,13651108582383788974135),(1332,1139541005302095902),(1333,1044962122311065646),(1334,139104060407989),(1335,11585073225236054728730),(1336,3357676757270472687647),(1337,869298644482064470),(1338,125356406562984),(1341,495446542653210650),(1343,206723823378520),(1345,1139544860908855483),(1350,133605831155925),(1351,3449191),(1352,9150670557827942875336),(1354,1693419988130127897),(1355,102815746965555),(1356,495443791457812511),(1357,106115020226720),(1358,74960522106096258303393944),(1359,9298280542513307254996),(1360,1094477526070509718),(1361,1094477526070542490),(1362,139104060383445),(1363,1035875196986581031),(1365,869297544366366874),(1367,136905573990569),(1368,1044962122311000233),(1370,10551929440923711389721),(1371,1094498968359362743),(1372,27808651491856696322809878),(1374,563016481593213016),(1375,1585388571379564576),(1376,4612181467718820184138),(1377,1441220604597633053),(1380,136905372786864),(1381,29319698144468883111936022),(1382,2028466291749516060052333485178886),(1384,16174096433),(1385,113650834045416353091297312),(1386,134702725243050),(1387,1292586425275514912),(1388,10551803340134145040406),(1390,12765709902292852490266),(1391,29319845736440270149648410),(1392,136901278507038),(1393,27506309415048039130251290),(1395,29319845736440266794197021),(1396,3407982),(1397,1094478076094881962),(1398,2029367045683685834774),(1400,1121530463808970968),(1402,29319698112917294823981078),(1403,60476830924822),(1404,188568391901206),(1405,3247018815222586794006),(1406,4612181467718820233248),(1408,26599578080272879938953242),(1409,4058720595963397283865),(1411,1085494518957400233),(1412,10551929453568162258970),(1413,495443791457959967),(1414,4058693556221140877343),(1415,102816283967515),(1416,136904701657257),(1418,2515308503280075497729613917339700),(1419,544997684701618264),(1421,9335137998014611202235),(1423,495413553277386774),(1424,495431696293036049),(1426,60477502095392),(1427,272376128488520100196657659935),(1429,11677851751),(1433,1139544860908806301),(1434,12618009843415447429145),(1437,13318999627365622546498),(1438,4464503924087350042641),(1439,103674724075314193145274400),(1442,10589516532345838510112),(1443,4058558448232655183894),(1445,103375185313602399407587400),(1447,1139543212648267957),(1449,103366642786331),(1452,1121529913046163637),(1453,1040428282691272873),(1454,9335079443521531822237),(1455,133606769811486),(1456,1441205211435073561),(1457,1121529914053189863),(1458,103366643761299),(1459,1103484725190959258),(1460,1558361475721682970),(1461,1085473625686147217),(1462,136905372786854),(1463,106115087147062),(1464,1288079523354763293),(1465,132506721984657),(1466,623996742166823858302160109778),(1467,1139544311555596466),(1469,2515266406971510306941989988876316),(1471,11745247262),(1473,37783211944482009621430304),(1474,36573585126071831024336928),(1476,8929066404873044705419),(1478,76473450479740094625972418),(1479,170436315242518),(1480,11677851755),(1481,1058449279075721355),(1482,1441255788969852960),(1483,4612181450124486377504),(1489,27808651527870649867649046),(1490,37782916796576829731733536),(1491,1139544862318362829),(1492,8929061901822569136274),(1493,132506923581645),(1495,9187505488733100589209),(1496,8523413642095958089750),(1498,1441220604597854240),(1500,1139547609687875765),(1501,8929070911221921120426),(1502,3579060207452397232153),(1503,522480786076352594),(1504,842273746773524627),(1505,842273747780214938),(1506,1135012671898673308),(1509,873796744135131270),(1511,62679277158430),(1514,1094478076094898330),(1515,1121529911972421813),(1516,16711360542),(1518,15237406969485557424159),(1519,1040455770951762054),(1521,1896078671618916402),(1522,1058470169729679498),(1523,127008157278374),(1525,111829918476942290041921591),(1527,1288077325875019807),(1528,495422350444281894),(1529,1396179110363324454),(1530,1099011912359174291),(1533,15975290227836303171606),(1534,517249969341432039186687935647780430217282),(1538,1878064273109434418),(1539,1121523315976298665),(1540,16644776141),(1541,132506655146185),(1542,1035927976296177703),(1544,1121528813870399654),(1547,136905574211810),(1549,12617969311018801094687),(1550,702630267789516861),(1551,12886081569),(1552,7084342434813826048031),(1553,391843407506702367),(1554,8929021365024385925136),(1556,102266662355002),(1557,1026919682899566760),(1558,12080971806),(1561,7158183480145401471146),(1562,1116946039942357079),(1564,105565197238336),(1565,1135043461848514738),(1566,133606435250342),(1567,1094503917638443174),(1568,12550840490),(1570,11745444009),(1571,14832787602),(1573,6715317457704702402614),(1574,1139543212648366256),(1575,127008761045127),(1576,9297978721614351261750),(1577,16980418716),(1579,8486321992267675230262),(1581,76473561182700542774075563),(1582,129207784399023),(1584,129205167055017),(1586,1139544862251368636),(1587,299615645720236278105166258193),(1590,9799082014),(1591,128655344132265),(1594,1139547610761617589),(1595,16712081577),(1596,12987052816778924843040),(1597,139104060145757),(1598,495449289687171097),(1599,9150404799260976144438),(1600,74959009283906837427200087),(1601,10201538649),(1602,1053925882802675799),(1604,684613670324084766),(1605,1089954680358510679),(1608,136902151045150),(1609,16711688222),(1610,129208119345182),(1612,136905372336297),(1614,126455918166118),(1615,16711983256),(1618,76473598022154291630325941),(1619,14564303000),(1621,9298276039463032750258),(1622,73146875099735434166681735),(1623,4612208486566060097565),(1627,8412584592956764577960),(1629,106115154427950),(1631,16175112368),(1632,8965982411568625025088),(1633,127005875363945),(1634,96217066455070),(1635,134156727894237),(1638,136351522816120),(1639,1540294300922478614),(1640,1540364119910842390),(1641,1134973634403524694),(1643,9150670528137773056152),(1644,10201784466),(1645,96218073235608),(1646,68915893012529460567990440),(1649,8892389116999019921579),(1650,139104396075184),(1652,9298276039463032807607),(1653,1135043461781430389),(1654,9298276038910189830261),(1655,15235186856),(1656,1026923531660058792),(1658,9298249016208954138736),(1659,1089956880120168541),(1660,9150404784419448447030),(1662,103367400738063698075312153),(1663,8670843516337842946223),(1666,1094478076094898346),(1667,869298093987963025),(1668,18777373889419200718953653516160606242),(1671,76473708779200820958544060),(1672,8929278100993700389035),(1675,132506654736553),(1676,132506654875817),(1677,1396179110363324438),(1678,124807120543914),(1681,16711966903),(1682,1139513522210095258),(1683,98967322034200),(1684,128654941421674),(1685,1139514622124294240),(1688,128658296397871),(1689,85765866643483),(1690,1288115259294613535),(1693,1396163716931960863),(1696,1441187618913247257),(1698,10588994098295986184221),(1699,238046348001302),(1703,16711983320),(1704,869298093920878737),(1708,127008761110703),(1710,846779546430816403),(1725,9187573052624927580329),(1729,1085466478122491990),(1731,495445990749503519),(1735,12953264214),(1740,869298093920854161),(1741,309514329630138465305336471574),(1742,56221765722366878559764511),(1745,9335137998015349260457),(1748,153824247165813226898073070772647151149090),(1749,56221765722369079529177119),(1758,837770148085702714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076534 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7dc13a8d17154d 0x8ac31f88630c3e 0x4d40f283b90a8a 0x13ac44385010b5a) (w 0x22320f2c7e70b56 0x1fc439d425398ee 0xb34207887f0006 0x299450f8886854f)) (q (w 0xc2431787e7054e 0x222401e81e5059a 0x20ec09a88050096 0x12c444825301fa) (w 0x5de06a87b902ee 0x83469286e50589 0x5dc0b5824105e2 0x35407e8023007a))) (q (q (w 0x3f61dc839e81ab 0x4d425482b51109 0x5de41d804b1112 0x8e422786870c21) (w 0x9d413c848100f6 0x1aa444341e582f6 0x244c2818501110a 0x11445e28542841b)) (q (w 0x221c4898503110a 0x4d4561862f143e 0x79c3b1883b111e 0x8c06a803d02ee) (w 0x15640f24177859a 0x23e44c08a8f0b0a 0xabc40289970a06 0x354447803d0a5a)))) (q (q (q (w 0x8c258888d0922 0x222425488850a06 0x6a453942538096 0x150a0bbc02302ee) (w 0x169c0df82c10d76 0xabc4e18a730952 0x21c0258889007a 0x2c92153c02302ee)) (q (w 0x222409a84a90aa2 0xad625d883b0096 0x36c2d084bf0815 0x270443e8a2b0f12) (w 0x18bc318866b1226 0xc2415cc763111e 0x35409a82b503ce 0xa9c41d8023059a))) (q (q (w 0xd8429189de856b 0x221c0df804b1112 0x8c0bb8087056a 0x1144133830086eb) (w 0x35401e81e706ea 0xad444382a70046 0x8540d181f484cf 0xad444381bf04ce)) (q (w 0x22240118177010e 0x157c3b141778096 0x12a44468a7303ce 0x2224011888513e2) (w 0x124406a888f0096 0x12da0f3c1770a96 0x3542be833504a6 0x79c235817704de))))) (q (q (q (q (w 0x9bc0258889035a 0x131427141ad82ee 0x1b84490859d0902 0x6b42818a1f0b66) (w 0x354447880502f6 0x5dc2a582cd0922 0x12c465541ad83ce 0x6fc16087b90d76)) (q (w 0x6b40438d830b4e 0x12c44480d5007a 0x11ac0bb826f0046 0x14f42c5417783ce) (w 0x34c08a85eb11f2 0x363c03e82a91486 0x124401181350f12 0x83431741ad911a))) (q (q (w 0x4d415b87110556 0x1c420f3c83b007a 0x1b6c31c82b70556 0x20ec24881350b0a) (w 0x195403f8238841b 0x183c51081df0efa 0x25b43fa830d0ff2 0x4d43db8881066e)) (q (w 0xf429682af100a 0x20ec01180d5111e 0x1ee203fc7890e76 0x8342a581e70482) (w 0x2234011803d00fe 0x18bc561822c80ff 0x34c3c4811711d2 0x20ec03f80870e2e)))) (q (q (q (w 0x220c09a8853035a 0x8c06a888f007a 0x1c0203fc1a902ee 0x8e434c860f0c72) (w 0x9d403d850303ca 0x1ee203dc17b04f2 0xf0c22741ad84ae 0x24843178481061a)) (q (w 0x6b403d861b1336 0xabc09a87b71102 0x27c425d817b0a06 0x14b4248807f0962) (w 0x20140258889007a 0x15943dc407b8046 0x1a6414f8988835b 0x1ec223883b0902))) (q (q (w 0x124401e81ad182e 0x5ec28188890962 0x12c03f89f1100a 0xf40f0880480f7) (w 0x1aec31f861f0b1e 0x2014281817b00f6 0x1fc4f88889094a 0x1aec5ac407b8096)) (q (w 0x1ec0438cff0f72 0x214c03f84b1094a 0x8c01e804b1112 0x6fc35d407f82ee) (w 0x9045ac81ad858a 0x182c3f341e19b06 0x201425289f103c2 0x7dc0bb8023007a)))))) (q (q (q (q (q (w 0x786025888900fe 0x21fc43e84150811 0x152c33585450712 0x20ec18681530c5e) (w 0x1c5c10c824101a6 0x223403d80871b06 0x7dc0d3852303c2 0x220c09a817700fe)) (q (w 0x222406a888f007a 0x123203dc0230096 0x90403d82c503da 0xf402588891b06) (w 0xae4185407f8046 0x221c03f82cd05de 0xf409a804908a2 0x360c01181f701aa))) (q (q (w 0x12c44482191076 0x22241358d8280ff 0x6fc10440d58096 0x20ec03f80d5058a) (w 0x4d46c182190482 0x8c01e804b1112 0x4d4431407f83ee 0x1fc3f3850103ee)) (q (w 0x29cc2a787b881ab 0x221c06a883b043e 0x8c01e804b1112 0x2414442402380fe) (w 0x182c011807b007a 0x20140fb807f0fce 0x12c29588888047 0x30aa011c02300f6)))) (q (q (q (w 0x24fc41e403d85de 0xf641ef86468097 0x18bc3688ad280f7 0x3562fe880680ff) (w 0xf8c22289bf0bf9 0x5de5a7881882a7 0xf3a0f0c2d50ded 0xe0c4e341e5959a)) (q (w 0x48c36f41e786fa 0x82613e82c483db 0x2462106c8bb1499 0x2374444822d87d2) (w 0x188463285170a96 0x8340df8a750e92 0x6240bf88bb0412 0x82417880b08413))) (q (q (w 0x9ac058420982fe 0x21bc34a420d82fe 0x1ab2129c20d030e 0x32ba078c0ef01e2) (w 0x21245fa88dd19ea 0xa0c136828709ce 0x106c3b888df050a 0x2c44eb86ad1136)) (q (w 0x237c0bf88bb19e2 0x3c43b8820d0412 0x1ab20bfc18704a6 0x61e032824500ce) (w 0x826142828f0161 0x5fe0bf81870501 0x28c0148a4b0c11 0x21243a487970252))))) (q (q (q (q (w 0x824058817f0512 0x82430c817e830f 0x20f20bfc18704d6 0x13e449a41878e0a) (w 0xf4c0dd878a8413 0x27fc431420d8c2a 0x61c02542538f06 0x3a4417404b9046)) (q (w 0x25441f41879136 0x99e6a28362812b 0x222a137cb8d027d 0x70426e427587c2) (w 0x87e10f80ce854f 0x33a15ac0a51345 0xae618a81a504da 0x2eea160c44b19c9))) (q (q (w 0xe5a1bac5ad15aa 0xa140a8438f817a 0x26c459a4397851e 0x51e0a3806c873f) (w 0xf0e05b892b17dd 0x197c27f84eb10d5 0x1d121f7c68b13fa 0xfc63c988a70256)) (q (w 0x1e3404ac1290129 0x229a205c62d0e7e 0x261c087441b9426 0x277441d410f8616) (w 0x22c2227c84b0897 0xe944554453844e 0x11b62f2878c874b 0x229223ccc1d107d)))) (q (q (q (w 0xa4c64f44818d62 0x272c14483e48907 0x1362242c23b05da 0x12ce45b849f837e) (w 0x1b4451985330892 0xfcc45a8cbb0b0e 0x1194233848b0732 0x171c6668ced1a4e)) (q (w 0xa241f280cf19de 0x91c115827d0516 0x8ee14684850476 0x22ea13ec219197d) (w 0x259c45a827d049e 0x1d0c1cc83f31976 0x118c23288c3114a 0xb1213ec28b051a))) (q (q (w 0xa0c65b8a75061e 0xe6465d44858512 0xe6614482830b8e 0x8ee11d827d090a) (w 0x14f43cf854b1211 0x16ac2d7840f0516 0x314c1878c2a84fb 0x9f417c82f70512)) (q (w 0x349c31a8c6684fb 0x56424780b10386 0x7dc10c82170516 0x30ac009817119de) (w 0x119c141800d002e 0x56613e828909be 0x70e14482831999 0x4ac616415982b2))))))) (q (q (q (q (q (q (w 0x9f41458d2684fb 0x30b213ec2890506 0x1104342892d1296 0x10541458d2707e6) (w 0xa0c1448c290fb6 0x21c0ac81c304fa 0x13fc6c341598476 0xa2414185c68387)) (q (w 0xe4420a86f88477 0xa340ac815084fb 0x8ec141828903b2 0x1c9437e41598732) (w 0x290c53a423b823a 0x2ac1e942838342 0x2c82145c3e30513 0xac16b428d8a06))) (q (q (w 0xa0c67789d08057 0x9ac0d082471546 0x57c1908ab685af 0x3414045830f82b6) (w 0xa0416b8bd48117 0x208404542d7848e 0xe666a386688117 0x1502242c38917b9)) (q (w 0x71409f448b8ac2 0x2560618094896f 0xfba08fc11f099d 0x140c1a543ef801e) (w 0x4600886bc8697 0x15d2262c6bf1521 0x11741f542c18582 0x9be0e2826e87d7)))) (q (q (q (w 0x2020a1c12b0285 0x541f74081863a 0x133e6a78a2e87df 0xd6a26cc4f90c05) (w 0x4ac4cf435b89f2 0xa6c14a800c89c7 0x13b659f83d089cf 0x13ce0bd84930dcd)) (q (w 0x242209bc2ed026d 0x6842c0451187c2 0x14ce1788cee8a2f 0x153e3c18b850f19) (w 0x1622acc5330b59 0x65612c81d3032a 0x63a12cc2f70d01 0x17d20c7c2ed1396))) (q (q (w 0x42217bc1fd0fea 0x168c39f4109829a 0x26743cd414d80ae 0x1a5c1f2455f8f1a) (w 0x15d652f821c8acf 0x160616a87691299 0x1e343ce87e50f35 0x1d3a2c2c7290f16)) (q (w 0x163e45888e5149e 0x20922cbc2f3078d 0x2244404873f056a 0x34d42dd459d8f1a) (w 0x169e0528b1e8b47 0x15f22dbc8090e7e 0xfcc34945bb877e 0x1e5c10786fe8b97))))) (q (q (q (q (w 0x45a2ffc7830beb 0x69428a460195ae 0x1a3c26a85d88a2b 0x69c29245d9842a) (w 0x15a447246038a52 0x34c5b446098aca 0x9ac5fa80508c17 0xe8a028c24104da)) (q (w 0x1fc46f43a38ad2 0x184614a86fc8c1b 0x213a0f8c1f112bd 0x1866207841514ca) (w 0x115429b822b1371 0x2112316c52d088e 0x238a318c84909f6 0x2dc3c9463d99ee))) (q (q (w 0xa6c60f4679901e 0x1a1e10a8c988d03 0x1a5c26986ab0a89 0xeec3e246978ad2) (w 0x34677801702e2 0xeee34b801307ca 0x1d82340c6810df9 0x13e441646978722)) (q (w 0xc344234699905e 0x17162e282c88d47 0x151a182cd330609 0x158455746a9935a) (w 0x46c09185cc8d57 0xfa403f411b8b46 0x29bc5318bea80ff 0x212a2d1c6c10c46)))) (q (q (q (w 0x181c40345cd9a82 0x227c54a873c8c0f 0x8ac58546bd90fa 0x1e1c55b85490f4a) (w 0xc8400a801910a6 0x28c2364c323001e 0xdcc46546cf96e2 0x222446d889b11a6)) (q (w 0xb9c5a982be8dc7 0x190c2e946e58722 0x96c018809b068a 0x177c06280c70756) (w 0x46459e85eb0106 0x177c063403187d2 0x46401885eb0042 0x861f480a50caa))) (q (q (w 0x291a018c26d06e1 0x96e169808391d2 0xdc60df832309b9 0x9ac05c43ab895e) (w 0x1bae0ea86ab1a9e 0x247a376cc571021 0x103c06b46f587c2 0x1bde496895a81af)) (q (w 0x1b6c222850f0b15 0x21343ff86f70d0a 0x50442747018e6a 0x18fc10e858b0e02) (w 0xfcc37b86850db6 0x1cd43ff8095109a 0xd440394095907a 0x5060128a5c80e7)))))) (q (q (q (q (q (w 0x2baa37bc9530f41 0xd5c19f42e985d2 0x5640a043578bde 0x10320a0c1590f5a) (w 0x56401245ef81d2 0x1e540dc87468e03 0x14c44404705910e 0x118422d8893117a)) (q (w 0x1c261f083ce88b7 0x1e52392c159183d 0x1d863c9878b06e6 0x10c649a891f0861) (w 0x1bfc37d81430e29 0x2c8437dc7110e26 0xa040d48cf08dff 0xd94014828188ca))) (q (q (w 0xa1c006418d831a 0x1d121b2c4830522 0x2214466879307ee 0x140c37f4483912e) (w 0xd94015853d0906 0x19c0438003031a 0x2400581410e4a 0x1d3467e879a8013)) (q (w 0x50644688e1113e 0x22c2004c0610011 0x63641288ab06a6 0x1e5a1a9c66707a1) (w 0x23ac47744838286 0x2c65646ff976a 0x1e7416e8ab48e23 0x10dc42442dd8e9e)))) (q (q (q (w 0xb5a392c83f0e16 0x2adc2f98091011a 0x14640f04769848e 0x1d420f0cb97122e) (w 0x13ec59245199612 0x24641d6859a8edb 0xc1c2e786470aae 0x126c48986e10c5e)) (q (w 0xc1e48986b70a3e 0x19a44d886390d3d 0x126e05e8710875b 0x147e28685131749) (w 0x2ed234fc3911251 0x33bc60846b792fa 0x7ec453471185fe 0x1e961f1898a83f7))) (q (q (w 0x30aa189c31319b9 0x14ac0d48cbf052a 0x1cb44ce86b28f6f 0x19ec03380ef02c6) (w 0x3bc662850911d2 0x105403389da8f8b 0xb1446480ef0f8a 0xaa413281d91556)) (q (w 0xbac0d481590f6e 0xfcc2ba42a98a56 0x1edc15481488aeb 0xaa665f892f023a) (w 0x32fc54d81a91855 0x1edc03182a88f6f 0x1b9c45742a98a56 0x233a3e2c8090e7e))))) (q (q (q (q (w 0x1f2627f81f50312 0x19523e6c0650d65 0x2a723f2c74b0b72 0x33c14e87e505d6) (w 0x19523f2c159102a 0x263c3a587e5023a 0x8ac0ac8815047e 0x99412847e58f32)) (q (w 0x222a128c1590fca 0x29451047e5816e 0x13f43a58159102a 0x1fdc46d80030f32) (w 0x1d2c09588ac8fcf 0x1f9e00187e70f32 0x18f417682b91505 0xbac683463d881e))) (q (q (w 0x56440a83630ee6 0xd8e31f892d113a 0x22b2019c2eb0065 0x129447188e10aea) (w 0x140c46a88cd09d6 0xcc2dc83630a02 0x88c29484910f32 0xce44e874b16e6)) (q (w 0x1fdc00187e70292 0x16e6645888a86c7 0x3fc58d88e3043a 0x23a446a867b1556) (w 0x294510895b0a02 0x4741b18799115a 0x22743a58159102a 0x1fdc12880030fce)))) (q (q (q (w 0x24b4284879886c7 0xfcc22086851556 0xc5410f829711c2 0xc3f3874b05d6) (w 0x87e456836304a2 0x205405285b901d5 0x22b444e874b02b2 0xc10f87730f32)) (q (w 0xbac15c8b32843f 0x103c20a863d11c6 0xd8c44e88ad043e 0x1fdc01988ad03d6) (w 0x18fa019c7e70006 0x33a0f5c8d50a02 0x23340a28a9b0952 0x140c3b9822316e6))) (q (q (w 0x138c0a1804311b6 0xc3a5888b1916 0x22b40ac88150fee 0x24320a2c89d0f32) (w 0x1b5c04980430042 0xc3a5888b1916 0x140c0748159102a 0x4bc6c384fd11b6)) (q (w 0x227445681450e42 0x1fdc3cc80331062 0x24e31580ce8067 0x293c02c88e104ae) (w 0x2c9447c81f903fa 0x2354280899718fa 0x2ccc2d7854b09d6 0x22f43e982af05e6)))))))) (q (q (q (q (q (q (q (w 0x238c20b8773081e 0x1fdc1d788db082a 0x166019884b027a 0x235428082b50f31) (w 0x1fdc1d788db19ca 0x23520a2c0331096 0x31f40678501169e 0x20c40a281f70442)) (q (w 0x103c20a88e300b2 0x4f43fb83af11b6 0x1e6202cc0331096 0x1104342892d12b6) (w 0x1d2c09e80590b72 0x16644e80331096 0x31c06480710135 0x2b0c1f583550aae))) (q (q (w 0xbdc2ba85870baa 0x2b2447188e10fea 0x1f4c0fb81f919ca 0x141c44e87f7117a) (w 0x1a142f1863908d6 0x4f4220867f11f2 0x18e418680331096 0x212c09e84410d0a)) (q (w 0x2d3c16041458066 0x514207841511c6 0x33a0a2c89d117e 0x23e456988e1050e) (w 0x2c1c2808639132e 0x51422b88d503d6 0xcc425813d0fee 0x23841438092828b)))) (q (q (q (w 0x244c47c862f15a6 0x5144668503132e 0xcc425813d0fee 0x24c1d788da8127) (w 0xcc425813d0fee 0x4f41d787f68127 0x24a0a2c0331096 0x16440a874b0b72)) (q (w 0x24e0a2874a80b3 0x212c390820118f9 0x2b220a2c7f70066 0x2cec4e741eb946e) (w 0x23842c3858b0762 0x23e44bd844103d6 0x16e415586330c6e 0x22f4438837d0706))) (q (q (w 0xcc425874b027a 0x24c46d80590e42 0x7e63fb8503119a 0x7f609e83f312b9) (w 0x80647189830885 0x7e40fe81eb11c1 0x1d2c3fb8503119a 0x16439080331096)) (q (w 0x1d2c0a2809311b6 0xde42ae414580b2 0x184c2eb86cb0136 0xecc03885870c8e) (w 0x110406380c911c2 0xdf41c185b903d6 0xbc0b088bd10e2 0x25ec31985df11f2))))) (q (q (q (q (w 0xa3446682ab0c6e 0x236c0a2813d0e42 0x1fdc3a580590126 0x802017c0331096) (w 0x111447083d7096e 0x18dc4bd802f03fa 0x1c8404988db0556 0x212c3fb813d00b2)) (q (w 0xc456874b0066 0xce1f9851c805f 0xaa202cc30b1095 0x6fc62040718432) (w 0x13e44fb88da8127 0xbc0df88d5019e 0x7dc10c80588193 0x4f61f4828880b3))) (q (q (w 0x240a0a2c1bf15a9 0x1d2c4568a4f07e6 0x212c497898f11c2 0x23e433d82bd05aa) (w 0x17a42f588e90c46 0x1e620b0c02f117e 0x1a1449681eb822e 0x236c1c289830886)) (q (w 0x22b40178219184a 0x5840f541f98606 0x17240f5416183f2 0xb540fcc2bd0c4e) (w 0xba0b0c1611096 0x15cc2d6405980b2 0x129c067833f16ba 0x13429c84f10346)))) (q (q (q (w 0x281467285290a56 0xb340178873117e 0x263c4c084288347 0x1340f581730bd6) (w 0xbc0ac881519ca 0x7aa0d1c1a31096 0x212c186862f11d2 0x7e40d181f70432)) (q (w 0x58447182af005e 0x1e646c3889c8347 0x263c42541eb8346 0x7e609581310e96) (w 0x28820fec28f1329 0x80645681f90fca 0x8040fec1fd1029 0x39c3e1807a8403))) (q (q (w 0x1c841be889d1116 0x41c45e88710fa6 0x245c48e88ad03f2 0x22b449a85c903f2) (w 0x194c2e588e0843f 0xa262dc891c84a3 0x1d2c0fc8251081e 0x94645682cd0402)) (q (w 0x564146c95b1029 0x1724128884b0553 0x8043a588ad126a 0x22b44c1821e84a3) (w 0xa244c188ac843f 0x22b40fc825111c6 0xdbc2ad42518402 0x167c2d0834d07da)))))) (q (q (q (q (q (w 0x21c448b891d08b2 0x22b448986e10e96 0xa2645681f91306 0x94412b820111c6) (w 0x238414b85cc8557 0x18bc018840f08b2 0x7e412882ab1226 0x946100874b115a)) (q (w 0xfcc155c40f0d25 0xad63a588ad08b2 0xad447082910519 0x24d42e482a91096) (w 0x8043a588ad03f2 0xaa2128c251019e 0x8043a588ad126e 0x20540528af6851b))) (q (q (w 0x21cc16386950456 0x25fc14442a9805e 0x17c154883105aa 0xbc489821f0c5e) (w 0x22b40fc810701a6 0x94447182010e96 0x212c520828d1096 0x80645681f9051a)) (q (w 0x3a43b9803d1061 0xf601788bf01b6 0x324033823f0d19 0x33fc16482c70a72) (w 0x87e017806510e6 0xbc0df80c90a71 0x115462e85388193 0xf417780c916b6)))) (q (q (q (w 0x34c100802f043e 0x3a441880db0ee6 0x7f43a5403d913a 0x3442064c0a7016e) (w 0x20c417782c90aa6 0xbc06d80e90ee6 0x12320fec03d01a6 0x7f4067819f034e)) (q (w 0x154a0cfc03d113a 0x3a43b9883105de 0x854067889d01b6 0x233429c84fb11b6) (w 0xbc069803d033e 0x68c418403d8402 0x7e426e81ab037e 0x14e427d88db115a))) (q (q (w 0x80401788cd08aa 0x1df440a419f807a 0x68e06481730312 0x22b40fc888b033e) (w 0x16ba0d3c03d005e 0x18c26a872101ae 0xaf416681a7091e 0x23a447186230cf6)) (q (w 0x45c0b088db0bd2 0x6ac0df883103d6 0x7e40cf803d005e 0x68c0fa40d7915a) (w 0x67c01e802f01ae 0x35e45681f91116 0x2b24295839d11c1 0x205458485eb11f2))))) (q (q (q (q (w 0x123c27c818911b6 0x7e406b845711aa 0x80401788ad1116 0x5d206bc19f007a) (w 0x17ac1a481e71356 0x269408a89af15ea 0x193444e888b0192 0x12ec45685fb0a0a)) (q (w 0x8040ec88bd10e2 0x141c0cf846b007a 0x212c0968215019e 0xbc10d87210432) (w 0x31ec471416181ae 0x8742208523059a 0x18bc33d848900b2 0x3244d2811511d2))) (q (q (w 0x115c456889d1116 0x212c067812d02c2 0x86c10c82150e42 0x35c0cf803d005e) (w 0x19ec4d3843680b3 0x222c064811511d2 0x16446d88ad03f2 0xc346124161807a)) (q (w 0x23a4317802f02c2 0xf444580c9022a 0x35c0fb88ad03f2 0xbc10980ce8193) (w 0x58630088ac805f 0x322c47082a1019d 0x1c841c2816104ea 0x222c0fc80c9005e)))) (q (q (q (w 0x35c02c88db115a 0x9944dc402f807a 0xbe0178798807b 0x166063806b0889) (w 0x1ae58f8b471649 0x3260c4828112cd 0x1312067c3e90d25 0x57206bc33309e2)) (q (w 0x5860ac8839048a 0x2240148a5b0f59 0x5844dc87a11a3a 0x1eb20b0c159037e) (w 0xe620bac15900ca 0x67e41e844f01d2 0x9b4426854507d2 0x20ec39a8c39050e))) (q (q (w 0x5d404680bb0f06 0x5640b0881b188a 0x20fa0bac9b90146 0x68e0ac883b07c6) (w 0x206c0d189eb033d 0x1e0c04680a302c2 0x7043d680bb0e6a 0xa40ac89b902ea)) (q (w 0xe4402041759372 0x123c2238783107a 0x8ac40d84bb0312 0x1f840b0802f02ea) (w 0x5860ac883b02b2 0x30fc0ac81a91981 0x1f840b081750312 0x115c6ac416182b2))))))) (q (q (q (q (q (q (w 0x5d60ac81610fc2 0x58442384f91441 0x28c05d8735024e 0x1943d682491372) (w 0x1f843c1817500ce 0xa44388416182b2 0x330c2c5419f850e 0x21240cf884d07d2)) (q (w 0x4642f588f902c2 0x28c05d8735024e 0x1eb412489b91076 0x210c03380650f06) (w 0x1c2c0ba81590fc2 0x5643f0806302b2 0xf041dc8544824f 0x5d661e802e82c3))) (q (q (w 0x67e2088413138d 0x1cba0d1c1110e7d 0x2dac6a8874909fa 0xa7414b8d26834f) (w 0x216042802e8383 0x335a0f3cd0f18c9 0x24bc0ac813704da 0xbb461982c31396)) (q (w 0x1c8c21b88dc83d7 0x23e429e8a95115e 0x152c474867b0bd6 0x8c67f81eb18ca) (w 0x47408989cb125e 0x1f406982ed062a 0x1e6a0fcc06302b2 0x8c0fc89ff045a)))) (q (q (q (w 0x152c4e5892f02b2 0xbb467f81eb18ca 0x1ca427c818483f3 0x7ac0fc87490e8e) (w 0x1f41768cff01a6 0x12b44ea41eb82b2 0xbb461981bd03d6 0x63c2b4813683d7)) (q (w 0x272c14181a10586 0x27140f541f985da 0x23e42c441eb8b2a 0x2c043be85eb08ea) (w 0x219c2a587870226 0x7e4161848f026e 0x320443b8315023a 0xc84245800f002a))) (q (q (w 0x1ce405580190646 0x8c1768595138a 0x34c0ac81eb1006 0x311417483e48227) (w 0x19543c341f9858a 0x7e408989d50456 0x272c2ca89c50e72 0x200c1768315023a)) (q (w 0x316a089c1eb02b2 0x8440c782e90ad2 0x44e17681130432 0xb145b2837102b9) (w 0x8641768c65037e 0x7ac0f78ad483d7 0x336a0f5c211031e 0x63c521803101fe))))) (q (q (q (q (w 0xbb44e28315146a 0x28e40df81e70b2a 0x44c0f581591292 0x4bc457403185da) (w 0x63a07fc79b0e46 0x2a72089c297053a 0x79e0ac8315092e 0x1e5c3cd84f30f25)) (q (w 0x3720f5c7290efe 0x24e42f581ab1302 0x3760bd85030232 0x225c44d824f113d) (w 0x34c207802f05ce 0x290c4738a83026e 0x2a74050826d04ca 0xc417681590046))) (q (q (w 0x4da0fcc1130a7a 0x1f1209bc5690482 0x303445388ab0926 0x258c0f541fd915e) (w 0x138c403420182b2 0x8044098731043f 0x7f40fc811d0456 0xc404381eb00fa)) (q (w 0x7f60ac80230226 0x7ac0fe80e3058d 0x7e408e82ed00fa 0x44c018808711ce) (w 0x204a071c1590046 0x1f20f5c7490156 0x3743c641fd82b2 0x47417688a71012)))) (q (q (q (w 0xc40ac81f9010e 0x2dcc37d420183fa 0x5ec28186e70922 0x56401180e3010e) (w 0x2840c7422d8062 0x1c6a122cb730352 0xc41228723045a 0x7a2071c0e30226)) (q (w 0x26642f0897b00b2 0x140c13c861b0c3a 0x844fc405982f6 0x3d402c8793119e) (w 0x47407180690292 0x44c29e81f9010e 0x7f401881590046 0x37439440218402))) (q (q (w 0x47417680210e8a 0x7f401881f9010e 0x1dfc0a188068043 0x203c281873100b3) (w 0x8040188023010e 0x2b2010c02102b2 0x103c58d8d190ace 0x19ec21b84411026)) (q (w 0x4ec3bf811911d2 0xc417689cb0e0e 0x1cc40118c7f0042 0x3192034c11302b2) (w 0x2b605681b504d2 0x1f74011821f0efd 0x1a412288130e62 0x1dfa034c1590062)))))) (q (q (q (q (q (w 0x1a440440dd8256 0x1a60ac807d02b2 0x1874394897b0abd 0x103c2d882790efa) (w 0xdac0698a8309aa 0x474521826d1882 0x4dc17680ad031e 0x1a403e8517031e)) (q (w 0x56401881130042 0xc428b818f0142 0x103c5d140ad8042 0x1cfc0558cd081c7) (w 0x29a4173878a8277 0x69c0958386831f 0x7dc0438bf10efa 0x1f40c785b1062a))) (q (q (w 0x21c03480210046 0x79c09b802f0356 0x72426a80d30142 0x3104521804f0062) (w 0x9b4541840f06d6 0x2b40898159153a 0x86018800305da 0x8a027c46904fd)) (q (w 0x1524017406997de 0x2b611989628143 0x1be2089c20710cd 0xd4a09bc5a3081e) (w 0x25a4017418f8712 0x79e3db852a836b 0x7d410884e90589 0x179c13c822b02e6)))) (q (q (q (w 0x56440b85eb1302 0x2374038889e83d3 0x23940df88d70412 0x564011802103d2) (w 0x2d920f4c79b0b92 0x237410c884d172a 0x1724317893509f6 0x7d40fb811711d2)) (q (w 0x1dd409288ae83f3 0x80646188f283fb 0x7e41008c450321 0x21320c8c00b08d6) (w 0x23a40f4862f0612 0x26e440b80b71612 0x2240698191119e 0x22343cd81fd011e))) (q (q (w 0x2260778b65059a 0x9ea047c1190f35 0x7dc0fa8173152e 0x17ac044896f1302) (w 0x19c04786b30f36 0x2134166881700ca 0x1f2446b419189d2 0x25bc510865103ee)) (q (w 0x19c359879b0112 0x13a4426819100ca 0x1f320c8c2c9059a 0x6460c8808900ce) (w 0x7a640b80b71119 0x31140448a0d1999 0x28c46381e88113 0x333417781fd0322))))) (q (q (q (q (w 0xb120c8cc451186 0x21dc044819102ba 0x5760df80898f36 0x239430482f117e9) (w 0x8741ef8bfc8323 0x13441af8191082a 0x14a42238a7509be 0x270433d848f13ee)) (q (w 0x23a446788dd0d42 0x23c27f84f90bd2 0x230c46088751442 0x7cc0f781ab0f36) (w 0x22bc446852d0112 0x19c359889f01fe 0x57446b806300ca 0x2dc5e08816811f))) (q (q (w 0x1e6c446808f0146 0x19c359808903e6 0xa1453a408f80ca 0x29c40b874d051e) (w 0x1e6c44688c3016e 0x27dc46e41918112 0x288427f84f9119e 0x233a07fc79b01fe)) (q (w 0x115c0f984ff091e 0x2240ae88d7011e 0xbbc18a884c811f 0x288408e81fd025a) (w 0x64407f8a75011e 0x22403181ef0e46 0x230c0ae88d70f36 0x1e0c2fa8252811f)))) (q (q (q (w 0x4b638f871081ff 0x5763ae80431079 0xf8c42687e90e69 0x20ec3ff815d07c2) (w 0xa4c39a415d907e 0x20ec1f083e3109a 0x57441e807915ce 0xec3c1883f0eba)) (q (w 0x2ac0d18a4480f3 0x6460d1873482bb 0x7060e0812b1925 0x79a0f4c09f1859) (w 0x139437841e78432 0x15ac21a41f98832 0x32243cd41fd96ea 0x87e11e802e8403))) (q (q (w 0xba116c241005d 0x1594017423d8486 0x90e2b4802e8483 0xba122c543005d) (w 0x151401742498a82 0x946228802e849f 0xba129c52d0af5 0x14b422b426992a6)) (q (w 0x9ee2b0802e84eb 0xba13fc52d0741 0x92c0174247848e 0xa0629684548497) (w 0xba141c52d153d 0x241401742899542 0xaa621e802e851b 0xba15ac7d5005d))))))))) (q (q (q (q (q (q (q (q (w 0x14b45d442b9951a 0xb0660b802e857b 0xba161c52d1711 0x30ec01742c5944e) (w 0xbb6674802e85d3 0x33aa17bccab005d 0x2ddc017430b8a5a 0xcc6198802e86c7)) (q (w 0xba1b7c993005d 0x754017437d97ae 0xe0e226802e83ab 0xba1c2c5f3005d) (w 0x35ec017439996c6 0xe865af802e873b 0x2eea1bbc377005d 0x6cc01743b38a5a))) (q (q (w 0x386070802e8367 0x10fa1dcc435005d 0x16fc01743e98a5a 0xfb6353802e87d7) (w 0xba1e3c3c7005d 0x1c5c01744298f9e 0x10f6374802e886b 0xba21fcaa3005d)) (q (w 0x14b451c417982f2 0x1be037802e889b 0xba04bc097005d 0x124017444f89a6) (w 0xdd629683748093 0xba0d7c1af005d 0x14b4139445197aa 0x1156663802e84e7)))) (q (q (q (w 0xba187c30f005d 0x22c01742d785ae 0xae015802e8117 0x1b8a22bc9d3005d) (w 0x165c01744598a5a 0x2e605c802e88eb 0xba12cc259005d 0x14401743a38746)) (q (w 0x7760ee802e80a3 0xba245c6c9005d 0xeec01744938d56 0x125e2c0802e8777) (w 0x116a1abc357005d 0x14b40a0445b8a5a 0x126e296849a8283 0xba256c6eb005d))) (q (q (w 0x1da401744c58dee 0x10c6296843089a3 0x4ea0b0c161005d 0x1a0c017413b8a5a) (w 0x4b6096802e89a7 0x20fa017c1fd005d 0x1284310418d831a 0x137e2fb88ae83fb)) (q (w 0x167a0ffc1ff1161 0x13c465244e58a96 0x13a60b785af0b5a 0x1852279cc351121) (w 0x105c1f08c79137e 0x62e0c588988a03 0x142640884f91025 0x1044296c3811b51))))) (q (q (q (q (w 0x2c9448f891d059e 0xe4435442cf90c6 0x27ec2fe4539956a 0x16d407381168a83) (w 0x247c48e8349033e 0x17242a080af016a 0x8440c4543926a 0x1cc406e88088a8b)) (q (w 0x1dfc092880881bb 0x2024097877e8a93 0xbe46cc80028aaf 0x155c38387f30ffe) (w 0x152606e85490eb2 0x155e3f98b6f0ffd 0x11522adc22b049d 0x155c06e455f84a2))) (q (q (w 0x1dfc03e89a281bb 0x1a942a9455781ba 0x3174128880e8ac3 0x13f428484fb0fba) (w 0x94462e45659026 0x14d402187808acf 0x8c3ad8823104a 0x137c3ba427184e2)) (q (w 0x14d648b86f509bf 0x1f043d4894d16fd 0x1dfa2b4c7ad0f7a 0x203c3fe88070386) (w 0x15ae3088c1e8387 0x3c00a865910b5 0x15ce15b8c1e802b 0xbe45b5457b8816)))) (q (q (q (w 0xa5414d80168b03 0x160437e89cb0b13 0x160608e857b05f2 0x22943c881250ed5) (w 0xcfc01c81468b2f 0x88c4f941478446 0x165c2c4814c8b47 0x15a2d7c5810076)) (q (w 0x165c2d7878d0b12 0x4a2c0c5810076 0x1a242c4c2950536 0x1e3402b85af89ce) (w 0x16c601d85970b02 0x4963e081250d5d 0xd40a380290751 0x162402d8125001e))) (q (q (w 0x165c2d185b1029a 0x160408e803b019a 0x1f04097801a806b 0x4745b584e70037) (w 0x162401a82f90b02 0xbe45b586fc80b7 0x16c066c11d006a 0x154030865880b7)) (q (w 0xe401a85811842 0xa030cc1f0816 0x102c03081258436 0x148c1ae4061983e) (w 0xe411085c706d6 0x34401487c0828f 0x51c610810300aa 0x1842058039023a)))))) (q (q (q (q (q (w 0x160400a833f183e 0x16c01a842d085e 0xa40928a228053 0x307c2058015067e) (w 0x10bc216858100b6 0x31b460f4015806a 0x332014c0150b02 0x160400a80290b5e)) (q (w 0x1ac417c89ca802b 0x5601a8015114a 0x612014c29b1859 0x3a43cf808709fa) (w 0x224441288ab05f2 0x29ea01ac0150816 0x1ccc1c884fd01d2 0xd4095873d0e92))) (q (q (w 0x21c09a802100fa 0x102c0ac82f90f3e 0xd6207814d002a 0x2bdc2a082331045) (w 0x17f44a387128073 0x156333897b199e 0x14f202dc4a31049 0x187402a83e30eae)) (q (w 0xc540d2805b1a36 0x1e5c27e80871aa2 0x2ac01082f9023a 0x15609a81590a92) (w 0xe468d83e31049 0x5402a863f0c3e 0x56401085490156 0x102c01a81350e52)))) (q (q (q (w 0xe602b878c802b 0x156a00ac035002a 0x50c3bf40358a96 0x15e1c88b4a80ab) (w 0x1dfc01185430419 0xf5c40389971356 0x37440087a31016 0x227a02dc8090986)) (q (w 0x2ac2a088a1157a 0x20940558d1a80c3 0x12e408940cd9012 0xacc29b40d1865a) (w 0x131c31c8a330612 0x193c4c586850cf6 0xe4448e8c7915be 0x24c13a410387c2))) (q (q (w 0x9409341138912 0x33630f80cc824b 0x854578826d0e21 0x29141d781ea828f) (w 0x22ba0aecaf702ba 0xd6c22941858d22 0xafa0f5c3f5074a 0xdc467f421b8722)) (q (w 0xcfe31c8bb48443 0x285a07dc4e101f5 0x9360b78457049a 0x5bc0fe84fd14d5) (w 0x22ec232816d08c6 0xf8428e41fd8d7e 0x2dc0fe880c86bb 0x1f6c20a889483fb))))) (q (q (q (q (w 0x5bc452840f1352 0x353c2f6436b82da 0x5b40b783a987ae 0x241c0fe891c885b) (w 0x1204616842d056a 0x229419e846908c6 0xdac0b6816f0f72 0xbe421941fd912a)) (q (w 0xcf419d89cb1352 0x140c64e433b83fa 0x118c0b780870912 0x247219ec46502da) (w 0xdae0b7816d0752 0x4ac2b680030e85 0xdac0fe8c2d0b2e 0x5b419d87db082a))) (q (q (w 0x4bc3c843a982de 0x10541b583a90e32 0x5bc0b6833b0fb6 0xa7e14f81fc86d7) (w 0x12ca1b5c36b1129 0x119c231833d09f2 0x327a19ec8bb06d6 0x126415f429f853e)) (q (w 0x10543dc85ed0722 0x5bc45d87db112a 0x20a4406823302da 0xcec14f830b1186) (w 0x7f40ac833d049a 0x229423384650a4a 0x5be4d9858a82db 0xcc3cd41fd87a2)))) (q (q (q (w 0x23bc074866c8067 0x65e0cb88a6849b 0xe1214fc08d19b1 0xa7c05e815f1796) (w 0x2f6046832104fe 0x25e413fc0650005 0xaec49a40bd817a 0xaee2bb88e4853f)) (q (w 0x172185c8f11099 0x20f202ec0bd011a 0x1a22046c7130992 0x9343fe40bd8036) (w 0x8cc5f1433b900e 0x1a2c3d48449132e 0x30aa19ec6b50cbe 0x5b4493436b82da))) (q (q (w 0x5e0b680168753 0x32009c16d0025 0x5b45c6400d82da 0x10be0b68bae885b) (w 0xf92229c16d16b9 0x5b467843e582da 0x118e0b6894e88af 0x3da0a5c16d0295)) (q (w 0x5b40ab40f782da 0x11960b68a7482af 0x5e221ac16d0869 0x5b4497417982da) (w 0x11a60b6860488cf 0xbfa137c16d04dd 0x5b452642ff82da 0x2e60b680b88903))))))) (q (q (q (q (q (q (w 0xd5a1ddc16d0775 0x5b4388435782da 0xc4e0b683128933 0x4b2017c16d005d) (w 0x5b40a3412d82da 0x5b60558278828f 0x128e14b829d0b8d 0x7d410b86fd1441)) (q (w 0x12cc0f78a9a8967 0x265c4c0827902e6 0x202414a873f014a 0x22a445584f90f1a) (w 0xc52259c5c702b2 0x294510814d05d6 0x564404878d0e7e 0x69445488ab09f2))) (q (q (w 0x12cc63784b30536 0x1334223848e862b 0xc560f383148967 0x224225cc0711121) (w 0x1340b9877d01d2 0x171c14a873f014a 0x4743c6882518de 0x56440483150432)) (q (w 0x22c2018c031098f 0xc626380310972 0xc5408e80690f19 0xc445582090b92) (w 0xc645481591012 0x2922034c54b049d 0xf1a104c5e70456 0xc24166831580ce)))) (q (q (q (w 0x826104899b0c5e 0x2b6225cc4f91649 0x48c05b81ed11d6 0x31403980c68247) (w 0x140c5e7407386da 0x28b20f6c0871722 0x244c06389ff005a 0x1f4342867b0bc6)) (q (w 0x1ca42c584911402 0x244c34e867f11f2 0x1f40a9402d8cf6 0xa20a9c7290f12) (w 0xe241be4029852a 0x11b2263c2e714f6 0x131c264c40f1772 0x6c42bc44c781a6))) (q (q (w 0xc7c18d80871722 0xacc2f344cd903a 0x11d20dccd410372 0xc641e144e780ce) (w 0x149642883c3863a 0x88c060836b0005 0x20dc3868737052a 0x1494098812f0256)) (q (w 0x2d6c6718ab08447 0x88c42c45258952 0x12f625e830c8447 0x15261288bab06ad) (w 0x156e18e831b0bdd 0x2762111c2230f09 0x20da2b6c31d0636 0x14ac0fb8219061a))))) (q (q (q (q (w 0x18e4368858b0922 0xf841e786691362 0x21622bbc31d0632 0xf0c031870d025e) (w 0x1e12097c8510f0a 0x4c43c243c38ab6 0x140c0bd89228ab7 0xc7c18c812f0fc6)) (q (w 0x1cda111c22310ca 0x21443c288590286 0x1f8c27e800310aa 0x1c22111c22310da) (w 0xf0a2c0c31d0632 0x88a2c4c9350ce2 0x27ec1e7412f825e 0x21a45c8831d0632))) (q (q (w 0x13743478cee8447 0x2004148812c8b2f 0xe8c0bc45a3825e 0x105420b88790ebe) (w 0x16022d7c855081e 0x21642d8c56d13d2 0x15da2dfc8790b73 0x21641f082230ab6)) (q (w 0x4bc4008159106e 0x88e2d1887510a2 0x2c1c1c1846514c1 0x88c2df838384a2) (w 0x20042d1887510a2 0x1522111c855025e 0xad22a4c223062e 0x156e11182b90afa)))) (q (q (q (w 0x20042ad821f05d1 0x9ac0ee42e9825e 0x71e10f89b9038e 0x1f4412783bf12ad) (w 0x15e20e3c21f038e 0x1524434831f0636 0xefe6378cee83bb 0xefc14487d106dd)) (q (w 0x16ec0ee8b910312 0x20040d582e9038e 0x15244348223025e 0xba668e82ec838f) (w 0x18bc335856d10b1 0x7dc174881d12aa 0x56441b818903ea 0x21e442a812f1002))) (q (q (w 0x10344f38ae885d3 0x6c440e843f01a6 0xba43f18b9103ba 0x200418e831b038e) (w 0x15244348855025e 0xa1c14884988363 0x6c60d8812f1002 0xa1c56481a50171)) (q (w 0x26e400884cc8173 0x16b43e88c4701fa 0x87c121826b049e 0x21a411181a502f2) (w 0x14ac09788010706 0xef41dd40118362 0x129c25483f91812 0x88c0d880b90022)))))) (q (q (q (q (q (w 0x1602008c12f1002 0x27d205cc3e102de 0x1cda0b7c31d0636 0x20041f181b18526) (w 0x5bc0f241c7825e 0x21d40e384b10b5e 0xc9c18c84910172 0x1400087af10ba)) (q (w 0xad205cc855064a 0x162440e416f8572 0x1aec27f84d103bb 0x2154097880110d2) (w 0x584219422390ca 0x16a42d5821f05f6 0x13ac10a814b0486 0x4405c8223189a))) (q (q (w 0x4bc400885910a2 0x71c09c80de8173 0x14cc06b875f103a 0x16ac22986bb0bb2) (w 0xc7418b8ba7056a 0x4442a8159106e 0x4bc400885910a2 0x2e427883390666)) (q (w 0x4e413d80d68273 0x79205cc0110172 0x19bc43a89ab038e 0x21e442c856d0b62) (w 0x217419383190172 0xc9400280010f5e 0x21d205cc85110aa 0x79406bc581038e)))) (q (q (q (w 0x140c42c89350cce 0xc6442880b90fc6 0x43d7885d064e 0x219442a8325000a) (w 0x103c2ac40018022 0x9ec0e3898b0522 0x214442a831d0636 0x20dc3c2813109a2)) (q (w 0x2164097880102b2 0x10543d281b0800b 0x1e14098800510f2 0xc7418d885110b2) (w 0x200442a8159106e 0x16e443a4005825e 0x21e44288855000a 0x3ac179875e8023))) (q (q (w 0x214400483e10116 0x4bc40088590f0a 0x44002887510aa 0xf8457140118146) (w 0xb5c069885910a2 0xc6400288750022 0x4bc400831d0636 0x1642a81dd10aa)) (q (w 0x1f8c43482511ab1 0x13ec27e84f910ca 0x4436812f1002 0x30145744001800a) (w 0x16000831d063e 0x16041f181b110e9 0xc7418c8851079e 0xfa2008c12f1002))))) (q (q (q (q (w 0x216442a885101ae 0x12bc40e40b98002 0x4c418b88550786 0x21640ac88370f0a) (w 0x18e44f3812f1002 0x21a405c86690cc6 0x219428187e309fe 0xc6414f88508173)) (q (w 0x2a3c4a140d7863a 0xc6400289970456 0x160978801063e 0x219400280a301ad) (w 0xc6c53840058172 0x20dc3c28131063a 0x2164097880102b2 0x21b205cc81d10aa))) (q (q (w 0xc39b84e30ba2 0x764002878510b2 0x4e65c9864a81af 0x1d7c57182f301a6) (w 0x35c43a850107c2 0xc7418b831b0632 0x56441b87850262 0x2004004885510b2)) (q (w 0x405c8851025e 0x15b44f480108173 0x216442a80b910f2 0xc7418c829e8173) (w 0x1604149887481af 0x24d405386670e6e 0x1e1442c885101ae 0x21a45c8812f1002)))) (q (q (q (w 0x356205cc1d90172 0x199c00840d784ea 0xc7c11585370d8a 0x642c8001063a) (w 0x28c2fc86690021 0x1e1409880011372 0x200442c8159106e 0x1405c87e3025e)) (q (w 0x22c4010883e8003 0x461f680f2800b 0x241c20a8965109d 0x2541f184a50732) (w 0x140c4248847108a 0x20ec0a184e31722 0x1ffc052840b107e 0x20f439a8087004a))) (q (q (w 0x162c13d884c804b 0x8742388619109e 0xf8c4d7844b0882 0x23e44d5867b1076) (w 0x197431885eb11d2 0x20f407489a311de 0xbbc6ae4095908a 0x1cfc2d3878c8173)) (q (w 0x20e0418114825f 0x91c07787d70709 0x23d408b402b8056 0x5860bf882e8297) (w 0x6fc0fa81f70295 0x49e0c481d9024e 0x1b4400a8a51149d 0x1ca41008913123a)))))))) (q (q (q (q (q (q (w 0x2c0a00ac40f0f36 0xe74043414b8a7a 0x13ec3da818b112e 0x6ec2fc417f9136) (w 0x1e2c0bf863f0522 0x31dc44d417f8a0e 0xa74381417f82fe 0xa74205417f82fe)) (q (w 0x1e1c38e87388363 0xc0318680838f 0x11e20d8c1b103bb 0xb3442d88b1078e) (w 0x1e0c2ff886283cb 0x25e15c80968403 0x124c04b85170d75 0x2c940ae87fe8447))) (q (q (w 0x311401182a906ee 0x10b414e81b10522 0xa84653827b089e 0x88c55284d5066a) (w 0xef40ea82cd012e 0x124c1db81b50456 0x1d2424188aa82bb 0x6d611581b483ab)) (q (w 0x266c1e882770712 0xaa6011807d1362 0xaa440480550e61 0x15601189310c5e) (w 0x20fc39a81430f05 0x7641bb81d500aa 0xc2439240558046 0xe820eac62f0cf6)))) (q (q (q (w 0x244c2ed807d11de 0x40403681d511d2 0x16a416682fd020a 0x311463084d50b56) (w 0xd641488055010e 0xd5c0d2815d07f6 0x113c04b8223085a 0x124c13d83d7194e)) (q (w 0xa840d8817f02d6 0x24ec1d04055853a 0x8c48985db0986 0xddc489406d91d2) (w 0x6c40bf806d18c2 0x164422783570582 0x1e4a036c2a1194e 0x244c26185030bce))) (q (q (w 0x7d412780870456 0x149c1fd84d5076e 0xb041ab806d1446 0x6a401182a1194e) (w 0x164422781a50342 0x6840d48a191336 0x2022036c59102de 0x2bda04bc5090846)) (q (w 0x22a4080c0ab09f2 0x237a082c73f1156 0x874022874f0202 0x8ac04b81050882) (w 0x2f9c1fd83b7049e 0x8c1508a350d76 0x16440b781a50342 0x1541eb806d0cf6))))) (q (q (q (q (w 0x237a022c17f0362 0x31dc1a8825f1a12 0x104c20880c7018a 0x11140558b61061a) (w 0x22c43a7884f0882 0x40600087d9118a 0x1e3428188610b6d 0x31840378087003a)) (q (w 0xb84171882502ca 0xc245da82cd08f2 0x1efc451883f114e 0x5fc0c98101043a) (w 0x15401182a10362 0x1be000844f053a 0x1bc404821d1031 0x177433d804506ae))) (q (q (w 0x1644227806d0c5e 0xf5c02a81b102fe 0x2892022c2a1194e 0x1e72036c621084e) (w 0xa44022406f8286 0x23441ce88d8808b 0xb3c04384fb09f2 0x213c46287d9075e)) (q (w 0x20d446f82270002 0xe7442341019162 0x166c28684cb108a 0x13ec27e89c1010e) (w 0x87457e835b0cfa 0xe74453415d882a 0x12e43b6816f9152 0x634412808705aa)))) (q (q (q (w 0x18ea0aec15d107e 0x574080418d85aa 0x43c28f82a482bb 0x10741f1873505aa) (w 0x21a087c023082a 0xebc3b684b902de 0x43c41f882505aa 0x20ba087c10102ba)) (q (w 0xe944558849031a 0x166a080c101021e 0x43e20a821d12e6 0x2abc2a58c770201) (w 0x23442b388d88203 0x1e740a184fb09f2 0x8c46f83af010e 0x2c420aecc77109e))) (q (q (w 0x5743a7416f84a2 0x11414881011162 0x6c4150829d00aa 0x5542de415d82fe) (w 0x2ac59a82770726 0x6362b2893482ab 0x18c20aac2e102a9 0x2474036815502de)) (q (w 0x25ec30f89b1031a 0x117c0eb86850cf6 0xf8c087821d0c76 0x8c557854b0326) (w 0x21a036c415055e 0x13ec27e87450ace 0x7e403d410f8e92 0x43c48e82a50b9e)))))) (q (q (q (q (q (w 0x1cd43a4835b0e8e 0x64c03687410e56 0x10540118aaf0a96 0xa440808c770002) (w 0xa8414e8055008a 0x1b60bf815d0362 0x7940e7805f0401 0x13e426c822b0c7e)) (q (w 0x21c63088a9020a 0x20fc63b88ab075e 0x574036873f1012 0x152c14880230202) (w 0xa7402a8045155e 0x1160bf81b10542 0x22c415d851d109d 0xf8402ac21d11be))) (q (q (w 0x17e49a897b0046 0x25c1d0896100a9 0x11401183e100be 0x2d6c0d584b280ab) (w 0x22a427c84ab0302 0xdfc38a405f9156 0x7dc1098521060e 0x16cc35086b900be)) (q (w 0x22a425584f915d2 0x228c458883f1156 0x17e00081930f7e 0x420984111629) (w 0x3141a7826300db 0x163c22084450b16 0x30c46288b103fe 0x4cc36f40978afe)))) (q (q (q (w 0x2dc1a38a988203 0xbc12183b8820b 0x2b7425f8704805f 0x19ac342892d01a6) (w 0x17e43c0410f8cf6 0x182c1b7413390be 0xb542a5813308a2 0x1a142d0859b059a)) (q (w 0x19f44e0867b0cd6 0x152c02e836e82ab 0xb5c166859f02bb 0x19f44e0810f08a2) (w 0x564092811102aa 0x2ed4099410f882a 0x5640928111021e 0x19ec48986850c72))) (q (q (w 0x27042308bfc821f 0x13841bd8ae906b6 0x11409683a509f2 0xfd4641853d069a) (w 0x43c220844307ae 0x10540ac81250222 0x1140bc410f8002 0x14f4096c2870223)) (q (w 0x5560fd88848267 0x31e20b7c3e30889 0x24542c3417f921e 0xd840318228831b) (w 0x5cc13a848e8327 0x24d469d84af0c42 0x23a42e489810c5e 0x97403641a18bd6))))) (q (q (q (q (w 0x19ec2c38441043a 0x17ac474834911f2 0x2c245808af5136a 0x212409881b1816e) (w 0x4c646e88131172 0x87412e834f00d9 0x19ec2c3858b0882 0x2bb42f588e911f2)) (q (w 0x1702036c11515ea 0x43e141d58002 0x7960008b7a83af 0xcaa0fac0010c81) (w 0x44e341f98002 0x7fe00085b483f7 0x2182109c00117f9 0x432742238002))) (q (q (w 0x6de00081b68453 0xda131c001083d 0x405940378002 0x1ee000807a8167) (w 0x1a152c0010a59 0x40cf40078002 0xaa60008542833f 0x1ca081c0010205)) (q (w 0xac21f40018002 0x246401a8af680e7 0xad61578616806b 0x4920a7c14f0c2d) (w 0x53401c412582b2 0x3ee27d80fa8073 0x21fa08dc3050235 0x24ac584413b8276)))) (q (w 0x153c3cd414d816e 0x27fc05b85088573 0xb3e27c876e8583 0x2bdc49a852f06a5) (w 0x170c0ab1232 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,3122240456195116118801717691929368286359273478),(1,1425561),(2,102812659482688),(3,143617366974359995321851920390),(4,12550856839),(6,12080971911),(8,1017899288095703154),(9,12080971915),(10,74961554961597961115279390),(11,12080971923),(13,5387097863744825597983),(16,16980123835),(17,1491030),(18,864786796167823391),(20,12953264158),(21,842273746169585778),(22,58656931932707519333524643532184485918),(23,9150643533480057020530),(24,128655813894240),(25,74957570217152567321018393),(26,63473070155304705949360150),(27,14942272559708702466054),(28,10470228001),(29,12886179873),(30,1040432131384664214),(32,2332739577330310856679650824142879),(33,29319808829440772280672285),(34,16711491698),(35,544755279586764154399802687632),(36,124257364779122),(37,1441257446358351962),(38,1053944579198673062),(39,16443138216),(40,102816485179506),(41,139104932995102),(42,343044507442738789889205520693023694610464),(43,846849518568709254457613541448),(44,6715110292121440403481),(45,119309226369078),(46,1728663),(47,5111761502069761637371866501816416),(48,623996737443894346854548561945),(52,115460667252850),(53,33247858381874501278490646),(54,164715609117155299606559866321000745615382),(55,76166901923701209407610905),(56,8892199941072168656987),(57,842273747042017394),(60,12886179904),(61,15052993577442018517068),(62,12215058455),(63,124528251295933721028591641),(64,2028471242300489109506482273075206),(65,2398346963154150572054),(66,1032479775902164654429017956383),(67,1425454),(68,1116995523670524024),(69,6936818045460558168178),(70,58033752409145235871096854),(71,136351992635512),(73,129205167104175),(74,4665429607133782358159593650200598),(75,511843171560604633630755761031540818255894),(76,1139544862318485692),(78,36573585126071828809506838),(79,58336869591544538423631903),(80,124258908258418),(86,4243016879569929232406),(88,131953476305008),(89,123623216840922668328017949),(92,842272646657949843),(94,657604719695413281),(96,132506654679185),(100,8523413678386218131606),(101,309519770017737215563647942678),(102,130873082981797388658335769),(103,626464155263088733333406089241),(104,1117024662070820966),(106,103369872709855966212309014),(107,1053969318680060019),(108,819715611361017887),(110,12214255649),(111,29319808829438023770046493),(112,9335133493863080435826),(113,66796509210442440751923222),(117,3579078226246335963158),(118,12765628834200420605963),(120,8855279414832968810608),(123,1139514622124294298),(124,111829881506892948957519927),(125,4612203994514123972650),(126,14832787611),(127,8855491103256169676830),(128,1441187618846122009),(129,164715775311219592230689599646209231044640),(130,3210026233040965206047),(131,60475287265306),(132,4462635250373628241199814742769802),(133,594245071879327059109264850984),(134,76473450479681262095704096),(135,579425760603833660335813566555),(136,16711581810),(137,8560329684531639869555),(141,86445059110982305872093215),(143,10551929455767118389273),(144,1288079523287638033),(145,3210026235240525324317),(146,15503646784),(147,581901640830118012546023940122),(150,16711606386),(151,5608305647146963828762),(152,2765619107595204950145381918234197714673066010),(153,100615515422809),(154,704545),(155,4650049758758457268843672161872494016852082710),(156,581890458303198084178522620038),(157,12618257556789055389751),(158,12618117929805699014681),(159,1139547611097399488),(160,12618689922695858905176),(161,4058720595413574082585),(162,1103511113872875695),(163,9187564043225642967215),(165,74959009121754708034723865),(166,26297162157928485549760538),(167,86322065752150),(168,12080971866),(169,450656117724211812122119897118),(170,126454038577241),(171,102816418168988),(172,1581239),(173,873792345753075846),(174,842273745766621298),(175,124804368777350),(176,1080964527627829306),(177,842259452384034912),(178,14905419600110310195234),(179,873791246241448070),(180,873797843311214726),(182,1396163716931960857),(183,12986944724889504055321),(184,13087703208),(186,129208119771250),(187,72846451592388036992663606),(188,12080971890),(190,14352026281799475060742),(191,10588976087196683132960),(194,138555109081181),(195,1080966172666748955),(197,131957099716698),(198,170982179242072),(199,1932160244524965910),(200,105563317084184),(201,72544035543942852634820776),(202,2515266397298923009770605854867484),(203,128658296397920),(207,14315123814493904920648),(208,390684038000361409110005709137942329688095),(209,83567246057496),(211,58337607492837085465665560),(214,8486524694388450672815),(215,9003006506854553919602),(216,164715609117155299606560010448833272340506),(217,9335151508811345649778),(218,1139547609016188979),(219,33853944816845430664527916),(220,6491138682434297600114784385359897),(221,100061598179351),(224,1121502420288675873),(225,8486340043499823874080),(226,139104932995265),(227,107215269855265),(228,128654538793098),(229,128655344099466),(230,1053944579064422538),(231,130873119857255742324334617),(232,1414190210337841178),(234,1841990940500246534),(235,123623216985037856403873802),(237,2398324453952576544793),(238,11342651425),(240,309519166034469777960820236320),(241,1139535513248047272),(242,307039356319764441765379637276),(243,132504104591520),(244,58337312380961252820394017),(245,76171182126802902065053785),(246,95665162936350),(248,1085494519024443559),(250,1787984033285242952),(252,1805998431794724936),(253,1747451636638908488),(254,4464580488583308787734),(255,1751918947952836614),(256,8855301925681259347998),(258,157240364056608),(259,15571148995),(260,264090190984860160415336060115107889545247),(261,238054468698144),(262,12618392664777339625542),(265,63140865398124028221031242144504447048),(269,4280162599537010729010),(270,12987070831177367224352),(271,100617462112370),(272,1058449279075877039),(273,14942272545964605792262),(274,16175136817),(275,1134990677303369817),(276,19109802627395240610011181250072821792),(278,102816485367922),(280,1896147946086277208),(282,1053942929326727198),(283,851283145185796126),(284,11289920815357093109778),(285,1085473625216319521),(286,99517816004722),(288,136905640812658),(289,139104664068210),(290,134155586650226),(291,102816619585650),(292,134155586912370),(293,102816350888050),(294,27506087995559712257204246),(295,134154512908402),(296,129208120270962),(297,1135041810500321395),(298,1139543209359564969),(300,1139531664957284466),(301,1292568831142920221),(305,15052993577442286829597),(307,37782289539703984942719001),(308,7158178972145177116786),(311,9335174030111171772610),(312,837755300718526519),(313,1139543212110979187),(314,15705333875),(317,139104933027954),(318,2535585955985303265378411156332566),(319,1253515),(320,15436898419),(321,9298280537014675341427),(324,842273746773524594),(325,12618009843414642122777),(326,129208187412594),(335,495443793270063126),(338,2292159902540046377447467346436130),(339,129207784300683),(340,156548167697054884025502567975736922341407),(341,76469022698138225219215392),(344,136900473200670),(346,704571),(347,1253521),(348,74960484780210311800291358),(349,138555109113945),(350,6863013045421294633075),(351,522480786076221490),(352,8855491097756397395991),(353,6899902034917157068915),(354,846779544618819698),(359,1053928082295873564),(360,284753715345052498618726211606),(363,842273745968218226),(364,9298194897145512566875),(366,86447494099212237502341152),(367,9335137998015013806255),(368,36574249289923829093031961),(370,12550840347),(371,4243246583495850123290),(379,9298276030114096889970),(383,12080971943),(389,86447346552299937019469846),(391,56524034345510701504708722),(392,175933739245600),(393,7121294495597542572193),(394,7158183480145334214770),(404,37783396492985339442855968),(408,138555109695602),(411,100065758928919),(413,460568703764553252039676911638),(414,4746653355892999837050313785360439),(415,1950127362490720288),(418,1468229558448218118),(421,3837386676579804241942),(430,4464621025927757307936),(432,8486322025807343861928),(433,1139534962686836850),(434,16711606407),(437,98967859093672),(439,1098993770350174322),(440,129205704024239),(441,111829881547431942942285874),(442,76472675504797274000932979),(443,1080988716816547951),(444,563003285641371677),(446,1121511768487010418),(449,9335137998015349317746),(451,1139541009530478688),(455,824242854582894678),(458,139104932823221),(459,12282175578),(461,12470512453668838203410),(463,15237447501882203758617),(464,131949046652958),(465,1139531664151781490),(466,131951596798041),(468,1117024664487215304),(469,11806974655902626881568),(470,103670001262959567227592736),(471,62126769430560),(473,6936818044912748806259),(485,886398317425758371105326424087),(493,10552357314777906937887),(498,12081062056),(501,9335151482972285501554),(503,1139537162649354351),(504,126454038577185),(506,128653061865561),(507,34759975017706602023346201),(510,16644776088),(511,100067639099446),(517,12886147105),(525,1053968764360220768),(526,837753100084912186),(530,702645111263797276),(531,136904701239465),(532,58639839069354975934070898),(535,1121515617918664857),(536,4243246581296088219670),(538,846779545558401138),(539,12987016787981636993041),(542,107214867447922),(549,12618437700773613142038),(550,846779546498056307),(553,1139532215182966941),(554,134155587002482),(555,102816619585704),(556,111834493805477343605424178),(557,24831221861),(561,842273747713196182),(562,12080996520),(563,136902151110831),(564,8892389096106017382575),(566,16912195614),(567,702640713217318928),(570,76471716269595242729095282),(575,136355548889177),(576,102816619372694),(578,15237960912789815353375),(581,107214933999726),(586,819738702447378463),(587,37783138157505163483897887),(588,1121528813870022824),(589,6863013050369298194547),(590,130304208887976),(591,1062978719843836079),(592,129207784341672),(593,16711688288),(598,1139547609688113266),(599,96722736412686121257410592),(602,1032479775976032704315389599826),(603,139104932995288),(606,11807055750386760032288),(608,8892384588107202551977),(610,581890458266250536891381235826),(611,616550663524605833918028636190),(612,1121499123699916830),(615,1121530462130905259),(616,124257364795506),(617,1139540460714762354),(621,129758144192651),(623,136349911810141),(626,1711502556964552764),(627,9334926302440825528434),(628,76473450412170705508991157),(630,5131994359914411246737367526277142),(633,136345482371159),(634,138554371817676),(635,138554573168844),(642,14352071353534306369582),(644,1080992565644091446),(648,4464634536726975143968),(650,1058448729051619497),(652,86443951878440389670305818),(653,7158178974346951868550),(654,4464621025927824416800),(658,8892389116445841547433),(664,13651113095330339184727),(666,74959156695707297375715360),(668,299616249482075199291347124249),(669,1135035764393869423),(670,16644243545),(671,1666430276136091730),(672,4243246582945892982806),(674,869297544634531894),(675,12618117929806504124441),(680,128658296397910),(681,1058449279075868826),(682,29319661151887798518988831),(683,6715299450452884021302),(684,9335151504415446753448),(686,13724936101522781667380),(687,1099007517198622834),(688,581888342461598778251086610486),(689,1080990366487085167),(690,8855279428574112505910),(691,1058472918575865970),(692,86445280489936038216679558),(693,12147884065),(697,12886155297),(698,37783396443450693088706585),(700,495454789460115498),(701,1572897),(705,1053968769125048378),(706,9298275989427467845662),(710,128658296397914),(715,8892389090057830916266),(718,6863008534122401103904),(737,15089887040847405711394),(738,103366643761308),(739,12080971872),(740,3514655),(749,1080990366889271354),(751,3449113),(752,3514649),(753,3547417),(754,138544975421470),(760,136351924822074),(764,238046415151126),(766,12618090910408166268950),(769,16175169705),(771,837769589873172507),(774,1020138759273126595568322748448),(775,3186995),(778,12618090910408166268998),(779,1523798),(783,3547447),(784,131957100691567),(785,3416379),(786,13651113095329869389874),(788,309521584070553912365539541018),(789,136905372278929),(790,111834013960417611940257874),(792,1080990367291924544),(794,8855473063568490938479),(796,3547457),(797,37783211944481459865616416),(799,3539054),(801,3187015),(802,37783211917454912755327005),(804,284755528844466903997535723542),(809,1139547609687883957),(810,247725469443809305),(811,626456299680560257235109888134),(813,3187027),(814,1053968769527701568),(815,8634112134683976319087),(816,1135007722686849148),(818,66527836307544),(819,3514711),(821,3383643),(824,3514715),(827,154483531440150),(828,1035927976699158551),(835,136905372328105),(836,80273610948638),(837,1035908187906162790),(840,1135043453593067613),(841,76472675203013761460346912),(843,36574286205931623916429337),(844,1080992565912526906),(845,111829918476953286232129607),(846,128658296397854),(847,34759975017706603835482134),(849,11806970155047147929632),(854,1080944184179867760),(855,702641815480746012),(857,1116972981198831736),(858,1053922586415644778),(859,1589839392301080608),(861,15705358563),(862,1693489809534648410),(864,3416435),(865,3449203),(871,86444911419900391755874335),(874,132506721984687),(875,3579060201952221806617),(878,86441553801713006451875865),(882,465521976333532566813066092631),(883,4464580488031405129753),(886,8634112154473641828406),(887,57128644878783260614418486),(889,12765561280206010277919),(892,27808651527885493341773846),(894,10201727009),(895,37782289463144990367801366),(896,12281446447),(918,684627416971264024),(937,206716307021912),(938,3394610782210772688922),(944,111834272426470836783169566),(955,15235293337),(957,231455318671448),(958,2029313002488157388822),(976,1058448728716075162),(980,837749804301860922),(982,864771402066083904),(984,86441553801710807428620317),(985,309514329630174509497061736479),(986,131948845154351),(988,12080971862),(990,80273610948698),(992,80273610948704),(997,58639802126322834567553158),(1003,1022419930287661190),(1007,15533198965825870381078),(1013,7158178969948368552070),(1016,4464548965583463874585),(1021,1950106471098482719),(1071,102264782405655),(1073,60477501997088),(1085,1134987379708313724),(1124,846779546028187787),(1139,131956831797359),(1140,3383583),(1141,2629919),(1143,10551947470165694996502),(1148,3449209),(1152,837722313356206107),(1155,284755528881373903497283764246),(1156,4464634536726975152160),(1157,4464634536726706651168),(1160,194065950040086),(1161,3383406),(1162,3088695),(1163,495449291499372576),(1164,66528239009880),(1165,4612181467718820167712),(1166,495449291499438112),(1167,495449291230937120),(1174,3547423),(1177,1080949679992873053),(1178,3506286),(1181,86441553801713007995387935),(1182,708131022280062442320593084447),(1196,75264192533143952200892568),(1197,1288082823433150489),(1202,139104396075240),(1205,139104396075234),(1208,4612208486566060326944),(1210,1139513522008596634),(1211,80273610948694),(1213,3514721),(1215,1441187618846318624),(1216,3449143),(1218,1896143544348581975),(1222,122105197422654854925770786),(1224,707150362641645626),(1227,3440750),(1229,3383607),(1233,4058693556219932827670),(1237,3449175),(1239,26599578080260235488083990),(1240,3383639),(1244,1040432131183337622),(1245,136345415245854),(1246,136351656386614),(1248,3416445),(1252,8892393559566422908960),(1254,136905372786914),(1263,129758144192687),(1264,1445703312832987167),(1266,37783396492986990186405910),(1267,3416411),(1275,132506654728361),(1279,131957099716638),(1281,1589819052812451862),(1283,96217066422302),(1284,15503745190),(1285,13872514559911175839769),(1287,1053905541636317214),(1288,9002812801486598889555),(1290,85768349671451),(1293,15827824379233628250182),(1294,139104395132958),(1296,60475287265302),(1300,128654538301536),(1301,16912711773),(1305,3383667),(1309,8855274888140710928435),(1311,136905372786883),(1312,103911231332384),(1313,12550840474),(1319,1693419988130209817),(1320,1135043453391888414),(1321,12987070831177367224400),(1322,175934544551968),(1324,6272586602632224104499),(1331,13651108582383788974135),(1332,1139541005302095902),(1334,139104060407989),(1343,206723823378520),(1351,3449191),(1354,1693419988130127897),(1356,495443791457812511),(1357,106115020226720),(1367,136905573990569),(1370,10551929440923711389721),(1372,27808651491856696322809878),(1375,1585388571379564576),(1376,4612181467718820184138),(1381,29319698144468883111936022),(1384,16174096433),(1391,29319845736440270149648410),(1392,136901278507038),(1396,3407982),(1398,2029367045683685834774),(1400,1121530463808970968),(1402,29319698112917294823981078),(1403,60476830924822),(1404,188568391901206),(1405,3247018815222586794006),(1406,4612181467718820233248),(1408,26599578080272879938953242),(1411,1085494518957400233),(1412,10551929453568162258970),(1414,4058693556221140877343),(1415,102816283967515),(1416,136904701657257),(1419,544997684701618264),(1426,60477502095392),(1427,272376128488520100196657659935),(1429,11677851751),(1433,1139544860908806301),(1434,12618009843415447429145),(1439,103674724075314193145274400),(1442,10589516532345838510112),(1447,1139543212648267957),(1459,1103484725190959258),(1462,136905372786854),(1463,106115087147062),(1465,132506721984657),(1473,37783211944482009621430304),(1474,36573585126071831024336928),(1479,170436315242518),(1480,11677851755),(1489,27808651527870649867649046),(1493,132506923581645),(1496,8523413642095958089750),(1498,1441220604597854240),(1500,1139547609687875765),(1502,3579060207452397232153),(1503,522480786076352594),(1504,842273746773524627),(1505,842273747780214938),(1516,16711360542),(1519,1040455770951762054),(1522,1058470169729679498),(1525,111829918476942290041921591),(1527,1288077325875019807),(1528,495422350444281894),(1529,1396179110363324454),(1533,15975290227836303171606),(1539,1121523315976298665),(1541,132506655146185),(1542,1035927976296177703),(1549,12617969311018801094687),(1551,12886081569),(1553,391843407506702367),(1556,102266662355002),(1558,12080971806),(1568,12550840490),(1573,6715317457704702402614),(1575,127008761045127),(1576,9297978721614351261750),(1582,129207784399023),(1586,1139544862251368636),(1591,128655344132265),(1594,1139547610761617589),(1595,16712081577),(1596,12987052816778924843040),(1601,10201538649),(1602,1053925882802675799),(1608,136902151045150),(1610,129208119345182),(1614,126455918166118),(1638,136351522816120),(1639,1540294300922478614),(1641,1134973634403524694),(1643,9150670528137773056152),(1655,15235186856),(1660,9150404784419448447030),(1676,132506654875817),(1677,1396179110363324438),(1678,124807120543914),(1681,16711966903),(1682,1139513522210095258),(1683,98967322034200),(1684,128654941421674),(1685,1139514622124294240),(1688,128658296397871),(1708,127008761110703),(1731,495445990749503519),(1741,309514329630138465305336471574),(1742,56221765722366878559764511),(1745,9335137998015349260457),(1749,56221765722369079529177119),(1758,837770148085702714)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076534 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d4171c5c912b5 0x161c297827685d3 0xb6c0e885a085db 0xb6e095865483a3) (w 0x39c209852f15bd 0x183c0ff81f90472 0xed404d85d30baa 0x3141aa801f00ea)) (q (w 0x1d612e812b018e 0x1d42ee88e912b5 0x1874527858b04f2 0x29416d82e30db2) (w 0x4ac33b407587e6 0x4ac1fb8888814b 0x50a11cc79707e6 0x8e4268888906ee))) (q (q (w 0x1e5c074818702c2 0x104c208810a8473 0xc3422081d30332 0x23a412f862f0cf6) (w 0x2bd408a808306a2 0x29406380c50472 0x21241f987970256 0x2a6c66b40a582b2)) (q (w 0x18c37e410b8432 0x8ec61641158186 0x1bf43cb83f10182 0x140c27e80c30816) (w 0x30e0958115010e 0x1bf414a829b03d1 0x7cc5044115983e 0x2f940e6419982b6)))) (q (q (q (w 0x1a220ccc15f0332 0x21dc43d854d0c8a 0x7360af8a3f12d6 0x1ab427e820317e1) (w 0x25dc42b8391039a 0x1eb418781ab0d5e 0x6640b9808702b2 0x57c6ac81c9091e)) (q (w 0x15d442d41cd82b6 0x21ec14281c70e5a 0x56451f896b10ee 0x71e103849102be) (w 0x26440e382870751 0x5c40e682ef058e 0x724247818308ae 0x56c196815f1ab2))) (q (q (w 0x123a0b8c199055e 0x5c40af8bdf03e6 0x1ef40a1868882e3 0x1f0400189770e5a) (w 0x5c434580870a06 0x122c58687a88307 0x6ac05087bd0456 0x56c344832102be)) (q (w 0x71e00d8d868333 0x9241988687009d 0xfbc190815f0142 0x5c40cc863502b6) (w 0xe443aa404f8306 0x1ef44bb80e9082a 0x1ea43e08063022a 0xfbc32f887b037e))))) (q (q (q (q (w 0x60c0ad868902e2 0x14a443740a1809e 0xdc435a84f501f6 0x21ec3de81c7103e) (w 0x13c344832f0356 0x7bc05081710d16 0x3ee0c1815b00c6 0x15e416384050a7d)) (q (w 0x1abc22480d305e6 0x6c09086b5022e 0x207c2e486c306e2 0x1ef40e38935132e) (w 0x1a2c02786890356 0x18c38780a102e2 0x6e07d815b0306 0x2d405780e703a9))) (q (q (w 0x288408b841300f6 0x24d42e48917123e 0x28651d8812809f 0x103c53681a51859) (w 0x114c27440e788da 0x27c01440fb85f6 0x2a6c1b5409f842e 0xa6c04f811d0536)) (q (w 0x4ac3cd409f8006 0x99412741158e9a 0x1054314411784da 0x1ccc3a780e90466) (w 0x48616682eb05f2 0x2f2095c2eb0441 0x308a05ec00d0026 0x2e3c127415b8466)))) (q (q (q (w 0x1444342854b0c3e 0x11cc0be415f8882 0xd4400f819d033e 0x31c0b68c790b16) (w 0x178c30f867b0da2 0x4f456586691362 0x29542d6413d8156 0x242c342854b0c72)) (q (w 0x15c4141416d888a 0xf403e41718b26 0xa1c011417d8146 0xe941368af08307) (w 0x14f41eb8a2109fa 0x1df4111898c8333 0xd2c0bd83430aaa 0x95c0cc873d02aa))) (q (q (w 0xf5c13685930922 0x1cac3a0807d0816 0x1cc414b87350e52 0x5ee29e828707c6) (w 0x66657883af1155 0x140c3be82e50b39 0x20240cc8155181a 0xf5c0bd883f0f1a)) (q (w 0xa5c03e840b04da 0x60c043853d050e 0x8cc399417b8a7a 0x1cf439d821b0dca) (w 0x24b449d87288333 0x67639d8beb0d8e 0x13e4043855307e9 0x12dc06983a509fa)))))) (q (q (q (q (q (w 0x1074394807d1746 0x1cf41c88199033a 0x1cfc39d853d07ae 0xa740c841998e62) (w 0x67639e853d033a 0xbcc5d180db0849 0x6440cc872900fa 0x1cfc0ce841d0042)) (q (w 0xe4429e82910e62 0x54a0ccc73b0e7a 0x2fac363892d1276 0x21c0df83f482a7) (w 0xe9402784fd09f2 0xbcc1d98729096e 0x10e43938153083a 0x1cf40cc84170876))) (q (q (w 0x1cec39f872b0e82 0xf5c29e82910e62 0x152c13d856f1a4e 0x13e39f82270a7a) (w 0x1cec1c886f30e51 0x16ac24e82c882a7 0x54c20e80f71486 0xb9c49a80d30ce2)) (q (w 0x13c557873f044e 0x1cec39e83d70a7a 0xc34289844281ef 0x12dc31c867b074a) (w 0x1ca437986730cd6 0xf5c29e873f044e 0x54e39a81910e7a 0x5640e0807d1745)))) (q (q (q (w 0x1cfc29e815301d2 0x349a0a9c7290e7a 0x21c1fa81bf1882 0x10741d284fd09f2) (w 0x89c07b8153096e 0x14f40278aaf0e7e 0x1cec39e839107ae 0x2abc1ca8d2681ef)) (q (w 0x66420780f68333 0x14f439f8227009e 0x2c9c39440f787ae 0x89c0278199081e) (w 0x1ccc29e83d70e7e 0x78c1f5419d8e76 0x11545578191052e 0x3f41be41ab8332))) (q (q (w 0x3f622a8cef1486 0x66407b8d2308a9 0x14f4027873f044e 0x6d457641c787ae) (w 0x1f40a980e90712 0x674399840f0e52 0x6ac557819901fa 0x1cfc113804f01ee)) (q (w 0x1cc439e83d70a7a 0x75c394404f838e 0x1ec01f873b0e56 0x5640c8891b06ce) (w 0xb9c1c88ac10e82 0x172439e873f082a 0xfe39d804f126a 0xb2c16684e5099d))))) (q (q (q (q (w 0x2bdc20e822b058e 0x1cc4394807d01d2 0x244c06986e1007e 0x105429e83d705ce) (w 0x1cf439d804f0e7e 0x2abc1438d26807f 0x9b41488d2681ef 0x3de29e83d701ee)) (q (w 0xf5c5578a431a4d 0x2d9c69341538a7a 0x1be420e80d302a6 0xe445d180db0e4e) (w 0x13c39f84150e76 0x1ca439e80f700fa 0x11c16689708333 0x422023c53d0c56))) (q (q (w 0x13f426d808700c6 0x11c1d281eb09ee 0xf1419c854b0e6a 0x54c5b382530782) (w 0x2e8c06980db0e4e 0x1f437c841d0b2a 0x1cec1c8804f082a 0x3dc39f87290e7a)) (q (w 0x66414e8199007e 0x7040c8403f8a7a 0x1cfc29e803f008f 0x1ca40998494807f) (w 0x142c0db4109807e 0x270410981d1097e 0x366c2f483670c46 0x1f4074893b1572)))) (q (q (q (w 0xf7c1ec87410e52 0x3dc39884150e76 0x13c39e873f1906 0x2e8a07bc109007e) (w 0xdf41c4810985ca 0x1ca403e817902a7 0x4cc29e8045082a 0x1cf401f80f7083a)) (q (w 0x14f4023873f009e 0x4c32b403f8e7e 0x214c30b8023029e 0x14f40c187b8808f) (w 0x8c148803f07c6 0x13e01f853d07c6 0x224401f86dd0f19 0x13c43f89350b92))) (q (q (w 0x4ce14385c681ef 0x66602781838a7a 0x34c52c8a4308c9 0x3dc57b8825025e) (w 0xfc0cc88090156 0x9e207bc04f10fe 0x2ac0aa829f08f6 0xa4422388091622)) (q (w 0xe4431f8bbf0c3e 0x13c43f803f1122 0x14f407b8aaf0a96 0x128c20540f787ae) (w 0xfc1f1853d025f 0x3f207bc0f7026a 0x13c09940fd84f6 0x4ce29e80f7008a))))))) (q (q (q (q (q (q (w 0x1e3207ec0fd0959 0xa5c116883f039e 0x2fbc3c6415590fe 0x202443f89350b92) (w 0x4ce02781330333 0x676205829702f1 0x14f407b80450266 0x2ed4080842a81ef)) (q (w 0xda431781f50cea 0x93447786f911d2 0x228c41f840b014e 0x14f425181018f1a) (w 0x22441c883dd07ce 0x4ce027887f007e 0x13c29e82910305 0x319404983868307))) (q (q (w 0x34ac63a84b70ade 0x148c24f41ab82d6 0xa0404383a50442 0x11ac28184fb032e) (w 0x7ec3218171068a 0x2e8c0a6801d0832 0x290c17780d302c6 0x6ac45882670ece)) (q (w 0xf9c451853d07ae 0x29c448839107ba 0x21fc01f80f70f1a 0x60c4048133104a) (w 0x6845f74171809e 0x216c45584fd010e 0x1e3429e8c7710fe 0x20940c185c71012)))) (q (q (q (w 0x5c402780f70266 0x4cc14e883e8267 0x13c29e81710b8e 0x4be29e804f025e) (w 0x90408082651421 0x20940bc887f052e 0xf9c448853d008a 0x4bc027887f07ba)) (q (w 0x13fc1a24101807e 0x58c3218c85003a 0x310452181fb037e 0x28ac20c83d502f6) (w 0x5540a983890cd2 0x224445180f706fa 0x1e3405383dd07ce 0x3f4458887f007e))) (q (q (w 0xf5c29e80450202 0x1140bc812f009e 0x1140ce853d025e 0x79200ec53d025e) (w 0x153408f803f86da 0x208c1c683490296 0x333c35e878b113e 0xf441e9844b0862)) (q (w 0x199c2e4801d0bfa 0x116c48986d1126a 0x13e30b8ae90d82 0x16143c68015019d) (w 0x199c00e81410f06 0x13c00ac0a7126a 0x352027c61702b2 0x199c0a0807d05c2))))) (q (q (q (q (w 0x7402780cf926a 0x17f444f404f8c2e 0x37405582e101ab 0x185c027840b02b2) (w 0x13e49a8667003a 0x2bf448e82ab111d 0x223443f887d1076 0x742fe820481ef)) (q (w 0x740ac80f7002a 0x5649a86670b92 0x7400a80cf0045 0x8403080dc802b) (w 0x5409a840b02b2 0x247200ac01d009e 0x2c1c2a8404f8556 0xbcc02382730272))) (q (q (w 0x185c0a78bc310a6 0x334c20a890880c3 0x1843b140cf911e 0x185c3c4800901d6) (w 0x2e4207ec87d10fe 0x154413a88870192 0x2424166854b0132 0x1843b184170fe2)) (q (w 0x33c07e80090146 0x1474444861710fa 0x223443f81591076 0x8ac2a5862480c3) (w 0x6143ba89751666 0x192418580d3081e 0x24b455a86c1120e 0x1e6c3348663014e)))) (q (q (q (w 0x564457889f0282 0x32600e801500c2 0xe44483840f09d9 0x3f6488816e819f) (w 0x9d444c8d591721 0x226c080c9c909d6 0x47e092851d019e 0x1e0c04ac0951035)) (q (w 0x226c086858c825f 0x4bc28e80cf0267 0x183208fc159023e 0x742fe89e51362) (w 0x52e16a83288273 0x147409c88231142 0x49404a414f803a 0x7408f814f0f06))) (q (q (w 0x368c616409582b2 0x103c2758b4f01ce 0x9d411a848e81cf 0x1de4235810301ce) (w 0x39e3c581590f06 0x39c140896b0d39 0x39c0a5879c81cf 0x217c3c180330f2e)) (q (w 0x32404a80a702b2 0x25600e801500c2 0x402073c2d50fe1 0xb7c5954101803a) (w 0x404140858d112e 0x7428e80cf1136 0xa0416f86308203 0x1c04092865d010e)))))) (q (q (q (q (q (w 0x5403081590202 0x40604a80c9003a 0x2284505820b0db5 0x40e00e851d0272) (w 0x40c41e80cb109d 0x5403081590202 0x281a080c0c9003a 0x1e5411a8b911782)) (q (w 0x11b4484411f8012 0x1e5c08f810d14a2 0x28c05387830066 0x5403081590202) (w 0xce04a80c9003a 0xcc44883f70f19 0xce00e801500c2 0x20cc4ba822b05b5))) (q (q (w 0x61458488ef01a6 0x10c483892d0eea 0x5043cd80ab0cd2 0x8c00e889f102e) (w 0x2ec42c640618066 0x201c44d810d04ea 0x40c28e8023019e 0x25603e8023003a)) (q (w 0x117419d87a700e9 0x14e40fe840301d2 0x3261c889070c92 0x324403815b1045) (w 0x1e2c34f87808193 0x1d2064c0c90efe 0x1eac3ff88410c92 0x1d2080c783107a)))) (q (q (q (w 0x2064081c7d9118a 0x1b6a09cc64913ca 0x201c4508a0b0ff6 0x294434b41398272) (w 0x8409c877f0f16 0x25406482af0202 0x8c00a801d00fa 0x4ea030c0610066)) (q (w 0x1e34404807d15f2 0xce019801d00c2 0x279433480050199 0x29c0ac8891199e) (w 0x1e34457840b0252 0x5401981350186 0xbcc2144005803a 0x56400e80f6802b))) (q (q (w 0x1860538a208067 0x13c2c240338066 0xcc00e879b0f06 0x1adc10e403382b2) (w 0x175404d80c4812b 0xe2c1c9836d03f2 0xd241e8897f0882 0x177c4d5862f0cf6)) (q (w 0x17ac47486d715ea 0x2304419830b01d2 0x29c0758159109a 0x2e0a04dc79b113e) (w 0x1a4416b82cd02ba 0x543eb842911ca 0x1dd404d84d10012 0x22343cd80a701d6))))) (q (q (q (q (w 0x4ba04dc89f10ee 0x5640928783014e 0xe0c05240c98c2e 0x23ba066cc95014e) (w 0x4060f680f7968a 0xab401e805d022d 0x40202ec15918de 0x2e440f6882d014e)) (q (w 0x4a630b801d00ba 0x2963cb80a70149 0x147430b80cd0252 0x1745c840cd803a) (w 0x33444d83831132 0x3da066c01d0a3a 0x43434e8583014e 0x4cc28e8617014a))) (q (q (w 0x33600e851d019a 0x4be2ba84910519 0x740978b4505b9 0x11c450141338c2e) (w 0x20d42ba821d026b 0x39c3ce41399056 0x4e407b80e788da 0x39c42f41398c2e)) (q (w 0x4a2073c617014e 0x185c05281390266 0x32406680e70a3a 0x7400280330136) (w 0x226c5a28204814b 0x26c064851d014a 0xdba052c005003a 0x2b7c064c54b0712)))) (q (q (q (w 0x33620b80db1212 0x223c16684150fe1 0x3343b180150852 0x56441d887d0f12) (w 0x2a52066c4d10646 0x19a436d85470192 0x22a064c247039e 0x105c08f87f1059a)) (q (w 0x2400a8751021a 0x1d42045c0c90742 0x1fc41bc82cd0852 0x1e2c045846d0f3a) (w 0x33426883230192 0x6fc32e408b8012 0x1e4092808700e6 0x564052808b0e02))) (q (q (w 0x7400280330136 0x1ce31c83108067 0x2c92045c91300fd 0x26e48e89190b32) (w 0x87c0ac8c6f0559 0x3243c640a5848e 0x102405480368193 0x15741c583b107a2)) (q (w 0x209201bc26105aa 0x59436680370192 0x66c0e982610b86 0x218c59286670ce2) (w 0x224449a86651232 0x228c3df8005003a 0xcc41f88af10fe 0x29fc146403782b2)))))))) (q (q (q (q (q (q (q (w 0x29c47785eb11f2 0x22bc43f878d0153 0x11c43bd40cd9122 0x23bc4d785eb01cf) (w 0x229c3c680a701d2 0x174514411f90fe 0x74412811f019a 0x224401b88af000a)) (q (w 0x21fc00280c90066 0x564019883f115e 0x237a019c1590816 0x26c027808b0a3a) (w 0x227c0a1879a806f 0x26e01980230117 0xd41cd85570ff9 0xf44062838900ee))) (q (q (w 0x1784011801d00fa 0x7ec32d89350cce 0x199448c834f0762 0x244c1b686d10ea6) (w 0x1400e891d123e 0x2ec203bc09b0066 0x316055809b84a2 0x5cc23e8175119d)) (q (w 0x1e6c0748b010efa 0x7dc02640c9913e 0x18dc3be830d02e6 0x2e443cd82e301d2) (w 0x20cc05580c911ae 0x1400e889f102e 0x33601980770046 0x1e04094c0f500e9)))) (q (q (q (w 0x1ff43d3882704e2 0x1e5c0c381308267 0x43407b879c8273 0x8c09980950272) (w 0x9c000413b8606 0x39413c828b0bbe 0x266c4d886330fe2 0x1fc5da82d51612)) (q (w 0x3f408688a1168a 0x1e2c40388231136 0x1f409d87bb1126 0x8c066851d000a) (w 0x2afa09dc033003a 0x7407d83a3005a 0x105c16987f0805b 0x27dc0bc802d0ea2))) (q (q (w 0x3dc080879d0d3a 0xff40998139012a 0x33428e8303087a 0x4ec03b801d0046) (w 0xb6019807d000a 0xacc2ef80010fe1 0x9dc1458633004e 0x26c407281b904f2)) (q (w 0x2d1403f8b091336 0x201c411818b01fa 0xb43dd88930f16 0x1dc011801d00fa) (w 0xb609d80cd0066 0x57c33d8389073d 0x2ac064407f8882 0x32601188171066))))) (q (q (q (q (w 0x17ac36b80e7101d 0x1dfc47780e90152 0x1d4a054c8070ffa 0x3a42f5806d11f2) (w 0x11f437340cd91de 0x76409e80e788e2 0x1e3c64a81ed0f26 0x8c0548133019a)) (q (w 0x110400f800081fb 0x187c33d80c704f2 0x19a44d880e50bc6 0x61458b01177a) (w 0x404d80e7112d 0x1eec449878b1046 0x7403e80a901fa 0x1400e80c90046))) (q (q (w 0xbfa000c0770066 0x13420781850746 0x1dd433d844113ee 0x2374467821911d2) (w 0x13fc5c888ef01d6 0x20cc46b879b09f2 0x8c200fc89f109a 0x23bc5c885eb0432)) (q (w 0x1ffc3bf88110a12 0x33ba054c8070ffa 0x11b45d889f704b2 0x1e0c4ff81ed0d3a) (w 0x103c0548133019a 0x32612c8178818f 0x2ec436a84870099 0x22642c68b910432)))) (q (q (q (w 0x1fc063883d0316 0x7403e801f0152 0x1dc0198023000a 0x22a000c001005a) (w 0xcc011801d006e 0x9e40ef8086803f 0x18dc30e830d095e 0x21dc40b879b05c6)) (q (w 0x87409a880e805b 0x43440c812f0aea 0x147401188071026 0x25ec10e8096806f) (w 0x18cc31b88f90bbe 0x22cc3e3807480ef 0x21c0f6850301d6 0x4345f783a080eb))) (q (q (w 0x12bc317807711d2 0x8c04d807506e2 0xe24034408b855e 0x19a436d8b35149e) (w 0x1e2c611822b039e 0x1f401680370116 0x40118005003a 0x21a016c01f0066)) (q (w 0x23c5c8403798ba 0x2b44186406991ae 0x139c40c80770aea 0x14240758b910eb2) (w 0x200c403877f1022 0x1a403e8005003a 0xcc000802d003e 0x2d14273851880ef)))))) (q (q (q (q (q (w 0x25e09883a08117 0x22c5848a69010d 0x100404b8b451392 0x103c28e830309da) (w 0x8c5d88323082e 0x25e081879c8117 0x1884054cb451611 0x13b404584010d3a)) (q (w 0xabc20a8417012e 0x22e011807f081e 0x2d141a480b304c5 0x2cfc273828b0eca) (w 0x224c3dd840f02da 0x34c05440b390ae 0x2e440598a2b0412 0x215c3c5818b1132))) (q (q (w 0x1a403b807f0116 0x8c002801d00fa 0x7c01680330002 0x1e0c0108584803f) (w 0xcc011805905d2 0x1ffa016c01f0002 0x1ecc3cd40698a8a 0x205c426802111ca)) (q (w 0x24443bf40778046 0x74034821d00fa 0x22e00f80010066 0x210403c81290f05) (w 0x6fc68e40a98f56 0xabc00e807518ba 0x2ac04d80230156 0x1400e80770116)))) (q (q (q (w 0x7c00080330046 0x1c45c84075805a 0x1ffc408850900d2 0x239403888dc80d3) (w 0x235c01084f91722 0x8404b4077909a 0x1fc20a84170152 0x1d403480ab00ee)) (q (w 0xcc0118005003a 0xb400f8001055e 0x18c095814880d3 0x11a444d40758432) (w 0x225c28184fb010e 0x8c002801d018a 0xcc403889f10ae 0x10d403387ca80ef))) (q (q (w 0x28ac0f382190626 0x163403f8b911a32 0x8403b818b1132 0x227c403883d0156) (w 0x7c016806910ae 0x8c002801d0002 0x63c01a40018066 0x26c08f401f926a)) (q (w 0x2ac00f8891104a 0x1e32016c8090046 0xc4455883f01ee 0xb44548a2909f2) (w 0x2ac00f8891104a 0xda016c0231012 0xd60118251020a 0x140c04389e1095d))))) (q (q (q (q (w 0x8c3c68035114e 0x79a01ac80910b6 0x13ec04388ab00ea 0x20fc04d88a70a06) (w 0x22bc404801f006a 0x1ec201ac01d0046 0x1e344488767168a 0x8240338162806f)) (q (w 0x22ac41f878d006e 0x22a451484f90062 0x2ac00f802d006a 0x442d88af1012) (w 0xcc0118005003a 0x7400f81150003 0x8c06e80ab000a 0xb600080c30066))) (q (q (w 0x13ec043810b1155 0x26c45340358a06 0x7c08e840b006a 0x37401688af0156) (w 0x1401980230002 0xc42054035803a 0x22bc01a801f1452 0x406e80ab005a)) (q (w 0x7400280330046 0x1cec067874c8003 0xb60008005803a 0x124428789650e91) (w 0x17ac57a88f90b16 0xce4d188ef01d2 0x63200ac0090029 0x8ac0d982770a96)))) (q (q (q (w 0x1b406989750592 0x1ccc17980150e62 0x1ce43a0802d0066 0x3ac39387350e9a) (w 0xb6000801d0e7a 0x1d3c01ac9110439 0x439e801d005a 0x14740868748805b)) (q (w 0x439a874d003a 0x8a434d8614806f 0x105457e83910a9a 0x87433d8a331362) (w 0x1c9c01582d680d3 0x1a404a83790e66 0x28c03e80370e9e 0x7439f81a3005a))) (q (q (w 0x12ec3a6873b0e56 0x439e87290e6a 0x26ac17683d08057 0x17ac016c8f91302) (w 0x1ca403e8032806f 0x5643a6801d0e7a 0xac01087330e7e 0x150400f40338002)) (q (w 0xe437e82f9034e 0xcc08e873d00fa 0x1cc439d874d003a 0xce000802b02b2) (w 0x48408e81a70df9 0x1d3439580690a82 0x1f4019874f0976 0x7439f80430e4e))))))) (q (q (q (q (q (q (w 0x1cc439e873b0e52 0xe6000802b02b2 0x162c529850f0e91 0x6a4369867d16e6) (w 0xbd43998d27010a 0x7c0d382cd05d6 0xe401a811d0dfa 0x1ca403e80430e4e)) (q (w 0xcc3a7873f0e7a 0x7401581590e62 0xae000873b0e9a 0x1cf40d180050e7d) (w 0xaa450d40058002 0x5f41564033926a 0x2e443a4874513ee 0x1401984f909fe))) (q (q (w 0x7439f81a30e7a 0x1d1c39d872b0e82 0x4394802b0e6a 0x87425a867c800b) (w 0x1cf41c88033882a 0xac3a3873b003a 0x68c000874d0a9a 0x1cd4002874f0e7e)) (q (w 0x7402740058002 0x1cd40d1873f0e9a 0x5402e40358002 0x5601580010e72) (w 0x1cc406684e70e65 0x740758727002a 0x1cfc002874d0e72 0x1ca439e87350346)))) (q (q (q (w 0xd427f87451722 0x56000802b0e8e 0x28c03e80a51371 0x13fc5c88745002a) (w 0x40158747006a 0x2fbc3984015800a 0x13fc4968745021e 0x1ca410e8afd0d0a)) (q (w 0x1d1c39d801d0e7a 0x543a780050056 0x644000873f0002 0x150439e40058002) (w 0x403e873b003a 0x1d1200ac00502b2 0x1d3400e84ff1762 0xac13a87310e8e))) (q (q (w 0x140ac800100fa 0x56424a4015802a 0xd60008729000a 0x1d3401080cd0e65) (w 0x7439f807d002a 0x564398873d0e52 0x1cca01cc001000a 0x874038868517f6)) (q (w 0x1ca403e80390e9e 0x2e443a4873d0e7e 0x1d1c00e803509f2 0x140ac80010056) (w 0x1d3400e801e806b 0x400a87310e76 0x560028159066e 0x13e45c8810b0e91))))) (q (q (q (q (w 0x40158747002a 0xd408e800502b2 0x11a000c0010e52 0x105c5dc87630522) (w 0x21f448e8365081e 0x185c0118001003a 0x87443f400590fe 0x24d44bd888f003a)) (q (w 0x16030800510fa 0xaf200ac2870001 0xae17f8017017e 0xd641180cb1069) (w 0x41b282870055 0x2015c0010522 0xae0158039825a 0xfdc40380ad1045))) (q (q (w 0xe2457d4047814e 0x11c053805d822e 0x18600e86170056 0x26ac1e88389022d) (w 0x184151406d803a 0x185c0158047008a 0x118a015c001003a 0x541488017017e)) (q (w 0x241a023c00106ca 0x229c44b826f05b2 0x34c42818bab10ce 0xaa030c08711ce) (w 0x24c0154047808e 0x12942fe818a80e3 0x2ad42f581131356 0x740388a4301a6)))) (q (q (q (w 0xcdc01180050002 0x3172038c02b008e 0x54203ac42719de 0x1d413a8c0707ee) (w 0xac000801d00e2 0x2038c0470046 0x8940ed407796da 0x16c03b8173004a)) (q (w 0x11c00084a512b2 0xfdc3da402582d6 0x21c01280778046 0x9600e8005008e) (w 0x126406083f70119 0x1c40438077004a 0x8c0028001003a 0x1632012c047066e))) (q (q (w 0x1400e8c5d07ee 0xa0402380230056 0x941408061004a 0x8c0028001003a) (w 0x2ad2002c047066e 0xf44334892d05ca 0x400e837d0712 0x17aa012c3370046)) (q (w 0x9415140478fbe 0x14022802b0072 0x190c0cf40058002 0x199c30a834900ae) (w 0x9649a891d123e 0x187c2648d1b0f01 0x1f459a89070cd2 0xe443c682870efe)))))) (q (q (q (q (q (w 0xa44616402b8f12 0x65413c40398002 0xc241868d1b04ee 0x19a420a86390c3e) (w 0x1f459a89070c92 0xe4401580390efe 0x1de43c1878b0f1a 0x400e87890f1e)) (q (w 0x2904329402b800a 0x400e891d081e 0x1e3400e8afd0f3a 0xe6000804502f2) (w 0x1f410e806d0cfd 0x5e402980150f3a 0x4022878d003a 0x1e2c01c83a10f12))) (q (q (w 0x102c00287830056 0x1504510878a800b 0xe657e806e8057 0x1f4011801d0055) (w 0x103c064405382b2 0x74010859d123a 0x4029804502b2 0xe4174878a80a7)) (q (w 0x564011801d00b2 0x5640cc800500a6 0xa5c6144039800a 0x74010800105a2) (w 0x1f464881590046 0x414e800102b2 0x15e14b800080a7 0x21c233821102a1)))) (q (q (q (w 0x71402b80530f6a 0xd441240538002 0x1e342f28906806b 0x1f4011801d07ee) (w 0x1401c805302b2 0x14e02b80048073 0x414e803902a2 0x15c0bc4039800a)) (q (w 0x5e202bc001008a 0x401c804500a6 0x40e084a28073 0x1d3a002c039000a) (w 0x241c20784150ca6 0x4135801500fa 0x74002873d0e76 0xa4403e8afa802b))) (q (q (w 0x1ca439d8001003a 0x540028d27000a 0x64439f873d0722 0x1f200ac0050e76) (w 0x7fa01cc001050e 0x349a029c19f01da 0xe402e4059800a 0x1cec00e872900b2)) (q (w 0x5402280050322 0x843a740158002 0x241c16884150e66 0x70403e873d0e76) (w 0x1cfc000801d0e52 0x600a8159000a 0x600080570029 0x1e2408c80a30901))))) (q (q (q (q (w 0x1600080230c2e 0x464051862d1ab1 0x5600080030722 0x5400ecbef1379) (w 0x2ba436089350b92 0x172400284f31376 0x17240024015926a 0x2a644044005926a)) (q (w 0xf41f289b88043 0xe60008003051e 0x2dc40380250041 0x2ba4360845b007b) (w 0x1e34012878a80af 0xac051803900ae 0x2ba4360800508b6 0x2fba002c01508d6))) (q (q (w 0xa4c0004015806e 0x224201cc005006f 0x158436740579202 0x172408380d30c0e) (w 0x101a02cc0b7126a 0x7fc03d819f06be 0x16440880ed03aa 0x6ec3d1880907be)) (q (w 0xf2405b80af016a 0xc150845b1442 0x24d433880050002 0xe40118ae90d82) (w 0x116c01e802a80bb 0x8c57486c100ba 0x80201cc46b0072 0x2fac2a58af100c6)))) (q (q (q (w 0x2ba436087890f02 0x51c295403d8f16 0x131c521405d894a 0xf461680618f12) (w 0xf5c15080370efe 0x1e343c4878b004a 0x400180390f1e 0x2002c00508d6)) (q (w 0x15ec0024025856e 0xe647583aa800b 0x120201ec62f0979 0x18e0008617071e) (w 0x165a036cdbd0001 0x20ca037c06d037e 0x2c3a038c5f10a3a 0x19c0df81270a36))) (q (q (w 0xa14037816100e2 0x624504812500ca 0xc06b80010006 0x33c41a406f8002) (w 0x1e9c3fe8069016e 0x208c2f888331036 0x103c0bb40718046 0x201c3d1822900d2)) (q (w 0x5203bc3e10976 0xdd440c4015816e 0x8a4034840f0dde 0xf8400a88070f46) (w 0x12ec03881bf0112 0x8c23580010006 0x33c01a401580de 0x20cc40d87fd016e))))))))) (q (q (q (q (q (q (q (q (w 0xd601188230be2 0x34c07784df1745 0x1a4406d8ba280e3 0x1c405c8d250eea) (w 0x2243f58ccd047e 0xf8405b839110ee 0x400189bd09e6 0x312c56f40718046)) (q (w 0x8fc69280d301de 0x1ec3f58c4080f7 0x313c01a89f700e2 0x4001801504ea) (w 0x8c40383911006 0x33e4019407b80de 0x206403d83fe8067 0x201c40883910066))) (q (q (w 0xd44fb80710046 0xc00a8275189e 0x35203dc06f0002 0x2fba016c9ab005a) (w 0x1ec05b802d0bd6 0x313c01189f700e2 0x4001801504ea 0x235a038c06f006a)) (q (w 0x1ee23f83e109f2 0x62c160839115f6 0x1bc011801500e2 0x33bc2474015800a) (w 0x6240008285051e 0x2e8a037c0010006 0xe4407488c1033e 0x13cc1f083df016e)))) (q (q (q (w 0x205a038c2b5137a 0x12f4450407780ee 0xb441e8633176a 0x1f615a80b705a2) (w 0xffc03fc2150a49 0x1414038807d00ee 0x400181d90976 0x5403782b508d6)) (q (w 0x24ea038c507000a 0x2dc023c233008e 0x1de15a89bd09e6 0xcc3ac80fb1031) (w 0x200c408839101be 0x3ec4504033900e 0x215c3198bb50096 0x2dc168802d107a))) (q (q (w 0xb615a82af0066 0x2dc1688bb1113d 0x1dc605802d07fe 0xc038827513ee) (w 0x5403782b50002 0xe442238040805b 0x26f427980770466 0xad4000800303b2)) (q (w 0x1ffc28e88128067 0xd7444d404b902e 0x21e44f8071907a 0xcc02580b705a2) (w 0x5403782b50976 0xb440c5404b805a 0xb4025807b0582 0x1400a82b500de))))) (q (q (q (q (w 0xb601c8bee802b 0xb4412803305a1 0x224400080030976 0xb643f8809016e) (w 0x3ec2748a1501c5 0xce42d88911a56 0x58c16180b902d1 0x22c42a686450ece)) (q (w 0x216c00080030066 0x202405b88910722 0xb42019c5c710fe 0x302c019882500ee) (w 0x313c27c88ab13ee 0x2dc01682751152 0x224441f806f1012 0xc00a887f115e))) (q (q (w 0x200ac0050002 0xa84614802d8532 0x24c03a40338002 0x400180150066) (w 0xdc01683fe8073 0x1f7a025c0010542 0x24ec02085eb088e 0x1be11980b70722)) (q (w 0xdc011815b0095 0x142201cc0150072 0x34a2025c05b00ba 0x24cc5d14075805a) (w 0x2c203bc0d301e2 0x1d427c80771486 0x301c627805d0d32 0xe402580b704ea)))) (q (q (q (w 0x5401b80230722 0x1760008003000a 0xe4402e83d715f5 0x8c01c804b016e) (w 0xc0028015006e 0x27340c5404b8002 0x5401c82750096 0x2734455404b800a)) (q (w 0x1402588a909f2 0x12e00a803904ea 0x142416080470315 0x2734023c2750046) (w 0xdc01c82750096 0x30b200ac005002a 0x14743cb807f169e 0x12ec114840f08da))) (q (q (w 0x1de423580010006 0x1e241f0878b0f06 0x19fa01bc0150f1a 0x105c63c8489130a) (w 0x5a407780b88073 0x1d4411b88c9185a 0x1e243c387810072 0x27fc4fb8c4f0f16)) (q (w 0x24545f9403984ea 0x12243bf84910b16 0xe42478173046a 0x1e6c1f0803704ea) (w 0x1e3400280010006 0x2002c0150f12 0x15ec00a800517b2 0x560318022800b)))))) (q (q (q (q (q (w 0x4142828f06d5 0xdc0d28ccc806f 0x1b201cc001050a 0x2025c001050a) (w 0xb543d5405d8cc2 0xf842a680690c76 0x1740d2803680c7 0x1b61cb800080bb)) (q (w 0x403182930071 0xe600a806d0096 0xa1401b81a50b8d 0x12ec4b5805d0072) (w 0xc0028281054e 0xa044b540378002 0xd43c04039800a 0x1e6c05b827c806b))) (q (q (w 0x12e4de83e10576 0x3a403e8c5115bd 0x1e6c034879c80bb 0xe44025805d0ef2) (w 0x1f4403404b8976 0xd4025878b09e6 0x1414082a7002a 0xe401b80010006)) (q (w 0x10423b8af68097 0x10611980b7029a 0x3a41c888d11032 0x19cc19f87fe80bb) (w 0x105413e86f3016e 0x400181d900ba 0x1761c884bb000a 0xa9c00a82a10562)))) (q (q (q (w 0x400180050502 0x6400d84dc80c7 0x317401b400f801e 0x400180050502) (w 0x18c14c81508037 0xe402580330542 0x102019c01b0002 0x229c41288090722)) (q (w 0xcc448878d00ae 0xa9c00a84bb03b2 0x400180050502 0x40018c5d0036) (w 0x200dc0050502 0xa142508033851e 0x2dc4d140378002 0x1e6c467803989f6))) (q (q (w 0x1064de83e108fe 0x1e0c3cd851d0f2d 0x204c27d81068097 0x3a41688679016e) (w 0xd404380410096 0x6c01b82a7002a 0x400180050502 0x1e042ed8d9c80af)) (q (w 0x204c27d8d8680c7 0x4dc2f44069901e 0x174034893b016e 0x541c8803701d2) (w 0x1414082a70036 0xac202ec0010006 0x13ec15f854b155e 0x1e4c3bf87970466))))) (q (q (q (q (w 0x541c8803700ba 0x1414082a70036 0xb4202ec0010006 0x13ec0f04069816e) (w 0x1e4c3cb846d0f3a 0x135c27780690f06 0x1741eb805b085e 0xa9c00a800f00c6)) (q (w 0x14140801b006e 0x3e02b80010006 0x226c0dd84fb1441 0xdc007878b112e) (w 0x3e00282810036 0x209445580391011 0x3c448878d114e 0x6c01b82a7002a))) (q (q (w 0x400180050502 0xa04000800318ba 0x2d40ff400f800a 0xa1464e401b815e) (w 0xa1400040378002 0x4c00b85688073 0xe402bc0010006 0xcc24d89350b92)) (q (w 0x34a202dc0010006 0xdc02d84ff0072 0xce019800f000a 0x22200ac0650029) (w 0xf8414986b3037a 0xde00084810176 0xdc01580650cbd 0x19c24080a30176)))) (q (q (q (w 0x560008003002a 0x120405181190f19 0x65c49a85c90002 0x3c0028033002a) (w 0xce10a84c0802b 0x13cc3cd893d1099 0x8c1f08035137a 0x16e13f8000806f)) (q (w 0x1724000829900ad 0xdc1508067126a 0x172400a80010006 0x299c0e14037926a) (w 0x1401a86a30892 0x18bc02b8299001e 0x2ba436085c91226 0x199c10683cd0cf2))) (q (q (w 0x7dc011802b126a 0x5401b803306c2 0x3c02d81cb000a 0xc03380010006) (w 0x13fc46b40338002 0x13fc4084035919e 0xde34e8679016e 0xf8429d813f0069)) (q (w 0xdc168827d07ae 0x8c2c1858d0d3a 0x5400780050066 0x15e07c88908067) (w 0x65c20d8ae90d82 0x1401988251012 0xce00a8023001e 0x16e3c986791441))))))) (q (q (q (q (q (q (w 0x24d42e4801d0045 0x3b412b8006803b 0x1e8c40883ff06e6 0x6ec05b80af016a) (w 0x741508a210792 0x19c415780230002 0x1e57486c1126a 0x1e2c3cd806115c1)) (q (w 0x8c00083e1000e 0x1e8c0298810800f 0x8c60d81bb015e 0x2872029c6710cce) (w 0x14c3c1846d0d26 0x103c1a08343079a 0x1c015891d041a 0x54011845b00b6))) (q (q (w 0x1b0449a86670066 0x1e007800515d2 0x1c02ec0210f19 0x3272003c0150046) (w 0x14ec27f84150212 0xd4150813f00ea 0xcc00083d707c2 0xe4401b869d032e)) (q (w 0x14003800f0b1a 0xe4457d80150046 0x1c2c6869d006e 0x3c00280150046) (w 0x1b040508458800f 0x20b2019c62115d2 0x22644088847127a 0x3b43d1801a806b)))) (q (q (q (w 0x3e459389a3033e 0x112422d839100c6 0xd41ed802300b6 0x1b0449a86710b92) (w 0x54310802315d2 0x6e002800f000e 0x1dfc50780f90f01 0x247a01ac0230f16)) (q (w 0xd400d83df0702 0x2ba4360805b0066 0x3c00280070c42 0x209200dc0150046) (w 0x6c404841b00ae 0x1c3108ae90d82 0x54011800f000a 0x12441e58a208037))) (q (q (w 0xf5c4cb8a8f0b26 0x201c2a585308067 0x7454c86ed0066 0x760118ae90d82) (w 0x2efc2a58aaf1859 0x283c3cd839100c2 0xf5c1f0801d0f16 0x1884011805b0036)) (q (w 0x1400a800f000e 0x8bc152830c8037 0x1dfc3cb87610822 0x14c3c587790f06) (w 0x8341a08343079a 0x6c015891d123e 0x244c317845b00b6 0x2ba436089350cce))))) (q (q (q (q (w 0x3c00280070c42 0x8c02e80150046 0x3c0038621002a 0x20d2002c57b000a) (w 0x1e45088191276 0x2007cdab0045 0x56002815916de 0x1bc14a829b1851)) (q (w 0x8c0ec8001002a 0x317200ac00502b2 0x6e00280010eee 0x5414a829b02a1) (w 0x12ec00280010036 0x15ac00b80bc802b 0x6e01280010536 0x200ac005002a))) (q (q (w 0xae002801d852a 0x27dc002821906d6 0x56402386988067 0x3c06c4035800a) (w 0x1400a8159006a 0xac0ab400f8066 0xbac232844c8067 0x5640008033052a)) (q (w 0x6042474033800a 0x9d40078033006b 0x4018809f002a 0x40018015000a) (w 0xac14d836a801f 0x400180050432 0x204c27d880e802b 0x268c02c833c8057)))) (q (q (q (w 0x5c00683ff0722 0x158c0a880131852 0x56401182950536 0x4001800f000a) (w 0xa6c019400d802a 0x4002801b001a 0x340148004801b 0xa6441940058002)) (q (w 0x3600087fd04e2 0x185c3ac825b0235 0x1dd41f080cc801f 0x140078123016e) (w 0x48c3b2400f8c2e 0x48c3b34013900e 0x185c009800f1012 0xe40068299001f))) (q (q (w 0x5e2006c0790002 0x4e0028001051e 0x9c44194015801a 0x5403c800f0ffa) (w 0x561678770801f 0x140068111001d 0x3e01c8012801b 0x7a009c00502f1)) (q (w 0x1ff441985f1016e 0x5e6c38617000a 0x201c0dd806b1045 0x27200bc017107a) (w 0x2dc00283a3081e 0x57c242867a8037 0x6c41a8415043a 0x185c05b8833000a)))))) (q (q (q (q (q (w 0x1fc10a804c803f 0x4e400f8c290302 0x206c41985f106ba 0x400188250ffa) (w 0x14006800f0c2e 0x129c0f8848c803f 0xe8c12180fb08aa 0xb540424029800a)) (q (w 0x17a401482bb0063 0xc00289bd127a 0x125c47240338002 0xc40034037800a) (w 0x14342867d125a 0x23140d840078c2e 0x1c018c21d1032 0xc0198029006e))) (q (q (w 0x185c002843d0002 0x874427403381d2 0xf8447480290cf6 0xcc3ff884d1276) (w 0x10f430b80010006 0xd8c3484033800a 0x5a44f386f3047a 0xa9c2f48c4f0712)) (q (w 0xf8449e8251005e 0xc00289bd00f6 0x157c070402f8002 0x141d182fb0486) (w 0x4c41ae80368073 0x1421e8617005e 0x5fc49d402f81d2 0x213c3ff884d082a)))) (q (q (q (w 0xcc01c802f008f 0xe2017c0170c2e 0x2dc37f88b10052 0xc017883f1012) (w 0x1421e86170002 0xb5404285e88053 0x144de82bb127a 0xbc0188036805f)) (q (w 0x3a430b8005000e 0x5e2003c617008e 0xffa017c00513ee 0x142848251006a) (w 0x94401a81788063 0xd744234033800a 0x1ec09884f911ae 0x4001802f0066))) (q (q (w 0x3a400b80050c2e 0x13e445440358052 0xd401788ab0066 0x4001801f0052) (w 0x5e006800f002e 0x11141a480270101 0x25ec1e98c1b04f2 0xeb421080e51336)) (q (w 0x2e14041862f0c6e 0xba00fc2d5176a 0x226c00f88a10036 0x208c44f84f306ba) (w 0x224c44888070376 0xc00b883d0f76 0x3c30b800d0002 0x306c2008c78802f))))) (q (q (q (q (w 0x6c42fc86690d0a 0x209c41985f1016e 0x185c00288250ffa 0x135427581928037) (w 0x90c22a84d30d76 0x140b583a305f6 0x5e2013c0010006 0x2c5a014c00504aa)) (q (w 0xae40788170056 0x18c427d835d119d 0x4c401580b71346 0x1c01380290082) (w 0x1400680010006 0x6c07480170c2e 0xf44554007801e 0x1bfc27d88e91162))) (q (q (w 0x840cb80b71276 0x1c41f8809114e 0x5c00786170036 0xd241d3803e800f) (w 0xf4c60d844518f2 0x7c2fc86690d0a 0x6ec411889f09e6 0x1eec4498891100e)) (q (w 0x3d430b8007107a 0x5e2003c00f001a 0x1c0028045005a 0xae2003c0010ae6) (w 0x1e343c182d3082e 0x14ac0398684801b 0x3ec20784a70882 0x1e7400687510746)))) (q (q (q (w 0x1e0c002804b012a 0x1e343cd83e10f0e 0x3c017804a801f 0x1e043c580010006) (w 0x1e3430b879b07c2 0xe8458b400f800e 0x26434e40178f2e 0xa4121804f05f6)) (q (w 0x3404a87510f3a 0xc0078793002e 0x1e2c3c180050002 0x185c3cd83e10f02) (w 0x42b980070f1a 0x1c616802d001b 0x1e002800d008a 0x10c0c5400d803a))) (q (q (w 0xc4007c01500f6 0x5e14d8178802b 0x1c0008005001a 0x2ec032830e800f) (w 0x134400482891a3a 0x2600280010312 0xbc412181af0ab1 0x1dd2006c0050092)) (q (w 0xf84496879b0f62 0x247431f84f3137a 0x144003401b8046 0x27dc0ab801f800a) (w 0x9e00380010006 0x6c1d0800f0ac9 0x8c0b5800d1456 0x1400380090ace)))))))) (q (q (q (q (w 0x8a006c0010006 0x1c0048567002a 0x3e0008003000a 0x24cc21c843708dd) (w 0x244c29a801b0cf6 0x159c01180ff001e 0x400180070012 0x1401d8027001a)) (q (w 0xc8c18a400d804a 0x34003804905de 0x5e40008003000a 0x4001800513ee) (w 0xbbc0688314801f 0x4c002846b02d6 0x23c02a8070802b 0x9460f806708ea))) (q (q (w 0x159c00a81811412 0x24011800d001e 0x1c0008003000a 0x3e0008299001b) (w 0x3400780050221 0x24403280f2801b 0x1aec0a287a1049e 0x3e0028049045a)) (q (w 0x145435d40158026 0x93a00dc00509a2 0x277c18080910b4a 0x17140b384c504d2) (w 0xc8c35d81bf00ce 0x54032800f000a 0x197c24581668047 0x169417b4027800a)))) (q (q (w 0x92c16282450c06 0x31740328067004e 0x19c0b34029800a 0xb12015c0010006) (w 0x1884245802b1482 0x8c62e80110052 0x1e4007801500ca 0x400180050076)) (w 0xa007c00d000e 0x460038001002a 0x34002800f008a 0x1f)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,152),(1,1425561),(2,115),(3,186),(4,127006143865007),(6,15503720545),(7,12886179937),(8,15436415132),(9,1474728),(11,106114952929394),(13,1035930730914767017),(14,1581237),(15,1482908),(16,6715110291571684409375),(17,8486524696587473903772),(18,145),(19,70730646791995761963909254),(29,12886179873),(34,16711491698),(36,124257364779122),(47,5111761502069761637371866501816416),(171,102816418168988),(188,12080971890),(203,128658296397920),(214,8486524694388450672815),(238,11342651425),(278,102816485367922),(293,102816350888050),(379,9298276030114096889970),(394,7158183480145334214770),(570,76471716269595242729095282),(610,581890458266250536891381235826),(691,1058472918575865970),(861,15705358563),(984,86441553801710807428620317),(1003,1022419930287661190),(1140,3383583),(1275,132506654728361),(1582,129207784399023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2076534 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x12411682ef0359 0x3c0bc8015800a 0x40018007001a 0x1f5c2624029800a) (w 0xae19186bb00ce 0xac62e8067004d 0x34007802900ca 0x40018005000e)) (q (w 0x92c23a82f6804f 0xac013800b0032 0x14014804500ca 0x1c006800f002a) (w 0x1c52005c0010006 0x94455830d041e 0x18bc00f815713ee 0x1d9c01d87b111d2))) (q (q (w 0x1e34448883f10fe 0xc00380091012 0xc52004c00b0002 0x1c002885b05de) (w 0x2400580010006 0x11d402f400d8026 0x27dc03388af0ace 0xc004800d008a)) (q (w 0x2c42d80070002 0x65c0104009800a 0x44011801b18ba 0x1c00080030076) (w 0x2c43f80090f1a 0x1c00a8012801b 0x82007c0010006 0xac62e819703ba)))) (q (q (w 0x34007801b00ca 0xc002878d0012 0x2c43f80070002 0x400b801d0007) (w 0x3000a 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h59 h61 h64 h86 h92 h99 h101 h103 h104 h119
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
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
  have good : Claims4 f s2076534 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4036,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1190,Z2283,Z3517⟩,⟨⟨(R u1 Z424 1),(R Z4116 u107 107),(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1393 u95 95) u123 123),(R Z2616 u59 59),Z3762⟩,⟨Z713,(R Z1552 u86 86),(R u63 Z2821 63),Z3898⟩,⟨Z950,Z2028,Z3085,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4054 u107 107),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1227,Z2343,Z3589⟩,⟨⟨Z498,(R Z4132 u109 109),Z498,Z498⟩,(R u92 Z1440 92),Z2671,Z3803⟩,⟨Z779,(R u98 (R u65 Z1694 65) 98),(R Z2883 u64 64),Z3915⟩,⟨(R u92 (R u82 Z998 82) 92),(R (R Z2116 u107 107) u109 109),(R (R Z3201 u61 61) u64 64),Z3982⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4071,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1268,(R (R Z2458 u47 47) u64 64),Z3635⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4149,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,Z1478,Z2704,Z3835⟩,⟨Z814,Z1754,(R (R Z2959 u123 123) u125 125),Z3932⟩,⟨Z1065,(R u98 Z2160 98),Z3327,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u103 (R u71 Z333 71) 103),Z4089,(R u103 (R u71 Z333 71) 103),(R u103 (R u71 Z333 71) 103)⟩,(R u18 Z1306 18),(R u34 (R u18 Z2561 18) 34),Z3716⟩,⟨⟨Z630,Z4165,Z630,Z630⟩,Z1513,Z2755,Z3873⟩,⟨(R u18 Z891 18),Z1872,Z2992,Z3948⟩,⟨Z1142,Z2229,Z3437,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4041 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1197,(R (R Z2299 u47 47) u61 61),Z3539⟩,⟨⟨(R u65 Z443 65),(R Z4120 u107 107),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1425 92),(R (R (R Z2641 u99 99) u119 119) u123 123),Z3767⟩,⟨Z719,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2860,Z3902⟩,⟨Z961,Z2064,(R (R Z3095 u28 28) u59 59),(R (R Z3970 u79 79) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4058,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1234 u86 86),Z2354,Z3596⟩,⟨⟨Z521,(R Z4136 u112 112),Z521,Z521⟩,(R u92 Z1444 92),Z2680,Z3816⟩,⟨Z783,(R u34 Z1719 34),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z3919 u79 79)⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u34 Z2125 34),(R (R Z3224 u125 125) u128 128),Z3986⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4075,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1277,Z2499,Z3642⟩,⟨⟨(R Z591 u28 28),Z4153,(R Z591 u28 28),(R Z591 u28 28)⟩,(R (R Z1497 u95 95) u125 125),Z2716,Z3847⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1800 34),(R (R Z2964 u123 123) u125 125),Z3936⟩,⟨(R Z1072 u86 86),Z2174,Z3337,Z4006⟩⟩,⟨⟨⟨Z353,Z4093,Z353,Z353⟩,(R u82 Z1323 82),(R u98 (R u82 Z2587 82) 98),Z3724⟩,⟨Z634,Z1527,Z2779,Z3878⟩,⟨(R u82 Z903 82),(R u34 Z1910 34),Z2998,Z3953⟩,⟨(R (R Z1154 u7 7) u31 31),Z2233,Z3462,(R Z4024 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4045,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1213,Z2330,Z3559⟩,⟨⟨(R u65 Z450 65),(R (R Z4124 u109 109) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1429 92),Z2647,Z3774⟩,⟨Z723,(R u92 Z1644 92),Z2866,(R Z3907 u107 107)⟩,⟨Z967,Z2076,(R u92 Z3113 92),(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z159,Z4062,Z159,Z159⟩,Z1247,(R (R Z2376 u109 109) u112 112),Z3615⟩,⟨⟨Z528,(R Z4140 u112 112),Z528,Z528⟩,Z1452,Z2691,Z3821⟩,⟨Z787,(R u98 Z1732 98),(R (R Z2933 u59 59) u61 61),Z3923⟩,⟨Z1038,(R u34 Z2134 34),(R Z3229 u128 128),Z3990⟩⟩,⟨⟨⟨Z249,(R Z4081 u107 107),Z249,Z249⟩,Z1285,Z2525,Z3661⟩,⟨⟨Z613,Z4157,Z613,Z613⟩,Z1502,(R Z2725 u61 61),Z3858⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1812 34),Z2969,(R Z3940 u79 79)⟩,⟨(R u18 Z1083 18),(R (R Z2193 u47 47) u59 59),Z3366,Z4010⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4097,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1341,Z2600,Z3739⟩,⟨Z652,Z1533,Z2793,Z3882⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),(R u34 Z1918 34),Z3007,Z3957⟩,⟨(R u71 Z1161 71),Z2241,Z3467,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4049,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1217,Z2337,Z3575⟩,⟨⟨Z472,(R Z4128 u109 109),Z472,Z472⟩,(R u92 Z1436 92),Z2656,Z3792⟩,⟨(R (R (R Z749 u7 7) u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2875,Z3911⟩,⟨(R u18 Z982 18),Z2088,Z3196,(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z185,Z4066,Z185,Z185⟩,Z1260,Z2446,Z3619⟩,⟨⟨Z534,Z4145,Z534,Z534⟩,(R (R Z1469 u31 31) u61 61),Z2699,Z3829⟩,⟨Z793,(R u98 Z1739 98),Z2946,Z3927⟩,⟨Z1046,(R u98 Z2148 98),Z3321,(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),(R Z4085 u112 112),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R u18 Z1293 18),Z2541,Z3690⟩,⟨⟨Z621,Z4161,Z621,Z621⟩,Z1507,(R (R Z2748 u119 119) u125 125),Z3863⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1840 98),Z2978,Z3944⟩,⟨Z1129,Z2224,Z3427,Z4015⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4101,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2607,Z3756⟩,⟨Z694,Z1542,(R u63 Z2808 63),Z3886⟩,⟨Z934,(R u98 Z1950 98),Z3015,(R Z3961 u79 79)⟩,⟨Z1184,(R (R Z2270 u107 107) u112 112),Z3493,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4037,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1191,Z2285,Z3524⟩,⟨⟨(R u1 Z426 1),(R Z4117 u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u92 Z1421 92),(R Z2619 u59 59),Z3763⟩,⟨Z715,Z1606,(R u63 Z2824 63),Z3899⟩,⟨Z952,Z2029,(R (R Z3092 u59 59) u64 64),(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4055 u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1228,Z2344,Z3591⟩,⟨⟨Z512,(R Z4133 u112 112),Z512,Z512⟩,(R u92 Z1441 92),Z2673,Z3806⟩,⟨Z780,(R u98 (R u65 Z1695 65) 98),Z2898,Z3916⟩,⟨(R u82 Z1000 82),Z2117,Z3220,Z3983⟩⟩,⟨⟨⟨(R Z218 u7 7),Z4072,(R Z218 u7 7),(R Z218 u7 7)⟩,Z1271,(R (R Z2459 u47 47) u64 64),Z3637⟩,⟨⟨Z565,Z4150,Z565,Z565⟩,Z1490,Z2706,Z3837⟩,⟨Z815,Z1766,(R (R Z2960 u123 123) u125 125),Z3933⟩,⟨Z1069,(R u98 Z2161 98),Z3328,Z4003⟩⟩,⟨⟨⟨(R u103 (R u71 Z336 71) 103),Z4090,(R u103 (R u71 Z336 71) 103),(R u103 (R u71 Z336 71) 103)⟩,(R u18 Z1308 18),(R u98 (R u82 Z2577 82) 98),Z3718⟩,⟨⟨Z631,Z4166,Z631,Z631⟩,Z1515,Z2757,Z3874⟩,⟨(R u18 Z894 18),(R Z1875 u39 39),Z2994,(R Z3950 u107 107)⟩,⟨(R (R Z1150 u7 7) u31 31),Z2230,Z3439,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1199,(R (R Z2300 u47 47) u61 61),Z3540⟩,⟨⟨(R u65 Z446 65),(R Z4121 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 Z1426 92),(R (R Z2642 u119 119) u123 123),Z3769⟩,⟨Z720,(R (R Z1630 u31 31) u64 64),Z2862,Z3903⟩,⟨Z962,Z2065,(R (R (R Z3096 u28 28) u59 59) u64 64),(R (R Z3971 u79 79) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4059,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1235,Z2355,Z3602⟩,⟨⟨Z522,(R Z4137 u112 112),Z522,Z522⟩,(R u92 Z1445 92),Z2681,Z3817⟩,⟨Z784,(R u34 (R Z1729 u2 2) 34),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3920⟩,⟨Z1023,(R u34 Z2126 34),(R (R Z3225 u125 125) u128 128),Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4076,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1280,Z2511,Z3644⟩,⟨⟨(R u92 Z597 92),Z4154,(R u92 Z597 92),(R u92 Z597 92)⟩,(R (R Z1499 u95 95) u125 125),(R Z2721 u61 61),Z3848⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1802 34),Z2965,Z3937⟩,⟨(R Z1074 u86 86),Z2179,Z3339,Z4007⟩⟩,⟨⟨⟨Z372,Z4094,Z372,Z372⟩,(R u92 (R u82 Z1325 82) 92),Z2594,Z3733⟩,⟨Z637,Z1529,Z2781,Z3879⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),Z3001,Z3954⟩,⟨(R (R Z1155 u7 7) u31 31),Z2235,Z3463,(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4046,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1214,Z2331,Z3560⟩,⟨⟨(R u65 Z452 65),(R Z4125 u109 109),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u92 Z1430 92),Z2652,Z3786⟩,⟨(R (R Z746 u7 7) u47 47),Z1646,Z2869,(R Z3908 u109 109)⟩,⟨Z970,Z2077,(R (R Z3118 u123 123) u128 128),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4063,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1248,(R (R Z2377 u109 109) u112 112),Z3616⟩,⟨⟨Z529,Z4141,Z529,Z529⟩,Z1453,Z2692,Z3823⟩,⟨Z789,(R u98 Z1735 98),(R (R Z2934 u59 59) u61 61),Z3924⟩,⟨Z1039,(R u34 Z2135 34),(R (R u63 (R (R (R (R Z3247 u31 31) u47 47) u59 59) u61 61) 63) u64 64),Z3991⟩⟩,⟨⟨⟨Z261,(R Z4082 u107 107),Z261,Z261⟩,Z1286,Z2537,Z3663⟩,⟨⟨Z618,Z4158,Z618,Z618⟩,Z1503,(R Z2726 u61 61),Z3859⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),Z2971,Z3941⟩,⟨(R u18 Z1087 18),(R (R Z2195 u47 47) u59 59),Z3412,Z4011⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4098,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1355,Z2601,Z3741⟩,⟨(R (R Z666 u79 79) u109 109),Z1536,(R Z2802 u86 86),Z3883⟩,⟨Z917,(R u34 Z1922 34),Z3010,Z3958⟩,⟨(R u71 Z1167 71),Z2242,Z3488,Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4050,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1218,Z2339,Z3577⟩,⟨⟨(R Z484 u2 2),(R Z4129 u109 109),(R Z484 u2 2),(R Z484 u2 2)⟩,(R u92 Z1437 92),Z2664,Z3794⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),Z2878,Z3912⟩,⟨(R u18 Z983 18),Z2089,(R (R Z3198 u61 61) u64 64),(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z194,(R Z4068 u107 107),Z194,Z194⟩,Z1262,Z2448,Z3620⟩,⟨⟨Z541,Z4146,Z541,Z541⟩,(R (R Z1470 u31 31) u61 61),Z2700,Z3830⟩,⟨Z795,(R u98 Z1740 98),Z2947,(R Z3929 u107 107)⟩,⟨Z1048,(R u98 Z2151 98),Z3323,(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),(R Z4086 u112 112),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R u18 Z1296 18),(R u34 (R u18 Z2551 18) 34),Z3697⟩,⟨⟨Z622,Z4162,Z622,Z622⟩,Z1509,(R (R (R Z2750 u101 101) u119 119) u125 125),Z3864⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1841 98),Z2989,Z3945⟩,⟨Z1130,Z2226,Z3428,Z4016⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4102,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1367 u31 31) u59 59),Z2610,Z3758⟩,⟨Z695,Z1545,(R u63 Z2811 63),Z3895⟩,⟨Z935,Z2025,Z3016,(R Z3962 u79 79)⟩,⟨Z1185,(R (R Z2271 u107 107) u112 112),Z3495,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4039 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1192,Z2294,Z3525⟩,⟨⟨(R u65 Z440 65),(R Z4118 u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1423 92),(R Z2620 u59 59),Z3764⟩,⟨Z717,Z1620,(R Z2829 u39 39),Z3900⟩,⟨Z953,Z2031,(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4056 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1229 u86 86),Z2345,Z3593⟩,⟨⟨Z518,(R Z4134 u112 112),Z518,Z518⟩,(R u92 Z1442 92),Z2678,Z3808⟩,⟨Z781,(R u34 Z1714 34),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3917⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u34 Z2119 34),Z3221,Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4073,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1273,(R (R Z2460 u47 47) u64 64),Z3639⟩,⟨⟨(R Z588 u28 28),Z4151,(R Z588 u28 28),(R Z588 u28 28)⟩,(R (R Z1495 u95 95) u125 125),Z2707,Z3840⟩,⟨Z817,(R Z1769 u39 39),(R (R Z2961 u123 123) u125 125),Z3934⟩,⟨(R Z1070 u86 86),(R u98 Z2163 98),Z3333,Z4004⟩⟩,⟨⟨⟨(R u103 (R u71 Z342 71) 103),Z4091,(R u103 (R u71 Z342 71) 103),(R u103 (R u71 Z342 71) 103)⟩,(R u92 (R u82 Z1316 82) 92),(R u98 (R u82 Z2583 82) 98),Z3719⟩,⟨⟨Z632,Z4167,Z632,Z632⟩,Z1516,Z2767,Z3875⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,Z2995,(R Z3951 u109 109)⟩,⟨(R Z1151 u31 31),Z2231,Z3452,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4043,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1200,(R (R Z2302 u47 47) u61 61),Z3543⟩,⟨⟨(R u65 Z447 65),(R Z4122 u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u92 Z1427 92),(R (R (R Z2645 u99 99) u119 119) u123 123),Z3771⟩,⟨Z721,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2863,Z3904⟩,⟨Z963,Z2067,Z3111,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨Z141,Z4060,Z141,Z141⟩,Z1236,Z2374,Z3613⟩,⟨⟨Z524,(R Z4138 u112 112),Z524,Z524⟩,(R u92 Z1446 92),Z2682,Z3818⟩,⟨Z785,(R u98 Z1730 98),Z2912,Z3921⟩,⟨Z1025,(R u34 Z2128 34),(R (R Z3226 u125 125) u128 128),Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4077,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1282,Z2512,Z3649⟩,⟨⟨(R u92 Z603 92),Z4155,(R u92 Z603 92),(R u92 Z603 92)⟩,Z1500,(R Z2722 u61 61),Z3849⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 Z1810 34),Z2966,Z3938⟩,⟨Z1075,Z2185,Z3341,Z4008⟩⟩,⟨⟨⟨(R Z405 u104 104),Z4095,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u92 (R u82 Z1329 82) 92),Z2595,Z3735⟩,⟨Z638,Z1530,Z2782,Z3880⟩,⟨(R u82 Z909 82),(R u34 Z1916 34),Z3003,Z3955⟩,⟨Z1156,Z2236,Z3464,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4047,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1215,Z2332,Z3572⟩,⟨⟨Z455,(R Z4126 u109 109),Z455,Z455⟩,(R u92 Z1432 92),Z2653,Z3787⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1656 u95 95) u128 128),Z2871,(R Z3909 u112 112)⟩,⟨(R u18 Z971 18),Z2083,Z3177,(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z172,Z4064,Z172,Z172⟩,Z1256,(R (R Z2378 u109 109) u112 112),Z3617⟩,⟨⟨Z530,Z4142,Z530,Z530⟩,Z1455,Z2696,Z3824⟩,⟨Z790,(R u98 Z1736 98),(R (R Z2935 u59 59) u61 61),Z3925⟩,⟨Z1043,(R u34 Z2137 34),Z3317,Z3992⟩⟩,⟨⟨⟨Z275,(R Z4083 u109 109),Z275,Z275⟩,Z1287,Z2538,Z3665⟩,⟨⟨Z619,Z4159,Z619,Z619⟩,Z1504,Z2733,Z3860⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1815 34),Z2972,Z3942⟩,⟨(R u18 Z1089 18),(R (R Z2196 u47 47) u59 59),Z3417,Z4012⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4099,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2604,Z3745⟩,⟨Z671,Z1538,(R Z2804 u86 86),Z3884⟩,⟨Z922,(R u98 Z1948 98),Z3012,Z3959⟩,⟨(R (R Z1177 u95 95) u119 119),Z2265,Z3489,Z4030⟩⟩⟩,⟨⟨⟨⟨Z88,Z4051,Z88,Z88⟩,Z1225,Z2341,Z3578⟩,⟨⟨Z486,(R Z4130 u109 109),Z486,Z486⟩,(R u92 Z1438 92),Z2665,Z3799⟩,⟨Z777,(R u34 (R u1 Z1668 1) 34),(R Z2880 u64 64),Z3913⟩,⟨(R u18 Z986 18),(R (R Z2111 u107 107) u109 109),(R (R Z3199 u61 61) u64 64),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4069 u109 109),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1265,Z2453,Z3632⟩,⟨⟨Z546,Z4147,Z546,Z546⟩,(R (R Z1471 u31 31) u61 61),Z2701,Z3831⟩,⟨Z796,(R u98 Z1742 98),Z2948,(R Z3930 u109 109)⟩,⟨Z1063,(R u98 Z2154 98),Z3324,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u103 (R u71 Z330 71) 103),Z4087,(R u103 (R u71 Z330 71) 103),(R u103 (R u71 Z330 71) 103)⟩,(R u18 Z1297 18),(R u34 (R u18 Z2557 18) 34),Z3704⟩,⟨⟨Z625,Z4163,Z625,Z625⟩,Z1510,(R (R (R Z2752 u101 101) u119 119) u125 125),Z3866⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1850 u99 99) u104 104),Z2990,Z3946⟩,⟨Z1133,Z2227,Z3432,Z4017⟩⟩,⟨⟨⟨(R u1 Z421 1),(R (R Z4114 u107 107) u109 109),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u92 Z1369 92),Z2613,Z3759⟩,⟨Z700,(R Z1547 u86 86),(R u63 Z2815 63),Z3896⟩,⟨Z940,Z2026,Z3017,(R Z3963 u79 79)⟩,⟨Z1187,(R (R Z2272 u107 107) u112 112),Z3496,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4040 u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1196,(R (R Z2297 u47 47) u61 61),Z3536⟩,⟨⟨(R u65 Z441 65),(R Z4119 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 Z1424 92),Z2624,Z3765⟩,⟨Z718,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2859,Z3901⟩,⟨Z960,(R Z2034 u39 39),(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4057,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1231 u86 86),Z2349,Z3595⟩,⟨⟨Z519,(R Z4135 u112 112),Z519,Z519⟩,(R u92 Z1443 92),Z2679,Z3813⟩,⟨Z782,(R u34 Z1715 34),(R (R Z2907 u119 119) u128 128),Z3918⟩,⟨(R u82 Z1009 82),(R u34 Z2122 34),Z3223,Z3985⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4074,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1274,Z2488,Z3641⟩,⟨⟨(R Z590 u28 28),Z4152,(R Z590 u28 28),(R Z590 u28 28)⟩,(R (R Z1496 u95 95) u125 125),Z2712,Z3841⟩,⟨Z820,Z1799,(R Z2962 u123 123),Z3935⟩,⟨(R Z1071 u86 86),Z2172,Z3335,Z4005⟩⟩,⟨⟨⟨(R u103 (R u71 Z345 71) 103),Z4092,(R u103 (R u71 Z345 71) 103),(R u103 (R u71 Z345 71) 103)⟩,(R u82 Z1319 82),(R u98 (R u82 Z2586 82) 98),Z3722⟩,⟨Z633,Z1525,Z2776,Z3876⟩,⟨(R u82 Z901 82),(R u34 Z1906 34),Z2997,(R Z3952 u112 112)⟩,⟨(R (R Z1153 u7 7) u31 31),Z2232,Z3460,(R Z4023 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4044,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1202,Z2329,Z3553⟩,⟨⟨(R u65 Z449 65),(R Z4123 u107 107),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1428 92),(R (R (R Z2646 u99 99) u119 119) u123 123),Z3773⟩,⟨Z722,(R u92 Z1643 92),Z2865,Z3905⟩,⟨Z964,Z2070,(R u92 Z3112 92),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z158,Z4061,Z158,Z158⟩,Z1239,Z2375,Z3614⟩,⟨⟨Z525,(R Z4139 u112 112),Z525,Z525⟩,Z1447,Z2690,Z3820⟩,⟨Z786,(R u98 Z1731 98),Z2922,Z3922⟩,⟨Z1037,(R u34 Z2131 34),(R (R Z3227 u125 125) u128 128),Z3989⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4078,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1283,Z2513,Z3651⟩,⟨⟨(R u92 Z610 92),Z4156,(R u92 Z610 92),(R u92 Z610 92)⟩,Z1501,(R Z2724 u61 61),Z3854⟩,⟨Z830,(R u34 Z1811 34),Z2968,Z3939⟩,⟨(R u18 Z1081 18),(R (R Z2191 u47 47) u59 59),Z3355,Z4009⟩⟩,⟨⟨⟨Z406,Z4096,Z406,Z406⟩,(R u82 Z1332 82),Z2598,Z3737⟩,⟨Z650,Z1532,Z2787,Z3881⟩,⟨(R u82 Z914 82),(R u34 Z1917 34),Z3004,Z3956⟩,⟨(R u71 Z1158 71),Z2240,Z3465,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1216,Z2333,Z3574⟩,⟨⟨Z460,(R Z4127 u109 109),Z460,Z460⟩,(R u92 Z1433 92),Z2655,Z3789⟩,⟨(R (R (R Z748 u7 7) u31 31) u47 47),Z1659,Z2872,Z3910⟩,⟨(R u18 Z974 18),Z2086,Z3195,(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z184,Z4065,Z184,Z184⟩,Z1259,(R (R Z2379 u109 109) u112 112),Z3618⟩,⟨⟨Z531,Z4144,Z531,Z531⟩,Z1464,Z2697,Z3826⟩,⟨Z792,(R u98 Z1737 98),(R (R Z2938 u59 59) u61 61),Z3926⟩,⟨Z1044,(R u98 Z2145 98),Z3318,(R Z3995 u107 107)⟩⟩,⟨⟨⟨Z288,(R Z4084 u109 109),Z288,Z288⟩,Z1288,Z2539,Z3670⟩,⟨⟨Z620,Z4160,Z620,Z620⟩,Z1506,(R (R (R Z2747 u101 101) u119 119) u125 125),Z3861⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),Z2977,Z3943⟩,⟨(R u18 Z1094 18),Z2223,Z3420,Z4014⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4100,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2606,Z3749⟩,⟨Z681,Z1539,(R Z2805 u86 86),Z3885⟩,⟨Z926,(R u98 Z1949 98),Z3013,Z3960⟩,⟨Z1182,Z2269,Z3491,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4052,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1226,Z2342,Z3579⟩,⟨⟨Z497,(R Z4131 u109 109),Z497,Z497⟩,(R u92 Z1439 92),Z2670,Z3800⟩,⟨Z778,(R u34 (R u1 Z1669 1) 34),(R Z2881 u64 64),Z3914⟩,⟨(R u82 Z997 82),(R (R Z2112 u107 107) u109 109),(R (R Z3200 u61 61) u64 64),Z3981⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4070 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1267,(R (R Z2456 u47 47) u64 64),Z3633⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4148,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,(R (R Z1473 u31 31) u61 61),Z2703,Z3833⟩,⟨Z797,(R u98 (R Z1745 u66 66) 98),Z2958,(R Z3931 u112 112)⟩,⟨Z1064,(R u98 Z2157 98),Z3325,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4088,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u18 Z1305 18),(R u34 (R u18 Z2560 18) 34),Z3706⟩,⟨⟨Z628,Z4164,Z628,Z628⟩,Z1512,Z2753,Z3868⟩,⟨(R u82 (R u65 Z866 65) 82),Z1860,Z2991,Z3947⟩,⟨Z1136,Z2228,Z3434,Z4018⟩⟩,⟨⟨⟨(R u1 Z423 1),(R (R Z4115 u107 107) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u92 Z1370 92),(R Z2615 u59 59),Z3760⟩,⟨Z701,(R Z1548 u86 86),(R u63 Z2817 63),(R Z3897 u79 79)⟩,⟨Z948,Z2027,Z3071,(R Z3964 u79 79)⟩,⟨Z1188,(R (R Z2274 u107 107) u112 112),Z3498,Z4035⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
