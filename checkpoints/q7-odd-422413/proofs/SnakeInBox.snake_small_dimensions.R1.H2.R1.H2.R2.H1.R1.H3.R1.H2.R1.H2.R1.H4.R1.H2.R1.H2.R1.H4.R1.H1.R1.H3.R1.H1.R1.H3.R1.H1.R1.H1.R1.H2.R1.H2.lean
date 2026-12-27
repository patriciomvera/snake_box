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
private def s2076535 : Store4 := (node (node (node (node (node (lf 548871) (lf 100617260679318) (lf 13429788191944845590604) (lf 105562780467216)) (node (lf 47830836387863) (lf 11953940565911115726914) (lf 139104664576213) (lf 16643981342)) (node (lf 35736342749201) (lf 48934106587207) (lf 3326251) (lf 12885729344)) (node (lf 1941693) (lf 106993846205060452603936802) (lf 3539297) (lf 133057014022256))) (node (node (lf 1368199) (lf 1414163272302936090) (lf 7449960495) (lf 95667712540696)) (node (lf 10330573015638421454856) (lf 7047159881) (lf 2072701) (lf 16912449571)) (node (lf 105563922071696) (lf 48934106505241) (lf 3391803) (lf 15436636262)) (node (lf 11745452199) (lf 61029808136231) (lf 3506539) (lf 11745452199))) (node (node (lf 1187975) (lf 68723839311901) (lf 13577312605488510795824) (lf 10469228572)) (node (lf 50031738707987) (lf 15906480269) (lf 3285391) (lf 102266795671606)) (node (lf 100617059360903) (lf 1558296054712647706) (lf 3227973) (lf 16107044950)) (node (lf 12953460881) (lf 108807456308923179341512744) (lf 3539315) (lf 12953460881))) (node (node (lf 12013707411) (lf 1441187618913386528) (lf 134156727894194) (lf 138548935098396)) (node (lf 8117414157133615939724) (lf 116562394103954) (lf 3522841) (lf 13087752250)) (node (lf 12550791339) (lf 105181121531399715324264476) (lf 3408215) (lf 16241279072)) (node (lf 133603213598867) (lf 59930565173291) (lf 3506557) (lf 133603213598867)))) (node (node (node (lf 1138823) (lf 16711688345) (lf 16175177963) (lf 9664413712)) (node (lf 47832446984211) (lf 1679561) (lf 136355885498580) (lf 12482723875)) (node (lf 53328528777241) (lf 1540279456911474758) (lf 3457327) (lf 133053792796736)) (node (lf 26941189349415) (lf 128658297348290) (lf 3260771) (lf 138554706460786))) (node (node (lf 109960827576454) (lf 103366643826858) (lf 62129856946281) (lf 10201096216)) (node (lf 14563942553) (lf 58829979623499) (lf 1711436585662906428) (lf 11677491246)) (node (lf 811043) (lf 66526963769417) (lf 3522875) (lf 16107724912)) (node (lf 62125695688745) (lf 13208364209366475784230) (lf 3342701) (lf 62125695688745))) (node (node (lf 95667176423558) (lf 139101174472891) (lf 132506990739632) (lf 102265050841116)) (node (lf 85772310036618) (lf 53331750363153) (lf 3449251) (lf 12214517814)) (node (lf 100067236438150) (lf 53332555817045) (lf 3162439) (lf 786522)) (node (lf 1466419) (lf 132506789404873) (lf 3252619) (lf 1466419))) (node (node (lf 14161207443) (lf 12953460897) (lf 68727597867123) (lf 12482723870)) (node (lf 1288047087694594070) (lf 6241853525) (lf 3440927) (lf 12483076154)) (node (lf 15772115115) (lf 121510263619740) (lf 3359067) (lf 16241279077)) (node (lf 133053390676114) (lf 13355938164705535475786) (lf 3408255) (lf 133053390676114)))) (node (node (node (lf 1597579) (lf 16644571288) (lf 139104396091597) (lf 128652524994576)) (node (lf 47832446984199) (lf 56630687899719) (lf 1693419988130267224) (lf 704547)) (node (lf 53328528744465) (lf 1777753) (lf 3326259) (lf 1597526)) (node (lf 1360113478899417126) (lf 860261) (lf 3424615) (lf 1360113478899417126))) (node (node (lf 5033517067) (lf 1548349) (lf 62129856913457) (lf 10201333784)) (node (lf 32437673631771) (lf 5436448843) (lf 139104597410012) (lf 11677728814)) (node (lf 30239724216359) (lf 136903761928345) (lf 3408193) (lf 16644595832)) (node (lf 35737416572945) (lf 15571148966) (lf 3375473) (lf 35737416572945))) (node (node (lf 1543675923) (lf 12953559197) (lf 64329148424243) (lf 10469720092)) (node (lf 85837127663781805736280076) (lf 50033618231379) (lf 3383707) (lf 126456051843126)) (node (lf 7046766631) (lf 68725718605853) (lf 3195211) (lf 16107044954)) (node (lf 32439284424723) (lf 131957033582792) (lf 3449251) (lf 32439284424723))) (node (node (lf 10182981059645553156114) (lf 614467) (lf 68727329415221) (lf 704542)) (node (lf 1318945) (lf 14564368595) (lf 3178789) (lf 133053390143546)) (node (lf 129205167022219) (lf 53332555800609) (lf 3539291) (lf 131956831289446)) (node (lf 1499191) (lf 130307900334251) (lf 3539327) (lf 1499191)))) (node (node (node (lf 2617434119) (lf 33539064422427) (lf 7584211051) (lf 138548129792016)) (node (lf 83573018345606) (lf 5436416071) (lf 136905641238745) (lf 15704342563)) (node (lf 106113677893785) (lf 53332287348809) (lf 3473719) (lf 1597536)) (node (lf 1360147563759878182) (lf 61029942616163) (lf 3309929) (lf 1360147563759878182))) (node (node (lf 42333143965709) (lf 68723570860085) (lf 62129722499121) (lf 131951596797976)) (node (lf 50029859659795) (lf 7315529805) (lf 3129454) (lf 131953073193006)) (node (lf 56628540203047) (lf 136354006106264) (lf 3522881) (lf 786518)) (node (lf 11879702673) (lf 66527500755017) (lf 3359091) (lf 11879702673))) (node (node (lf 3422773267) (lf 1581121) (lf 1666395090623021106) (lf 128653330300956)) (node (lf 121508719763613) (lf 63228026183699) (lf 3326229) (lf 136351656640566)) (node (lf 58827831894059) (lf 53332555702301) (lf 3162451) (lf 827488)) (node (lf 92487031319405306755432466) (lf 61030211084387) (lf 3375485) (lf 92487031319405306755432466))) (node (node (lf 1237015) (lf 1859779) (lf 112434676543674628493180980) (lf 15435874334)) (node (lf 53328528793629) (lf 14832836821) (lf 3309861) (lf 13087801408)) (node (lf 1941675) (lf 1585320401323032608) (lf 3408225) (lf 131957099724906)) (node (lf 1396146124410372118) (lf 15772434602) (lf 9663963152) (lf 1396146124410372118))))) (node (node (node (node (lf 155659) (lf 12953510041) (lf 13429788193594314358860) (lf 9664225296)) (node (lf 47832447000599) (lf 1646787) (lf 139104933028053) (lf 16912449566)) (node (lf 53328528793617) (lf 48934106587159) (lf 3359023) (lf 126456722931776)) (node (lf 1941645) (lf 106994141352965631956762658) (lf 3162467) (lf 136355548954736))) (node (node (lf 22541666230281) (lf 1414162721943142426) (lf 7449927727) (lf 100065759117336)) (node (lf 10330573015638421438472) (lf 7047028745) (lf 68727329235005) (lf 100067235512366)) (node (lf 319523) (lf 66526426882073) (lf 3440955) (lf 15704342595)) (node (lf 96768768688294) (lf 13208364209916567371846) (lf 3539307) (lf 96768768688294))) (node (node (lf 1433745) (lf 11658900734477227950108) (lf 13577312605488242360368) (lf 10469269532)) (node (lf 50031738707979) (lf 62128917192781) (lf 3293443) (lf 105565330604086)) (node (lf 127005875364007) (lf 1558296054712582170) (lf 3260741) (lf 16241279062)) (node (lf 16174817457) (lf 108807751456828358694338600) (lf 3277173) (lf 16174817457))) (node (node (lf 14161191059) (lf 175926222913568) (lf 134156727763122) (lf 286750)) (node (lf 8117414155484147122316) (lf 5973385299) (lf 3391773) (lf 12482953274)) (node (lf 11745452171) (lf 139103053717661) (lf 3424599) (lf 16643981408)) (node (lf 102266796662930) (lf 59930564976683) (lf 3539325) (lf 102266796662930)))) (node (node (node (lf 1204359) (lf 12886392984) (lf 139104127639757) (lf 9664462864)) (node (lf 30238650327047) (lf 1745097) (lf 138554908754132) (lf 12885426211)) (node (lf 35736342732817) (lf 1540279456911474710) (lf 3522863) (lf 136352327729216)) (node (lf 61026184060971) (lf 133056343859394) (lf 3309923) (lf 138555109113976))) (node (node (lf 2885787659) (lf 103366643826842) (lf 62129856946257) (lf 13087473688)) (node (lf 7969714099905612644488) (lf 58829979607051) (lf 1711436585126035516) (lf 13087653934)) (node (lf 434217) (lf 53332287234073) (lf 3277117) (lf 16241279043)) (node (lf 35737416622097) (lf 128108608643239) (lf 3162479) (lf 35737416622097))) (node (node (lf 1187857) (lf 12685107357) (lf 16175169712) (lf 105563585773596)) (node (lf 102264984453258) (lf 62128917192721) (lf 3482023) (lf 12214550582)) (node (lf 126455515504774) (lf 53332555817037) (lf 3211591) (lf 827482)) (node (lf 32439284441139) (lf 136904835915977) (lf 3375481) (lf 32439284441139))) (node (node (lf 12013756563) (lf 106115489988768) (lf 66528306159701) (lf 12885426206)) (node (lf 157232310509594) (lf 7852466261) (lf 3473695) (lf 126456320278586)) (node (lf 102816082649227) (lf 138553297895580) (lf 3391835) (lf 16643981413)) (node (lf 4094074931) (lf 13355938164705535475754) (lf 3441023) (lf 4094074931)))) (node (node (node (lf 1597587) (lf 1531963) (lf 16980517101) (lf 131951059927056)) (node (lf 84023517438318590189256710) (lf 56630687883271) (lf 206716307144808) (lf 737315)) (node (lf 53330676293657) (lf 53332287348821) (lf 3359031) (lf 737347)) (node (lf 11142328842871013457958) (lf 893029) (lf 3457383) (lf 11142328842871013457958))) (node (node (lf 1269899) (lf 35738222026805) (lf 62129856716849) (lf 10201374744)) (node (lf 50029859676187) (lf 6241755211) (lf 139104597409980) (lf 11677769774)) (node (lf 56628003282983) (lf 136354006204616) (lf 3440961) (lf 16912449603)) (node (lf 62126769446953) (lf 15503999142) (lf 3457393) (lf 62126769446953))) (node (node (lf 1812127763) (lf 16980123837) (lf 1666395641519816786) (lf 10469769244)) (node (lf 103914654638235) (lf 63228026200147) (lf 3244301) (lf 128655075131446)) (node (lf 7046832169) (lf 68725987057749) (lf 3244363) (lf 16241279066)) (node (lf 63225878470707) (lf 136355080093896) (lf 3539321) (lf 63225878470707))) (node (node (lf 86321931657363) (lf 680003) (lf 68727597867093) (lf 737310)) (node (lf 18144022470681) (lf 14832804051) (lf 3195173) (lf 136351925076026)) (node (lf 1450155) (lf 53332287299617) (lf 3244381) (lf 133056342933606)) (node (lf 170427993702438) (lf 15839617250) (lf 83572547584016) (lf 170427993702438)))) (node (node (node (lf 4764917767) (lf 32439015923739) (lf 7584211047) (lf 85772107743256)) (node (lf 100065692762246) (lf 7047028807) (lf 16712114409) (lf 16107044899)) (node (lf 106113677893777) (lf 66526963769431) (lf 3506487) (lf 827459)) (node (lf 97318524510375) (lf 57731273482279) (lf 3342697) (lf 97318524510375))) (node (node (lf 1207006482650996746) (lf 68723570860061) (lf 62129454063665) (lf 133051108442136)) (node (lf 32437673615371) (lf 5436448781) (lf 3162371) (lf 133052584837166)) (node (lf 56628540137479) (lf 51133398278171) (lf 3547567) (lf 827478)) (node (lf 16174686383) (lf 66527500754985) (lf 3391859) (lf 16174686383))) (node (node (lf 5570256915) (lf 35738221944865) (lf 134706483716275) (lf 131951865233436)) (node (lf 6936696433977169445004) (lf 102157552558725185994768402) (lf 3277079) (lf 138550679928886)) (node (lf 58827026554891) (lf 68725987057693) (lf 3293523) (lf 15435874400)) (node (lf 102816619585683) (lf 61030211084363) (lf 3391869) (lf 102816619585683))) (node (node (lf 17044108140563) (lf 598083) (lf 112434676557187076642734132) (lf 15704342558)) (node (lf 18144022437905) (lf 16443449557) (lf 3326245) (lf 12885606464)) (node (lf 1548465) (lf 1585320401054597152) (lf 3440993) (lf 133056611369066)) (node (lf 12282388647) (lf 1941613) (lf 95667175669776) (lf 12282388647))))) (node (node (node (node (lf 548875) (lf 16711688375) (lf 139104396091627) (lf 13087408144)) (node (lf 30238650327059) (lf 1679555) (lf 1135043461982863572) (lf 11677319203)) (node (lf 53330676293663) (lf 48934106488855) (lf 3408175) (lf 128655746220096)) (node (lf 1062952877965000844) (lf 106994141370980030466244642) (lf 3195235) (lf 138554572243056))) (node (node (lf 110511187435657) (lf 103916399648939) (lf 13503521126143666995246) (lf 102264782405656)) (node (lf 10805780631) (lf 15638143177) (lf 1711436585663037532) (lf 102266258800686)) (node (lf 352291) (lf 66526963769429) (lf 3473723) (lf 15705071722)) (node (lf 1450033) (lf 13208364209916567371814) (lf 3244397) (lf 1450033))) (node (node (lf 1433739) (lf 12953559227) (lf 132507057856689) (lf 95667980976156)) (node (lf 102814874558611) (lf 53331750395921) (lf 3326211) (lf 12214362166)) (node (lf 127005338427527) (lf 1558295504352788506) (lf 3293509) (lf 16643981398)) (node (lf 16174686353) (lf 108807751488355205353373736) (lf 3309941) (lf 16174686353))) (node (node (lf 10403111059) (lf 12953559217) (lf 133605831098546) (lf 11677319198)) (node (lf 8117414157133615890572) (lf 6241820755) (lf 3359007) (lf 12482986042)) (node (lf 15772016811) (lf 139103053652125) (lf 3490135) (lf 16912449632)) (node (lf 133053390700723) (lf 61030076801099) (lf 3359103) (lf 133053390700723)))) (node (node (node (lf 1597575) (lf 16644571318) (lf 16980484331) (lf 9664503824)) (node (lf 47830836371463) (lf 1745101) (lf 138555110105300) (lf 548899)) (node (lf 53328528777233) (lf 1540279456911376406) (lf 3162419) (lf 138551351017536)) (node (lf 61026184060967) (lf 133056612294850) (lf 3342691) (lf 61026184060967))) (node (node (lf 5033271307) (lf 103366643761306) (lf 62129856946225) (lf 10201251864)) (node (lf 1269787) (lf 12175328511995280900106) (lf 139104664527069) (lf 11677646894)) (node (lf 1315106070263562274) (lf 66526963769369) (lf 3350935) (lf 16241942642)) (node (lf 62126769446959) (lf 15571149026) (lf 3211631) (lf 62126769446959))) (node (node (lf 792721505079361672) (lf 16980091067) (lf 16175136944) (lf 10469531676)) (node (lf 1286173) (lf 12396716465226405969936) (lf 3514795) (lf 12214599734)) (node (lf 126456052375686) (lf 68725987057755) (lf 3342663) (lf 15435874394)) (node (lf 63225610018867) (lf 136905372803273) (lf 3408249) (lf 63225610018867))) (node (node (lf 14161240211) (lf 1597507) (lf 66528306159669) (lf 548894)) (node (lf 157232310509590) (lf 7852499029) (lf 3490079) (lf 128655343566906)) (node (lf 129205167055019) (lf 138553297830044) (lf 3440987) (lf 16912449637)) (node (lf 7852171315) (lf 13355938164705535279146) (lf 3473791) (lf 7852171315)))) (node (node (node (lf 106662426919046) (lf 33539064487979) (lf 16175177933) (lf 133050571571216)) (node (lf 100615582834835) (lf 12027736542807803314182) (lf 206716307144792) (lf 786467)) (node (lf 53330676293649) (lf 66526426882133) (lf 3408183) (lf 1597530)) (node (lf 1360147563827028010) (lf 958565) (lf 3539303) (lf 1360147563827028010))) (node (node (lf 1400971) (lf 35738222026781) (lf 62129722695761) (lf 126454038577176)) (node (lf 50031738724379) (lf 7315497035) (lf 139104597278908) (lf 126455514972206)) (node (lf 56628540153895) (lf 119311240331416) (lf 3473729) (lf 16913031292)) (node (lf 62126769446929) (lf 1908841) (lf 3482023) (lf 62126769446929))) (node (node (lf 3422740499) (lf 139101174472861) (lf 1666395641519816754) (lf 10469810204)) (node (lf 121506840682651) (lf 63228026216531) (lf 3277077) (lf 131953610063926)) (node (lf 1400875) (lf 53332555767837) (lf 3342667) (lf 16643981402)) (node (lf 92484965266054652776169490) (lf 136355549880520) (lf 3187075) (lf 92484965266054652776169490))) (node (node (lf 117108525703317) (lf 811075) (lf 68727597867061) (lf 786462)) (node (lf 18144022470673) (lf 16443416787) (lf 3227941) (lf 138550948364346)) (node (lf 1548459) (lf 1585320401323098192) (lf 3318163) (lf 136354877866086)) (node (lf 170427993702422) (lf 129758144512170) (lf 85771570872336) (lf 170427993702422)))) (node (node (node (lf 4765048839) (lf 1414163272303001642) (lf 7584210991) (lf 10200793112)) (node (lf 1253401) (lf 5973352521) (lf 16712114393) (lf 16241279011)) (node (lf 106113677861009) (lf 53332287348761) (lf 3522871) (lf 1597541)) (node (lf 11879702699) (lf 61029942616135) (lf 3391851) (lf 11879702699))) (node (node (lf 10537279629) (lf 35738221977629) (lf 13577312605488510992464) (lf 136349643374616)) (node (lf 50029859659787) (lf 7315628109) (lf 3187075) (lf 136351119769646)) (node (lf 88858040197222780681601030) (lf 50033349713947) (lf 3178821) (lf 15435874390)) (node (lf 106114751783057) (lf 66528037642313) (lf 3424627) (lf 106114751783057))) (node (node (lf 5570453523) (lf 175926223011888) (lf 134706483585203) (lf 133051376877596)) (node (lf 8117288054694580748428) (lf 102158438002440724053245970) (lf 3293463) (lf 105565599039546)) (node (lf 58827831861259) (lf 68725718491165) (lf 3342675) (lf 15704342624)) (node (lf 133603213631667) (lf 61030211084331) (lf 3416479) (lf 133603213631667))) (node (node (lf 17044108140551) (lf 630851) (lf 139104933028083) (lf 16107044894)) (node (lf 35736342749209) (lf 16443482325) (lf 3162407) (lf 12885639232)) (node (lf 1450125) (lf 1859683) (lf 3490145) (lf 136355146301546)) (node (lf 12282388631) (lf 68727060930667) (lf 100065222246416) (lf 12282388631))))) (node (node (node (node (lf 9518817198302440800262) (lf 16711606425) (lf 132507057873101) (lf 9664380944)) (node (lf 47830836371475) (lf 1745091) (lf 138555110105330) (lf 12214255651)) (node (lf 35736342732825) (lf 47834326425623) (lf 3440943) (lf 131954281152576)) (node (lf 1433647) (lf 133606435250403) (lf 3228003) (lf 136355683172466))) (node (node (lf 83572548509830) (lf 102816351084699) (lf 1974385) (lf 105563317338136)) (node (lf 10805780629) (lf 127557845983368) (lf 1711436585663037500) (lf 105564793733166)) (node (lf 417827) (lf 53332287332377) (lf 3506491) (lf 16107044931)) (node (lf 35737416622121) (lf 13208364209916567142438) (lf 3309933) (lf 35737416622121))) (node (node (lf 1433735) (lf 106115557187741) (lf 16175169768) (lf 100066027552796)) (node (lf 102814874558603) (lf 62128917192777) (lf 3350935) (lf 13087719478)) (node (lf 127005875298439) (lf 1810525) (lf 3342661) (lf 16912449622)) (node (lf 132504104607889) (lf 136905372803303) (lf 3342709) (lf 132504104607889))) (node (node (lf 12013723795) (lf 12953559201) (lf 2007157) (lf 12214255646)) (node (lf 1288047087694594070) (lf 7852433491) (lf 3408159) (lf 12483035194)) (node (lf 12550758539) (lf 138553297895628) (lf 3539287) (lf 16107044965)) (node (lf 133053122240658) (lf 61030076604459) (lf 3383707) (lf 133053122240658)))) (node (node (node (lf 1204363) (lf 16644489368) (lf 15906726093) (lf 126453501706256)) (node (lf 47832447049751) (lf 116561924391106) (lf 2039929) (lf 1597475)) (node (lf 53330676293661) (lf 1540278906820018198) (lf 3277107) (lf 704579)) (node (lf 61026049810471) (lf 827491) (lf 3359079) (lf 61026049810471))) (node (node (lf 5033385995) (lf 102816283967642) (lf 62129856913489) (lf 10201284632)) (node (lf 17044376608779) (lf 1679437) (lf 139104664395965) (lf 11677679662)) (node (lf 1368103) (lf 136903762026649) (lf 3375425) (lf 16643981379)) (node (lf 62125695688721) (lf 127558852821158) (lf 3285391) (lf 62125695688721))) (node (node (lf 1204243) (lf 139100906021021) (lf 1990771) (lf 10469687324)) (node (lf 51131384569883) (lf 1728595) (lf 3547567) (lf 12214640694)) (node (lf 3288670247) (lf 53332555816989) (lf 3162443) (lf 15704342618)) (node (lf 63225878454323) (lf 136355549880550) (lf 3424633) (lf 63225878454323))) (node (node (lf 14161436819) (lf 581699) (lf 68727329415253) (lf 1597470)) (node (lf 157232243359766) (lf 6241820693) (lf 3522847) (lf 131953878499386)) (node (lf 129204361715851) (lf 53332555800657) (lf 3490139) (lf 128658296356966)) (node (lf 7852236853) (lf 13355938164155175485482) (lf 3506559) (lf 7852236853)))) (node (node (node (lf 1105927) (lf 33539064487963) (lf 16980484301) (lf 136349106503696)) (node (lf 100615582834823) (lf 1646665) (lf 206716307046488) (lf 15435874339)) (node (lf 88521223381137) (lf 48934106603545) (lf 3424567) (lf 786499)) (node (lf 1360147563827028006) (lf 1892455) (lf 3211625) (lf 1360147563827028006))) (node (node (lf 11476885643) (lf 68723839311931) (lf 62129722695729) (lf 128653061865496)) (node (lf 32437673615379) (lf 6241787981) (lf 139104060407996) (lf 128654538260526)) (node (lf 30239724199943) (lf 136354006204568) (lf 3506497) (lf 737366)) (node (lf 12953460911) (lf 66528037642343) (lf 3539313) (lf 12953460911))) (node (node (lf 5570224147) (lf 16980091037) (lf 1666395641519685682) (lf 126454307012636)) (node (lf 121506572230797) (lf 50033618214931) (lf 3293461) (lf 133053121708086)) (node (lf 32438747488267) (lf 68725987057741) (lf 3211601) (lf 16912449626)) (node (lf 92487031301390908245950482) (lf 1925227) (lf 3219847) (lf 92487031301390908245950482))) (node (node (lf 116558702747794) (lf 1728707) (lf 112434528969722038816768052) (lf 827422)) (node (lf 35736342749213) (lf 14295916693) (lf 3260709) (lf 12885450816)) (node (lf 1400973) (lf 1585320401323098144) (lf 3375457) (lf 138553901154406)) (node (lf 170427993604118) (lf 15839617194) (lf 9663922192) (lf 170427993604118)))) (node (node (node (lf 1237127) (lf 1414163272303001626) (lf 7449960551) (lf 10200834072)) (node (lf 10330573015638421454868) (lf 7047094345) (lf 136905574121688) (lf 16643981347)) (node (lf 88521156264080) (lf 66526426882121) (lf 3359035) (lf 15435874371)) (node (lf 11879702695) (lf 61029808365639) (lf 3457387) (lf 11879702695))) (node (node (lf 1187979) (lf 68723839311925) (lf 13577312605488510992432) (lf 138548666662936)) (node (lf 50031738740763) (lf 15906611405) (lf 3260675) (lf 138550143057966)) (node (lf 88859811084653856798556166) (lf 1558296054712647754) (lf 3195205) (lf 15704342614)) (node (lf 132504104607919) (lf 66528037642281) (lf 3506547) (lf 132504104607919))) (node (node (lf 10403094675) (lf 175926223011872) (lf 134156727894226) (lf 136349911810076)) (node (lf 8117414157133615939732) (lf 102158438020455122562727954) (lf 3424537) (lf 12482797626)) (node (lf 10994736874783047434250) (lf 105181121517887267174711324) (lf 3359063) (lf 16107044960)) (node (lf 133602945163411) (lf 59930565173323) (lf 3441021) (lf 133602945163411))) (node (node (lf 30238650343447) (lf 630857) (lf 136905641320661) (lf 16241279006)) (node (lf 53328528793625) (lf 16443416725) (lf 3309863) (lf 12885688384)) (node (lf 1941681) (lf 63229100089443) (lf 3514795) (lf 138554169589866)) (node (lf 12282290327) (lf 13429734148749317144652) (lf 102264245534736) (lf 12282290327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e360d781b50d4d 0x1e342fd81ad0c01 0x1dc420e86b48f1b 0x106c21186b88f1f) (w 0x179c2c7478f8f1e 0x1e462f384e48b1f 0x1e5607487938a5e 0x1d8a3cbc5d10a0d)) (q (w 0x14ba3ccc75b076e 0x2fc074479b8bce 0x1a0437981050f3b 0x133c29c479f8eaa) (w 0x14da3d0c2630a73 0x1e8e2768263099a 0x173a3d2c0ad0455 0x1ea629987a78ba2))) (q (q (w 0x1eb613187ab8926 0xeb23d7c0bf0dcd 0x179c28147b1870e 0x1ed62e8857a8f67) (w 0x4141bd47b78b9e 0x1eee3c885768f73 0x179425c47bd81da 0x179c2e547bf89a2)) (q (w 0x13242e784948f83 0x1f0e2f385768b9f 0x15dc3e2c5e70bc9 0xdec3e4c4b90f8f) (w 0x147e2f3851e8f97 0xb2c2fb47cd8aee 0x132c2c947cf8cfa 0x172a3e9c3a90fa3)))) (q (q (q (w 0x1e6c28147c58f8a 0x1f063e085128fab 0x1f5e2f285e70b61 0x13ba3ecc7b70929) (w 0x17242d247db899e 0x100614084010a82 0x2b43eec1550459 0x139428180eb032a)) (q (w 0x6b413147df89a2 0x1d441a7865a8fc3 0x1f962f784b88fc7 0x13bc25c84cf0be1) (w 0x14242da84ea8fcf 0x1fae047879c8fd3 0x8d432d47ed820a 0x19940b686688fdf))) (q (q (w 0xea409782008fe3 0x106420f87708fe7 0x1fde05f80ea8feb 0x5640ca47f9820a) (w 0x1ff633286690ff7 0x1ffe08281010c15 0x1432400c1e10029 0x8dc12e450d8baa)) (q (w 0x11d411c84a69007 0x6a41df843e900b 0x1e9611887a48353 0x14bc275825f01d6) (w 0x140c28484d10996 0x3fc03f80ec8a07 0x5d40bc84b2900f 0x202e28f852e9013))))) (q (q (q (q (w 0x203e12f880d843a 0x111a408c4e901d9 0x50c1d74813880a 0x205e23e8462902b) (w 0x3b240cc40507e5 0x2076130881b8f26 0x207e2ed85dd0af1 0x1762410c7110029)) (q (w 0x15fc2be44d189a2 0xde4412c5371047 0x20a62648516904f 0x14c2415c7bb06f1) (w 0x15a2416c5db0bba 0x20be2bb85698bce 0x1482418c4cd0a4d 0x20d627388338bba))) (q (q (w 0x1d92418c8310add 0x5241bc6e7049e 0x31406388398e2a 0x1cd400a483b8dca) (w 0x20fe37c8014907b 0x52420c7190029 0x131c2a346e18dc2 0x12e2421c4fb0502)) (q (w 0x5fc13548458bd6 0x212612984b7108f 0x1422425c1430345 0x14d40cb884d8996) (w 0x21462f38512909f 0x87a429c7a90929 0x133428d48558392 0x158a42bc4ed03ee)))) (q (q (q (w 0x216e27488598ba2 0x179c2af485d861a 0x13a2430c5cb10bf 0x133c2db48639052) (w 0x19404d45b78886 0x219e363801490cb 0x1424434c5b50bd9 0x142a284c1970972)) (q (w 0x6dc135486b899e 0x802437c25310db 0xc6c34048718286 0xc6c36c48738cea) (w 0x15da43ac6cd0d92 0x17742ed487790be 0x133626684ec90f3 0x13dc0ec84c10a1d))) (q (q (w 0x21ee29e82808983 0x21f620e84230781 0x131e09684c709f5 0x8a403580330029) (w 0xc3227dc161045a 0x924115455f8abe 0x8ac01b822890ff 0x220e41282609103)) (q (w 0x1452442c16d07ed 0x11f423048879066 0x222e1c383f49113 0x1584446c5dd0ad5) (w 0x22461c38464911f 0x127a449c2d50681 0xf1c39e489588fa 0x174440848978e82)))))) (q (q (q (q (q (w 0x1e5c28b48118a2e 0x22660e1826a8f2f 0x106433d489b84a6 0x50c1d8489d8cfa) (w 0x228616a874c913f 0x228e11b82350cc1 0x12e4130879b0bc9 0x1bac11a86568f37)) (q (w 0x197411a86f0914b 0x22a60228014914f 0x9e41d948ab8cde 0x22be0bc81a2915b) (w 0x22ce0dd88b18896 0x8b245ac7a301d9 0x5245bc16b0066 0xdfc33d48b98d56))) (q (q (w 0x1d7245ec67f1177 0x2cc3a448bf86fe 0x1fa407648c18ca6 0x106c3bc48c3832e) (w 0x2c432b48c5883e 0x15fc2f748c78cf2 0x232e3f380ec9193 0x16ca466c2a50899)) (q (w 0x108435c48cf8996 0x106435b48d18ef2 0x1af2468c8d1083a 0x1d72469c6ad0636) (w 0x1d2246ac6b10842 0x235e329876506a2 0x23660ba818107ed 0x236e11d81590441)))) (q (q (q (w 0x16f246ec1ab04c5 0x237e29185bd8ba2 0x97a470c5e70b71 0x177428a48e3905a) (w 0x72411448e58b76 0x16e2474c15511cf 0x172c24b44d189a2 0x23ae43c85cc8b73)) (q (w 0x87a476c52f04bd 0x7ca405c25f1016 0x1e5c0cc48ef8f2e 0x23c62ea84ba8f2f) (w 0x23ce096800709e2 0xed424948f582b6 0x23e6196849491ef 0x8aa47dc4690d01))) (q (q (w 0x17742dd48fd8462 0x23ee47d86828b77 0x1f560ca87d504c1 0x12ee25e84bb000d) (w 0x125a25ec5cf0bbd 0x14122e7c1f70f82 0x97a282c5210bba 0x8ac29785218462)) (q (w 0x1f7611887dc8bbf 0x1762267c4cf0a51 0x1edc24b45298a3e 0x240620283f491ff) (w 0x132e2d984cb0a69 0x16ce23382310969 0x12c2481c88703e5 0x119c25a4905880a))))) (q (q (q (q (w 0x872484c347120f 0x16d42cf4887910e 0x16d60e9821e8b3f 0x12ca2cec5dd0b39) (w 0x24361fd890b88ce 0x872487c3fb096d 0xf242234911899e 0x132428b81f29227)) (q (w 0x111a28bc1c90993 0xbf425b491587f6 0x15662ea8558922f 0x119c24a49198a7a) (w 0x153e2ea854e9237 0x113448ec3b5092d 0x1ae40d58612923f 0x248e0c381ad1243))) (q (q (w 0x7da490c78d1241 0xff42554925825e 0x24a61fe8440924f 0x111a495c5d10b21) (w 0x122c24f43d387a6 0x24b619184948917 0x127a497c1c9045d 0x21340ca43d187a2)) (q (w 0x142e2db850a9263 0x14f20a5c14b0401 0x14f6140800711e2 0x16de0e581d111e5) (w 0x1182257c4af0919 0x77410048f186fa 0x24d60ee822e9267 0x12c2421c8430259)))) (q (q (q (w 0x2d4327493785f6 0x220c1bb49398e6e 0xdac146836c9107 0xdb6165837a86d7) (w 0x1afa49dc2fd08bd 0x1304096493d896a 0x24fe42d830a8983 0x3a24a0c7bb06ed)) (q (w 0x77423249438102 0x251e2ee84e6928b 0x252610f883501d5 0x1f1625c87c50929) (w 0x1f241bb494b88d2 0x253644685e88f93 0x253e1a684b9067e 0x8824a8c0230141))) (q (q (w 0x20440fa4953906a 0x2556120825e9023 0x1162429c85304bd 0x113210dc3ef0436) (w 0x251c2b54957878e 0x2fc1a1879d0ad7 0xb5c168853c928f 0x256e1da844c92b3)) (q (w 0x25761318497034a 0x3a24afc7bb06f5 0xc7442e49618162 0xd0a4b1c9430102) (w 0x20bc1bb4965869a 0x14b42aa49678682 0x25a600382ad098a 0x11824b5c1dd0d49))))))) (q (q (q (q (q (q (w 0x10241ea496d83ba 0xe1c1fc496f88fe 0x211e46c884692e3 0x7d24b9c22b0d49) (w 0x25d6074886390c6 0xf424bbc4050d7d 0x1ed41bb49798812 0xe8425c47b58ac6)) (q (w 0x15fc2f7851b03f2 0x3b21d0c08f0afa 0x3a22bec30b10b6 0xd3c3e4495f92be) (w 0x23c42e80e892f7 0x188410186a690bb 0x18824bec0ff020a 0x23242b2497f81fe))) (q (q (w 0x260618688c98972 0x12e41a689770f1d 0x15fc2bb85ef06ee 0x1e7427284ed0bce) (w 0x41442386a689cb 0x234c27284ed81e2 0x1abc33286b1011e 0x17a425c45ef8d5a)) (q (w 0x25de0bc83f8908f 0x12f61a684bd0949 0x139633284e50d49 0x1afc4c1c24f0c89) (w 0x157a4c2c34d069e 0xe862bb83a10bce 0x157e1a689851279 0x77435183a106ee)))) (q (q (q (w 0x199404080ff09ca 0x188435a81c90d5e 0xc4419782f90d62 0x11fc23186ad12f2) (w 0x120425e86be89cb 0xd343e444bd88ce 0x10343c786bf127b 0x1994357897d0812)) (q (w 0x157e1a3855e92f3 0xe8604783a106ed 0x118c0e4855f09da 0x1a8c2f786a5097a) (w 0x199435888d312f2 0x1ad41fd86ad0d5e 0x17742f444bd8d7a 0x176e25c84ed8bb6))) (q (q (w 0x151c14045e9894a 0x12f627284bc8a8f 0xe1c22f896f0759 0x21a42c944bd897a) (w 0x1f0c28944e58972 0x1fc07f81f506ee 0x164e41684aa8a27 0x12aa2b2c57f0ac9)) (q (w 0x2602276c4b909da 0x133c2f845ef811e 0x20b625c82230f87 0x21a62c0853912a9) (w 0x17c428ec53b0a39 0x1f224b7c4b903ea 0x1eec07549798226 0x2606047896e92fb))))) (q (q (q (q (w 0xa3a4c3c0bf1059 0x103e35584bd081e 0x12e225ec08f01d1 0x37432247d78fae) (w 0xf4206ec0f101f2 0x129418888d308ce 0x179c06e85d90f92 0x1b403184b90bca)) (q (w 0x1abc1708665069a 0x1e3c20783fb0d56 0x1afc16082bf051a 0x9ac35340638816) (w 0x171206ec0f1020a 0xa0423c85450aea 0x1efc1db85b88583 0xf4435e88d31313))) (q (q (w 0x18c14782f105ea 0x1ae435a840f0d56 0x18e20486b10f1e 0x25da207c5410501) (w 0xeb2031c063070e 0xf1c24f454187aa 0x263623e84b09317 0x1a9a4c7c15507ed)) (q (w 0x41431089918412 0x15dc1bc899381fe 0xd3425c85e50bce 0xf4423384a4932b) (w 0x17bc1d18311086a 0x16442f285e70bb2 0x17be25c85eb0ba2 0xdcc05e89590615)))) (q (q (q (w 0x17bc14980ed01de 0x14ec2e884ef0ac6 0x26542f885eb058e 0x1a14354808f0972) (w 0x1ad43c786b90d66 0x81c19a4563869a 0x10d4252846707a2 0x2544bf80ec866b)) (q (w 0x540ef820100f2 0xe940978041007e 0x17642778591066a 0x179c29d85d10bf6) (w 0x17942f885eb0596 0x1e3c35c84b9132a 0x158c351834d0d6a 0xa3c15786ad0d62))) (q (q (w 0x19941f9837d0d56 0x2fc1a1433580c6 0xcd619a86ae89df 0x11f42b1c8d90965) (w 0xcd603183350d7e 0x117a2a2c5450501 0x179c2dc4591891a 0x1ad22f2c4b90bca)) (q (w 0x1ae446986bd1312 0xcd619a86b10f1e 0xe8c1d481510789 0xfdc0b9844a82a3) (w 0xcd603183350753 0x2fc05989830d49 0x179e48c8280878b 0x17ea2f5c2610d4d)))))) (q (q (q (q (q (w 0x41408186a7038e 0x15be2bf856e8bdf 0x1f222bfc7c30971 0xf44188866501fe) (w 0x11fc1e8832f0c42 0xcd403183a9069a 0x1f0c1d4878e8f87 0x1afa3e1c6b100c6)) (q (w 0x11fc03187c30ac6 0x23c0fa4335866a 0xcd619a86ae8f87 0xdda3e6c7cd043d) (w 0x15fc10f486990d2 0x1ae43c789888aff 0x1ac446983d30d6a 0xcd603183350d7a))) (q (q (w 0x1f1e25c87c706f1 0x2b41a04919869a 0x12e44a6834092ff 0x260e123822a929b) (w 0x12424cac3b50891 0xf1c2234997876a 0x266e1c383f29333 0x8ba19ac063066a)) (q (w 0x9e41c5499d815a 0xb8613b82e08717 0x12ba490c2591241 0x4940af44af85fa) (w 0xf061c883c082bf 0xab223cc39508f1 0xe441e142ad84e2 0x11ee1ca847a8787)))) (q (q (q (w 0x76223bc39508ed 0x49c0eb41d9824e 0x75609381d483af 0x100a09ec1230279) (w 0xe4c1ff44038726 0xb7e13982de87ff 0xb7216dc27305b5 0x48c09f42dd84e6)) (q (w 0xa561378294827f 0xe021c1c1290705 0x4a41c243818252 0x21f61c8887c870b) (w 0x23d24b4c27112d1 0x9cc4ac4125824a 0x256607d879c91eb 0x1a261c4c3000d))) (q (q (w 0x12fc00344c5898a 0x12fe278812c800f 0x4b2278c4f30259 0x13dc09644f389ea) (w 0x4b627c812c89eb 0xa0227bc53f0501 0x16b421242818a86 0x10962d5842489f3)) (q (w 0x12e229fc5f10971 0x177427144b98bda 0x137e2e884de89c7 0x160a270c53b09c1) (w 0x17542a4453b8baa 0x13f62ea84fc8a87 0x1612212c5d50849 0x175c2a845498bae))))) (q (q (q (q (w 0x13c62eb84f08aa3 0x161a27bc5d709ed 0x172427945838b92 0x103e2e4840e89e7) (w 0x1a2c2c5af0b11 0x16bc27a40078b5e 0xa062d7828089eb 0x137226bc57509ad)) (q (w 0x15d42ad44dd8aea 0x130e2ba84c28ab7 0x13622a2c5750a89 0x14b428044d98a5a) (w 0x144629685108a03 0xe0a262c52d0989 0x9d41c0438384ea 0xe1613a83848703))) (q (q (w 0xe021c1c38f0705 0xe3c1c24381871e 0x14b613c8388870b 0x522bac2790029) (w 0x9b400a45878d1e 0x16ae38e80148b13 0x522d6c66f0029 0x1cb400a45af8e42)) (q (w 0x174639480148b93 0x522eac7310029 0x181400a45d78e4a 0x6a620e81a88bbb) (w 0x15122f6c0ff12c5 0x250a18ac31f062a 0x8d412f431f817e 0x181615f844a8be3)))) (q (q (q (w 0xee61dc83bb1085 0x52e00580690295 0xd02347c7bf0a5d 0x176444684a90f4a) (w 0x110238ec7bf108e 0x15ac07547a58fae 0x258e3d384968faf 0x24ea4cfc0b30979)) (q (w 0xbd4232493b85e6 0x5fc22642f588c2 0x60425a49a1888e 0x23404384c49347) (w 0x94413549a581da 0xef61de8842934f 0xb82421c59304c1 0x13142c649a980de))) (q (q (w 0x26b634782629357 0x26be13187a9092d 0x112c22381a5076a 0x26ce16784629363) (w 0x23c24dac0b31285 0xff427648f18392 0xfec0d28842936f 0x210e1e38447089a)) (q (w 0x22d24dcc249096d 0xff43d249bb811e 0x114c26884a48f4b 0x1f9426680e8937b) (w 0x27062ec84a8937f 0xd024e1c68f04bd 0xfec22549c58ad6 0x12924e4c4ab138f)))))))) (q (q (q (q (q (q (q (w 0x21e419f845307be 0x273622883409397 0x115a4e7c4090895 0x211c38e85bb0392) (w 0x27461fd83f28e3b 0xc2a4e9c1d312e9 0x8400a49d58106 0x2766233845293af)) (q (w 0x15f24edc5450b31 0x2776191808101f6 0x172c12f85b30929 0x277e2b3885f0a72) (w 0x27861ff85450b4d 0xf0627885970781 0x114a278c9ab0701 0x26ae1848597873e))) (q (q (w 0x70c4f1c24504d5 0x279e1fe843c93cb 0x27a6262854d0529 0x12c24f5c0ad01d1) (w 0x27b624189a39346 0x110a4f7c4090891 0xd02265c2630996 0x52a4f8c0b306a2)) (q (w 0x95c25b414b80de 0x27d6087888293e7 0x12cc4fbc17b0895 0x179c16e49f98822) (w 0xf4e1c383d28bcf 0x26161a38985096d 0x27ee1b18365051d 0x131c2d449fd896e)))) (q (q (q (w 0x24de17c893693ff 0x129210dc21b0689 0x16941ff4a0187fe 0x280e1da89148b4b) (w 0x1912502c491094a 0xd02503c6a704a2 0x71c1354a09859e 0x283612a86a69417)) (q (w 0x1132507c2630d4d 0x15c16f4a11838e 0xd7a16fc309061a 0x10021afc40f0ae6) (w 0x10061db843d057a 0xdda509c4c70b35 0x285e2548a15903e 0x286612f882506ed))) (q (q (w 0x169e2a285a71401 0x25de1c389771335 0x27d2500c2490459 0x116c25949f5846a) (w 0x79c1174a1b8456 0x287e41580e8943b 0x8b2510c2a51025 0x5c60b88a23818e)) (q (w 0x115c1a082170951 0x211c2de888d10f2 0x10dc2494a25908a 0x289e11b879a886f) (w 0x1c72514c2310951 0xfe238ec46905aa 0x5a41164a2b82d2 0x2812517c245145b))))) (q (q (q (q (w 0x114a502c8790f4e 0x119c3e24a318702 0x28d64e280e89467 0x12aa51bc1530785) (w 0xfca40fc379103e 0xf341474a39880e 0x28f61e583ac9477 0xcbe198832f051d)) (q (w 0x982198c23704bd 0x93425b4a3f846e 0x1ac0f34a41881a 0x114a521c229045a) (w 0x802522c8450b7a 0x10344f94a4783b6 0x27661c089d89493 0x86c0ae82d90989))) (q (q (w 0xd244c285470d4a 0x1a1435486b30696 0x5761f483fb07de 0x191210dc2371105) (w 0xb661a3834f1492 0x12a21f4c5bd1089 0x5a4114498591c6 0x210a526c1dd1497)) (q (w 0x95c3224a4f846e 0x29461a3834f096a 0x1a9a529c3fb0965 0x95c3228253021e) (w 0x295e03f80e894ab 0x129252cc1dd0455 0x24561a685d9122a 0x111a52dc1c903e5)))) (q (q (q (w 0x29545294a5d8812 0x15dc2d88379087a 0x297e20984b294a7 0x26a622f89a908c1) (w 0x1ad2530c0530985 0x1adc20f88d1078e 0x153413f829494c7 0x9fe02984c512d2)) (q (w 0xcfc1a0801b005e 0xf422a6c30b0612 0x22e21e8c28b0906 0xab2241c041007e) (w 0xfca2a7c87b0a9e 0x279c35c48b98716 0x279e1d683b5078e 0x12ec1da82930745))) (q (q (w 0x11642338059093e 0x11ea532c37f08a6 0x299e229845903da 0x26f2534ca6510f5) (w 0x10ac163840f08de 0x15442c184f90702 0xac401782ad0aa6 0x1aa4359833f0682)) (q (w 0x15461048a0e88df 0x13e44c5854913b1 0x299a2a9c3970d72 0x170c2c585838702) (w 0x9fa4dec2810a8a 0xbc184830b0036 0x27660e2844a84ff 0xc744ea4a0f8812)))))) (q (q (q (q (q (w 0x131c0d9899093ab 0x10fc252854708e2 0xf1c35c83fd0586 0xc7431083ad076a) (w 0x1aa435983190626 0x16c44f385d90d0a 0xa3a4c8c6b70f7e 0x29542f549e793da)) (q (w 0x12cc10484390462 0x27b61fd852f14a6 0x2954535c31d0f91 0x1efc4f684b30c42) (w 0x2bc4d249ed87f6 0x6c14a40af81d6 0x129252ac30b0612 0x10a623484910852))) (q (q (w 0x24522a6c2d50a99 0x28142bd4915932e 0x28161bb89978af2 0x101451089370665) (w 0x24562e5891494db 0x245442f88e11355 0x28c24d5c2d508d2 0x245427c88e10a92)) (q (w 0xb5421384691356 0x15261cb88b889f3 0x1efc43c87a70851 0xdd42bb85790af6) (w 0x125c21882628853 0x26ae23484a88863 0x152a3dbc7b706ed 0x6cc263454b89ee)))) (q (q (q (w 0xeec09a83a49463 0x1294475849094df 0x11a4214842b085e 0x29c605680ea8853) (w 0x23c0764a738cca 0xf5c2a4854c94eb 0x19122a4c56910be 0x18c4cd4a77941a)) (q (w 0x15142e2847680c7 0x29ee1da87b094f3 0x1e7253ec3b50761 0xbac53c4a7f8fb6) (w 0x12941618a8183de 0x11fc22f4a838956 0x12ac54084a4950b 0x7cc048813e9503))) (q (q (w 0x131c27f81eb03ea 0x6cc12f85450a8e 0x20a421f83730586 0x27b429785b114a6) (w 0x1aa435987bf108a 0xc6424f83b50d0a 0x1a8c10486a70626 0xc4418e8621040e)) (q (w 0x13fe2338a28827f 0x26824f6c9410fed 0x24dc1474a29878e 0x160249bc4051442) (w 0xa3419947a18f42 0x25ac35143338512 0xe1c1e483ac92d7 0x294e0f0822e9443))))) (q (q (q (q (w 0x15dc42f85690a99 0x1f5c1a0454d86ee 0x2a1e10386208faf 0xe5c2a688d3063a) (w 0x1ab4354868507ae 0x11bc1bc4a898d5e 0x139c3c8888d0aee 0x1a8c04780ed1196)) (q (w 0xb5433283971512 0x11be1eb86ad0d5e 0xd04544c0bd0a9d 0xc4c2b782c31517) (w 0x1f9448c894f0632 0x1e3a546c2d50f92 0x1aa43598a8d08de 0x1afc35786650d62))) (q (q (w 0xf5c35c86ad0d76 0x1c7451286a488df 0x1af446984690852 0x1ad238ec6ad05aa) (w 0x26441a0887b14ca 0x16ec49582c30556 0xc4418c83130ade 0x211c4228919129e)) (q (w 0xe3446887c90fca 0x1acc355846f0d6e 0x1ab416a86850d52 0x1afc35d86b90e3a) (w 0x1c744c986b10d5e 0x1abc33286b10d72 0x752237c6bb0d7e 0x1c22c81d58a1e)))) (q (q (q (w 0x6c1cf808f08e2 0xc2418583fb094a 0x217c470854910f2 0x2f405f85770af2) (w 0xddc49e854d0172 0xe7e1eb82d512ce 0xfca238c3c714b9 0x25a238ec3f902f2)) (q (w 0xe2c38e49698562 0x264e23784711323 0x107c53183ad0d69 0xeb2512c6b7127a) (w 0x29a41a04a65878e 0x16ec49582a90556 0x211c422894f0ade 0x299435a841f0fca))) (q (q (w 0x289418883190626 0x1aac4c986b7071a 0x1ac434286a90d66 0x1abc35d82d50d7e) (w 0x114a4c9c46f0d5a 0x15a4470833f07ca 0x11a449e891509f2 0x1ac44c986bd11a6)) (q (w 0x1abc35d82d50d7e 0x37227cc46f0d5a 0x17bc08280f9140e 0x1994358846f09f2) (w 0x13e64bb878e88df 0x17be35786bf127a 0xe8c1808a8b067d 0x151421a858b070a))))))) (q (q (q (q (q (q (w 0x21e449582c31502 0x211c4228919111a 0xc4c4bb86b50f1e 0x1acc1eb85ef0632) (w 0x1afc33286ad0d52 0x123c35c844f0d5e 0x17be3ed80ec8603 0x1efc48c85d91505)) (q (w 0x23441fe87c90632 0x1acc24783010d6e 0x1abc35f86ad0d52 0x2342180c6b9089e) (w 0xc0446987c909f2 0x18e51080628603 0xcd619a83cd14b9 0x2041e6ca870d45))) (q (q (w 0x299227cc30b011e 0xac45444915870e 0xa3a4c9c33f0682 0x14bc2a84a079472) (w 0x15460d285509443 0x289620f8a290d69 0xc0419a86b70f92 0x1ada51cc6b108de)) (q (w 0xc0c4654a25944a 0x1314149815094d3 0x15142a383df0b32 0xaa415580b91502) (w 0x1ad4534833f0682 0x17642b7892b1452 0x28943df87e5108a 0x1adc51c83190626)))) (q (q (q (w 0x1aa4359848f066a 0x1afc33286ad0d0a 0xc04213844f0d5e 0x1a920a8c6b108de) (w 0xe8435181dd0fee 0x265c23384630392 0x1ad42c087db059e 0x125a19ac37700c6)) (q (w 0x1ad419a8309073a 0x15dc42f87c900c6 0x18e1bb857b0f4e 0x1a940ee87c30d45) (w 0x118a19ac1c9017e 0x1a9419a822b09fe 0xb3c07580ad017e 0x21e42c0851d0fb6))) (q (q (w 0x23f21cec3770af2 0x1a9435184ab03ba 0x2b405f808f07b6 0xe744b3830b067e) (w 0x15a443c80630d6e 0xddc2bb857910be 0x54435e88d30f92 0x199435686b10602)) (q (w 0x18e23786af0d7e 0x40c2fd81c101b9 0x94406ec1050d4e 0x41407c86a70c8a) (w 0x18e33286b100c6 0x5462a6841b0f91 0xf1405f8a2d0d49 0xc062b48341015a))))) (q (q (q (q (w 0x16f4423841b1379 0xb0c4c9856d111a 0xc4c180857706f2 0x1acc1eb81510632) (w 0xb5425086850d52 0x151a180c48f0d72 0xcfc16182ab134a 0x15dc266856f06f2)) (q (w 0x1efc3f283190626 0x1acc35b88d10f92 0x1ae416a86850d52 0xc044698150873b) (w 0x1aa435c839d07ae 0x15da180c6ad0d0a 0x22e21cec3770a92 0x1aec47087bf0aa6))) (q (q (w 0x154422543a187ae 0x101421383a10a5e 0xc4418e862111a6 0x1a143548405073a) (w 0xe7635686bb05aa 0x8ac1f281c908b1 0x15a447086a5067e 0x15dc05683c5017e)) (q (w 0xe861bb87c912ce 0x299c15485450b89 0x211c2b785bb067e 0x1ad41bf841f0fca) (w 0x234c18c831314ca 0x1adc1c683a10636 0x1aec16a8301073a 0x1ab435486b30d56)))) (q (q (q (w 0xc0625086af0cca 0xb3c4b3827f067d 0x1e3c20d838708be 0x15a442f83d70f92) (w 0x11f413fc3770aee 0xe7635c86850d52 0x1e3c2338a7b0921 0x1a1435487c904fe)) (q (w 0xddc2bd87a70d72 0x1abc356839d0d7a 0x10342b1427f8602 0xc0413f88d308fa) (w 0x118213fc6b100c6 0x23c0fa83890392 0x4fc3518829072e 0x11f43108207108a))) (q (q (w 0x23443e488d3063a 0x1ab435586b904fe 0x1ac403183010cca 0x12f44a183cc827f) (w 0x1ab423e84b3078a 0xda213fc4050d5e 0x119c48284b304ae 0xa2c40983b50922)) (q (w 0xfca144c4050512 0x9fc35e828907a6 0x16042bd87db0f4e 0x4fc202866506ee) (w 0xa2603186b10602 0x112c3c881a51441 0x234c18e827f0c42 0x199435684050512)))))) (q (q (q (q (q (w 0x4fc35880630602 0x144c3ce896a84ff 0xc2a144c1c90102 0x188404082891366) (w 0x217c24f89f9065e 0x16042bb8a630fb6 0x11f435583770f92 0x72441487c28513)) (q (w 0x81c23088450d46 0x127c310838914c6 0xa24188831d1316 0x1a92144c6ab08fa) (w 0x1a8c1f381dd0446 0x72419a84bd0686 0xf1405f8972866b 0x246c231439d815a))) (q (q (w 0xcd41ce8341059e 0x147426785690f4e 0x16042bb857b0fb6 0x1af446983770f92) (w 0x4fc13f86b70512 0x199435686b10602 0x37209fc0630d5e 0x4fc08280f914ee)) (q (w 0x18e358866500c6 0xec209fc1470765 0xd34357427f828e 0xa2603186b10d7e) (w 0x1a9435181db0739 0xc0607587f7100e 0xf14039811701bd 0x199418080eb0c42)))) (q (q (q (w 0x295206fc48314e6 0x17aa180c87b0a86 0x16fa19ac23104aa 0xe764de83010aca) (w 0xdec2bb885f09f1 0x1acc247839d058e 0xd241a584a10d52 0xe761cb83d705aa)) (q (w 0xc24180829b092d 0x15dc2bd885f0f4e 0xd241a586a90d66 0xcd425a43a1872e) (w 0x2114229843308ce 0x21641c085390b76 0xc0429d85670ac2 0xe841bd82c710f6))) (q (q (w 0x1ae4332839d0d7a 0xd2c1a386a90d66 0x18c1a786450692 0x1aec35682d50d62) (w 0xe5c14483d70d5e 0xcd420289f2866b 0x18c1a78645068e 0xcd614486af0d62)) (q (w 0x13341b680df0bf5 0x1e3c3df87e50aee 0xcd41c588190d72 0xd3c3228289068e) (w 0x37e35786b100c6 0x15941bd82c70601 0x23443df87e50aee 0xcd635486b30d72))))) (q (q (q (q (w 0x95c1cec413096d 0xd3c32283470743 0xa241cb8335079b 0x1ac403183490696) (w 0x1abc35d86ad05aa 0xaac26243d381be 0xa4402a854702ba 0xc2c18484590036)) (q (w 0x15942b7859d0b76 0x107c1bf87e5108e 0x37c35b83d30d6a 0xa2434286a90d66) (w 0x1ac403183490696 0x1abc35d86ad05aa 0x16c4487843c81bf 0xd1c35c88d10f7e))) (q (q (w 0xeb41e383b500c6 0x1aac12b82d9071a 0x1ac4031834f0c8a 0x1ac416c828882bb) (w 0x16ec53342d980c6 0x1adc20f837f108e 0x17140ae86b505b2 0xc6c46983190a8a)) (q (w 0x1ab416a80df06de 0x1acc357834b0692 0x128403186b10d52 0x1aba06fc6bb0512) (w 0x1334075415d85b2 0xcd43f2833b05b3 0x18c1a4834b11a2 0xcd633286ad0d62)))) (q (q (q (w 0xcd21e9c413088d 0x18c1448397079a 0x215435243358d62 0x157c2308231078a) (w 0x1af21e2c347096a 0xf14233847d092a 0x211442387a71066 0xcd435a8389083e)) (q (w 0x37c14486ab0cca 0x57435b86b100c6 0x11f4528415d8d5e 0x1abc06f828911a6) (w 0x37e0ae86b100c6 0xdec24b843b04c5 0x1efc41187a70a5e 0x124a0aec7e5108a))) (q (q (w 0xb54185433583de 0x41450680dc8713 0xb5418440dd8cca 0xd3c06e8644878b) (w 0x1ac403180df0d5e 0x11a442940638512 0x37e400822a81bb 0xa2604082d50af9)) (q (w 0x3b21e6c8310441 0x1fc40843df8102 0x11be267822087e7 0xd02241c17f0965) (w 0xe1c2a044f9816a 0x1b6c127864689ff 0x86a289c34d069e 0x5ac116421b869a))))))))) (q (q (q (q (q (q (q (q (w 0x15260aa81948a83 0x1b5a2a8c35b10d1 0xd6c441455388c6 0x5b4117455f8482) (w 0xd344138a3e8ac7 0x188634788028bd7 0xdb2322c23b0955 0x106449446859046)) (q (w 0x119c23485528d4b 0x2dc05d84c48aa7 0x1abe11f825e8d57 0x130a359c1a7097d) (w 0x100a35ac0b9017a 0xd3c4fa46b78572 0x1af6119825e8d73 0x1b2a35fc1a70259))) (q (q (w 0x67c1d84831869a 0x108420f86a30da2 0x204c434c6d3119a 0x217c18048cd854a) (w 0x15dc16a83490696 0x40c1b686c90d96 0x1b1402186670bfa 0x1074351841b0d9e)) (q (w 0x1b4436987b10dae 0x233436a841b0832 0xa5c18888310db6 0x67c0a44831854a) (w 0x1534365419f8042 0x40c34386c50d92 0x1a8c33380430bfa 0x67c22686d5083a)))) (q (q (q (w 0x1ec436b83d70762 0xa9441883110da2 0x1b541528868919b 0x21a646686d30832) (w 0x1f6c0b68a710459 0x8c411b85810d82 0x1b0c082888306ee 0x113433381a5037e)) (q (w 0x1b4c35188130db6 0x106c20f84230daa 0xa94188883110d2 0x67c1d842a58d9a) (w 0x1b4420c86d5089a 0xf1c418c6d3083e 0x1b4420c86d50666 0x22ca199c6d3083e))) (q (q (w 0x1a8c22f88310756 0x1b4420c86d50842 0x2812418c6d3083e 0x259a434c469069a) (w 0x104c36d48b3869e 0x17f4225810310d2 0xf1c36c8043033e 0x1b5c1c683ad0766)) (q (w 0xa3c17d82f11062 0x199c36686cb0666 0x107c35186d50da2 0x1b1c36984210832) (w 0x112a0cfc2a50622 0x20c613583338302 0x4142fe86c3038e 0xe7c434c0f10206))))) (q (q (q (q (w 0x1b341a686670d92 0x67c18886870d8a 0x22e21cfc6cb0dae 0x204c2028a6d078e) (w 0xe7e0cf839f0db6 0x233617d82f108bd 0x20041a689ed0d81 0xbc449b84630db6)) (q (w 0xc44363828d05f6 0x112c0ce83f691a7 0x11c469828f080e 0x199c3668869008a) (w 0x1b1c36884230d46 0xe7c365819f054a 0xe1c4668a06833b 0xa94363839f033a))) (q (q (w 0x12644d4419d833e 0x1ec41c384ff119a 0x1b0412784b6873f 0x1b6c32387f70816) (w 0xd1c1a6834f0fb6 0x40c1bd81510b02 0x1b2c36685fd0596 0x1b1402186670d92)) (q (w 0x107435183d70d0e 0x12d428986c0880f 0xd343ed86db0fee 0x40c1b681510b02) (w 0x1a1c36280430bfa 0x1b34333841d0d46 0xbec17c83d70d92 0x1b5c203828f0d96)))) (q (q (q (w 0xc4420d86d1073e 0x1b540cf86c7054a 0x5b41164151833a 0x67e2348490833b) (w 0x1ee2152c34d06e9 0xd3425242fb90ee 0x101e1a38376873f 0x102e1bb882f067d)) (q (w 0x12661a2888f0611 0xcde19b828b0671 0x8aa19cc1c1134d 0x17c07244ff83c2) (w 0xfc433405f81c2 0x1ac114482f8082 0xf1c1d84869845a 0x23f605a88da91a7))) (q (q (w 0x982494c0b301d5 0x43432049378462 0x236c2948926821b 0x74c22a45298476) (w 0x114c47281f691b7 0x173a472c49f08ce 0xeb41d983b5025e 0x25ae0dd844a8b9f)) (q (w 0x65a4b9c86b0329 0x78c232450b8a16 0x265e0b58a1c9327 0x9824dec1490765) (w 0x87a4f9c2350216 0xafc1b449039206 0x115a4fac4b50966 0x16ec22b49f983a6)))))) (q (q (q (q (q (w 0x281e4358192940b 0x23ca506c1d303e5 0x7ca50ec275071e 0xeca510c52f10a2) (w 0x16ec22c4a258042 0x23ae47584a69473 0x29460e582390439 0x12ca531c47d1351)) (q (w 0x78c2068a69849a 0x11f4230845f00de 0x29ce047830a94db 0x180253bc2410ca5) (w 0x29ee37f866b0206 0xfd2541c35b06ed 0x23c4084a878812 0x1bc51581e29023))) (q (q (w 0x14fa544c46108be 0x6f438449119222 0xcc4eb4a8b8c2a 0x8b443489d78346) (w 0x19bc547c161151b 0x12cc17e84889523 0x13ea54ac4b71527 0x23ac2494a97808e)) (q (w 0x50404b820091d7 0x118417a848c9533 0x1ede3db84949537 0x2a7611781750455) (w 0xeba54fc3870765 0x2a4c5204aa1870e 0xe92520c24d081a 0x934521458f8b1e)))) (q (q (q (w 0x122648b84889527 0xfd248bc41312d5 0x12242434aa3881a 0xd341a78660890f) (w 0x1b9c1a786488913 0x2a9e2028448954b 0x2aa6263858d0705 0x1224328835b0ead)) (q (w 0x186423486149557 0x2abe2de8456955b 0xe22558c47d0965 0xdfc36847b58f6a) (w 0x2ad60b683f89567 0x235a4d9c4671365 0x1b423148d79556 0x288412e44ff89fe))) (q (q (w 0x18c0a186789443 0x2a1a55bc421083e 0x5fc0d14ab982ca 0x1042d64abb82f2) (w 0xedc21f4abd807e 0x2b0621181ad157f 0x1122561c0250155 0x1e841bb4ac5878e)) (q (w 0xfa61f484548f43 0x112a563c4050965 0x16741f54ac9834a 0x5641f54acb908e) (w 0x2b3e1a68672959b 0xd1c25b4ad186ee 0x2b5608989ac95a7 0x1f4e1bf87d30971))))) (q (q (q (q (w 0x18c256bc2450459 0x1d8a56cc31b0646 0x2b6e56c863d063a 0x2b7639c832d0c59) (w 0x7a622e806f03d1 0x117656d8add0e89 0x2b6e3ae831d0c6d 0x2b7e31d831d0ec1)) (q (w 0x124a01ac0350345 0x25dc33f490d921a 0x295a571c67915c3 0x21d41bb4a5781e6) (w 0x1556280855495cb 0x1ffc2fb81150ce9 0xd1c4878440822b 0x1fee21087fa8fff))) (q (q (w 0x29ea1c6c2790719 0x2b6456e490f822a 0x26d607989b494f7 0x179a094c1291439) (w 0xe5453c45e784e6 0x153e138854e943b 0xee22afc10f0abd 0x107c3e943b98722)) (q (w 0x100620d84008fa7 0x2b320f0c1e109fd 0x3c4cb44ff8842 0x29e611a879a932f) (w 0x2b363b280f90cc1 0xe8a56cc2411309 0xdfc1d24add876e 0x2ba6411837695cf)))) (q (q (q (w 0x20fa09ec01d0279 0xe12575c0110026 0x1e9c48e4aed8b1a 0x2bbe0bc844a923b) (w 0x25aa458c1431161 0x58c00a4af18302 0x227a0b1caeb03be 0x24ec4d44aeb876a)) (q (w 0xf0e50983c295e7 0x1ce2455c0471155 0xfda509c7490712 0x11a43a34af587f6) (w 0x104c2254af78e86 0x2bee03280c895f3 0x8aa57ec043023d 0x5e44b54aff818a))) (q (q (w 0x2c0e032822a9603 0x112a582c4051371 0x77454d4b07880a 0x2c2e16a84529613) (w 0x2c36209848714bd 0x115a587c1790451 0xd443a944d189a2 0x14aa589c65d1623)) (q (w 0x11a436c452b89ea 0x2c5e0368464962b 0x8ba58cc2cb06f1 0x92c1164b1b8066) (w 0x2c7e0ee8228963b 0x8ba590c11b04d5 0x28c42a34b2380ca 0x2c9e0b081a2964b))))))) (q (q (q (q (q (q (w 0x9140b48b1f1481 0x2cae19183889653 0x322596c3b10cf1 0x5ec01a4b2f8066) (w 0xd6c33a48b7916e 0x2cce0bf8a949663 0x26ce1a089b30951 0x1f943df856f0bb2)) (q (w 0x19e259bc231166b 0x1efc4e04b398836 0x19fc4bb867a9383 0x2cf60e981f49677) (w 0x21a2427c84f04b9 0x10843b74b3f82c2 0x2c43284b418846 0x2d1607587f71687))) (q (q (w 0x2d0a5a3c86b0ff5 0x9241144b43817e 0x104c0e1844a9693 0x18b41f986c89697) (w 0x188c18e8288969b 0x2d3e40886cb0d9a 0x2d46047807f0c59 0x2d4e05a80bf0c81)) (q (w 0x5325aac0b30c91 0x2043714b578042 0x1b225acc6250cd2 0x2d465a886230102) (w 0x2d6e07d80ff0c15 0x14fa461c1391185 0x2d1c29f4a07940e 0x4400980ca96bb)))) (q (q (q (w 0x2d8604781f696bf 0x7cc1d2846711e1 0x1e9c414892b0926 0x2a8e0b48aa291e3) (w 0x97a5b1c1ad04c1 0x10141fb4b6581fa 0x8ac05680ee96cf 0x2dae3ed80ee96d3)) (q (w 0x1f94110818f03ed 0x13a426688331052 0xb643f24b6d89ce 0x2dbe0d588b485b3) (w 0x27e25b8c08f0ce9 0xe6c50649f985aa 0x14fc2e5851d0926 0x204c2424b738f7e))) (q (q (w 0x115c19d84a8890b 0x20cc2dd8879043e 0x11dc28885c69027 0x1c1a0ebc1ed03ae) (w 0x200a23bc9230f1a 0xff427f45118b26 0x1e360de826a8b27 0x8a4491c1fb0345)) (q (w 0x9dc143859096eb 0x774231428784f2 0x2dde0e0826a8b23 0x97a1e6c3cd0685) (w 0x1e440754b799036 0x97c5bec52f16f7 0x2e063ed80ea96ff 0x274a4bec97d06ed))))) (q (q (q (q (w 0x1d025c1c6c916a2 0x2924209873f0832 0x2e1e0a18aba970b 0x9725c4c23f098d) (w 0xde25c5c4970f52 0xca42a382c30802 0x28c42e34401864a 0x124c19281ef08f2)) (q (w 0xee25c6c25f092e 0xd4c2a343b986ae 0xd3439b4b8f86ae 0x11a423a8aa89723) (w 0x2e4e0a283b29553 0x2c6a5cac1430765 0x3144104b1b82d6 0x25ce4b9853e972f))) (q (q (w 0x3a25ccc41d16b9 0x10c3034b9b80f2 0x1d0c57b88da973b 0x2e7e05f82da91b7) (w 0xedc56e813d0749 0x2b760b2888a827b 0xde2475c25b11d5 0x10643d24ba1869a)) (q (w 0x249c1ad864e8f4b 0x20825d1c231048e 0x237c10e4ba5808a 0xa744f048df88aa) (w 0xddc25582e30562 0x208c2ec834106f2 0xf34293851f0ade 0x8dc1a680bf0442)))) (q (q (q (w 0x2e9e39b83cd820a 0x1cda5d4c0bb0975 0x2eb61108bab817e 0x4144768baf8a3e) (w 0x13cc2d24bb18df6 0x55411b8bb089e7 0x225c22645a58df6 0xff45654bb18e82)) (q (w 0x11bc29f4acb8832 0x19c42d2873888df 0x271c3a045a58dc6 0x2ed608289c29767) (w 0xfec5dbcb910955 0x97c298887907ee 0x2ee639c8237020a 0x19c25ddcbb50e71))) (q (q (w 0x2eea5dcc6fb1772 0x24f439b4bbb846e 0x2ee65dc873e977b 0x641c086ab0b19) (w 0x7cc59e821f11b6 0x1c3c428851f11c2 0x74c11b84a10d22 0x10b44f040198e86)) (q (w 0x129c17482a1057a 0x200c24a84931356 0x6429785cb0bb2 0x1cec387874515ee) (w 0x1d0c37d82370942 0x2eec37d40198d92 0xf745d742a18ce2 0x21e411b8bb7046e)))))) (q (q (q (q (q (w 0x8dc082825f0a62 0x1ce215ec7390df6 0xaf429742e9820a 0x1bec174823704be) (w 0x16945dc86710542 0x2fc2bf42a18dc6 0xb8215ec6710e6e 0x7e217ac46505ea)) (q (w 0xf8c1a145a5825e 0xa742f343e38956 0xddc1bc82b105c6 0x22342bb89650682) (w 0x20842738791009e 0x1cec02280470fee 0x1ce42f3c34d017e 0x1b8c3388737089e))) (q (q (w 0x21e444689b29007 0x1f9e3f387f69367 0x4644d34baf8e6e 0x2ede09781a2934f) (w 0x87c29384cd0fed 0xa742a74bb9817e 0xc41f382b105a6 0x25941a0837706f2)) (q (w 0x20cc44685770446 0xd343fb84e70f22 0x2fc36481d30e76 0x1d0c39b86e30e72) (w 0x2efe0db89a69777 0xaf411d864f1706 0x74c3388737017e 0x1d0c3388bbb0d92)))) (q (q (q (w 0x200e15088030dc6 0x3fc3278bbf0c59 0x20d40774bbb81f2 0x2eec39c48358442) (w 0xa8615086711006 0x200e39c845d0f95 0x1f1a5d0c2cb1741 0x2f0639c82cb06b6)) (q (w 0x25225dccbb90e6d 0x2c825e1c23b0162 0xd3450f4bc5837a 0x97c37d4bc7817e) (w 0x2dee5d58b7a9793 0x2f265e48bcb8a5e 0xd1c165882704c5 0x5fc0dd84b70e82))) (q (q (w 0x1ce408b8607034a 0x103456e48278df6 0x106420d873f0e7a 0x209c56ecaf90e82) (w 0x1d1c3718bc90462 0x6944d648278542 0xde41fd8ad29793 0x14dc46788230882)) (q (w 0xb2c1318ad38a6a 0x2f3e5e486fa979b 0x1d1a5e8c46711ed 0x1d1a5e9c2a104ae) (w 0x2f3c5eac2a115f2 0x2f325ebc671104e 0x2f4c5eb8741036a 0x45c39c8607104e))))) (q (q (q (q (w 0xa843a386710df6 0x2f365048462904f 0x1b4039817d01b5 0x1cf41c3846505ea) (w 0x1d0420c841b0e7e 0x1d1c56e82570376 0xb2c39c417d8542 0x1ce45da86fa97a7)) (q (w 0x209c338817d0462 0x38402f89d697af 0x12dc38881790306 0x2c925ecc2a10e8e) (w 0xc941198b258586 0x1f144d68bb50f8e 0x2ac4259874508ce 0x1bec348873b0e1e))) (q (q (w 0x139c4468bcc97b7 0x12b405f87f7179b 0x1cdc14b873917b6 0x1d045ec834713f6) (w 0x5f45e78bd717aa 0x1d1c3718711104e 0x9820bec6710542 0x2c45be44ad96fa)) (q (w 0x2c416c482784c2 0x2c411a8b7e979f 0x1b8c0be864f0df6 0x1e7439b417d8ce2) (w 0x98c297879117ab 0x2de25ebc671034a 0x1f125bcc6fb0462 0x119c23e874508ba)))) (q (q (q (w 0x2fc5e6879c97b3 0x2f6425a83470e6e 0x1d1c3718b7915ba 0x25ba56ecb510542) (w 0x2f5c56e4217842e 0x1bec0be867116a2 0x54c249417d8dc6 0xd3c27c4add8b96)) (q (w 0x11ee173847a89f3 0x1cda27ec4fd097d 0x6d45ce4b798fee 0x2f5e20f873c979b) (w 0x1bec3718b7b11d9 0xa845c2874696f7 0x8c41508747096e 0x74c15e4b8596f6))) (q (q (w 0x2ebc3714bd98e86 0x25225c2c671170a 0x2c4364874303a6 0x1b8c37d864f046a) (w 0x25260be8671170a 0x3aa5bdcb7b0ce1 0x2ebe3278b858162 0x1ac030818301c5)) (q (w 0x12dc22d81e91326 0x8d432781e5096a 0x1b8c4a48b7b0462 0x60e37d82a10e8e) (w 0x7240e9817d0e85 0x19c20bec6c90dc6 0x2fc5be41e59772 0x155c0d882cc83d3)))))))) (q (q (q (q (q (q (q (w 0x151c27b812d1462 0xde417182b10a8a 0x15dc277834106ee 0x1fdc2738791111a) (w 0x1ce405f81e904c6 0x193c4fd8737052e 0x1c3c0f282350466 0x1bec38886910e76)) (q (w 0x5f40c183470ce2 0xba415087470dc6 0x20b20bec6fb0ce2 0x11f425a41838186) (w 0xba620f87be83cb 0x18b45a889590e6d 0x2efc10744ef977e 0x106416c494982fa))) (q (q (w 0x1d04058840d0e7e 0x252432784b70826 0xa843a387391776 0x2f524a4c17d0dc6) (w 0x11741bb85810fb6 0x256639c834716a2 0x2e043a085811631 0x5f4129894896f7)) (q (w 0x252633882a10e8e 0x4743038af916f5 0x193c058825304d6 0xd1c5dd8959177e) (w 0x1d1c0be8949036e 0x19c439c86e30542 0xa8412987469293 0x2eac5c1495982fa)))) (q (q (q (w 0x25640f282090e86 0x1ce437186711776 0x5f415087471292 0x1f6c2778bae96f7) (w 0x181c16583790b02 0x2d2c3a08347037a 0x13be33887391776 0x181c05f82cb143d)) (q (w 0x19c41a3811b0e6e 0x9ac1048b5115fa 0x1ce45dd84ef12b2 0x25245a587410dc6) (w 0x1d1c5bd867102fa 0x5545d3417d8542 0x64150c38707f2 0x1084211873f0e7a))) (q (q (w 0x1cec3878bb5083a 0x2ed200cc6fb046e 0x2e4452744ef8846 0x107421187410e7a) (w 0x1d1c0d28a269293 0x256637d8671020a 0x2bf623383111315 0x13bc5d881ad144d)) (q (w 0x41400c894912b2 0x1bec11b86ad0e72 0x5f437186710e8e 0x221e44381f28033) (w 0x1d0c4a4c3871535 0x1b2444381c903a6 0x108c39e84210e7e 0x10844bb873e92b3))))) (q (q (q (q (w 0x5f435684230e7a 0x23de3d388f696f7 0x8741be8523075e 0x1d0c57b81d311be) (w 0x1cf437186c916f6 0x1d140be86ad0846 0x237e194887c8a47 0x1b8c4ac812f0a45)) (q (w 0x1cda291c17d0d5a 0x74c50685151026 0x1d1c4b8874315ee 0x148c0aa818f0e8a) (w 0x108439f86e30d92 0x5f435684230e7a 0x204e47781908a47 0x204c477c12f0765))) (q (q (w 0x108c39e83870d92 0x25660e484210e7e 0x1cf4210873f1292 0x2e0e0be86ad0846) (w 0x172c24a88df0925 0x166c1c088db11c2 0x1a4439d84c70b1a 0x1d1c11c84230842)) (q (w 0x4c4409459b95ee 0x2e0c3a181d30b36 0x1ab439c86c90dc6 0x204e291874502fa) (w 0x236c042808b09e1 0x145426685bb01de 0x2834348870f0a36 0x55c10c89710e86)))) (q (q (q (w 0x148c4098155031e 0x1cfc33886c90dc6 0x1ab4211873d0842 0x166a278c74502fa) (w 0x2834443885115ba 0x74c57b818d0316 0x1d142788b7b0e86 0x1ab439c86e30d92)) (q (w 0x8245a644f182fa 0x1ce450886070206 0x1cf43d8874303a6 0x13c444b86c90e7e) (w 0x107421084230e82 0x640be86ad0dc6 0x11cc1dc44f18ce2 0x129c2558805074a))) (q (q (w 0x1cf41fd837d0272 0x5544b883f707f2 0x1b24348870f175a 0x14fc26787450d5a) (w 0x211449587bf0bb2 0x6621dcc7470e72 0x1b2428ac73d0272 0x7ca291c17d0d5a)) (q (w 0x1cf42918139042a 0x5f435686c912ee 0x4c40f945238dc6 0x5f429183b88b37) (w 0x1b8c29f851d10d6 0x164c5d984fe8773 0x4c4263858d0706 0x1cec3fd8199034a)))))) (q (q (q (q (q (w 0x211c2ce886b0d22 0x14fc267815914a2 0x2dc0e8882c8a47 0x14541cb8522900b) (w 0x113c1dc873f02b2 0x21ac0be86ad0d92 0xee637187470a7e 0x66409b81310251)) (q (w 0x2944402882d0176 0x4a629f84cf10d6 0x163426381311419 0xaf411c8b730702) (w 0x1474348873b07ae 0x1cfa28ac1d30a7e 0x74c094851502b2 0xee43a18af711b6))) (q (q (w 0x1b243a288450b7a 0x19c4371817d0d5a 0x2ea2094c4f10e8e 0x82431640b7816e) (w 0xee63f284cd100e 0x4c428ac0b7097d 0x20b45288199026e 0x148e29f84cf10d6)) (q (w 0x1ce427883b90251 0x6633880190d92 0x55c09b81310b6d 0xee60e189ce8253) (w 0x13c621081591221 0x16dc2628aed14dd 0x13bc33841d183a2 0x1d02277c6fb0e72)))) (q (q (q (w 0x13bc3564805954e 0x10144cd44ef82fa 0x10843a0873f1027 0x640be86ad083a) (w 0x1cfc202888a91b7 0x1d040cc815502b2 0x14e4435825d035a 0x1ab437188db0a7e)) (q (w 0x14fa46fc01902fa 0x2884443851d0316 0x237c3a181d3141a 0x5f435686c90dc6) (w 0x236c5da8670910f 0x97246fc73d0e72 0x20360c6818f101a 0x14e410e818904b9))) (q (q (w 0x2034423853f1066 0x221c46f874303a6 0x5f435686c90dc6 0x13be27786fb0e7a) (w 0x20360d281ad1761 0x1d04443c4051331 0x116246fc73d083a 0xe0423dc45508f6)) (q (w 0x12fc263853b0b8e 0x28861c38a6c9223 0x7cc528c2150331 0x14fc435851d14db) (w 0xeba537c4230272 0x2a9e1c3846117a2 0xad420181ad0ff5 0x2a9c39f83ef07d6))))) (q (q (q (q (w 0x131c2d481c9042a 0x2b7611986910e76 0xfbc416802f14c1 0x25bc54f873f02b2) (w 0x12fc29d838315ba 0x4bc09b8131025a 0x21ac28e87a714da 0x211c29f88450b3a)) (q (w 0x1cf4119844f11b6 0x1bec277874514de 0x5f435680190942 0x1cec34886e30d92) (w 0xf242424a618e1e 0x12dc259836313f6 0x10843a0873f080a 0x60a1e4c711083a))) (q (q (w 0x15c16d84c302ae 0x16ec22a845908d6 0xfb20c1c55b108e 0xbc40187e10d6e) (w 0x24c261809d0226 0x56441680b700a6 0x14ec2d481830702 0x4b425f84c709ba)) (q (w 0x1474506859b026e 0x14fc4b7859d0a72 0x1d0c0e983c9108e 0x1c3c537873d14c2) (w 0x1ab436486910e76 0x1ce400c84a102fa 0x8d432782330462 0x1d1437d86e309de)))) (q (q (q (w 0xcbc56a862c85b7 0xed43a0849f035a 0xdf429683a5080a 0x7941b183651352) (w 0x1ce4388847d1562 0xfb609c8423072e 0x24ac1f68a0d0e85 0x4e429f88450a3a)) (q (w 0x8d432782310846 0x44c57485a087db 0xcbc39f862d09fe 0x127c1be83870622) (w 0x27ec1b283cb1352 0x7941fd834706c6 0x1ce4388847d1562 0x237c39f446b8e7a))) (q (q (w 0x30c39b44858842 0x130c060873689bb 0x56441684dd0ab7 0x14ec2e3847b0702) (w 0x4c409684bf098e 0x16ec28e8a0d026e 0x74c24288470a7e 0x1c3c1f6846b0e86)) (q (w 0x8c425086910e76 0x123c11a864f0466 0x1b8c37d84ef05b6 0x640be86ad0d92) (w 0x4e4211819885b7 0xed41db880487db 0x6c0cb83a7034a 0x55c0e881f70846))))))) (q (q (q (q (q (q (w 0x1cec387873f07da 0x74609c84230d22 0x7ca1d3c1590331 0x74c0e843ed8272) (w 0x147449583a707da 0x4e429f884510d6 0x94c54a41d18846 0x236c3a0873f080a)) (q (w 0x5f4356841d0842 0x25c21f6c2db0032 0xe9c39f819902aa 0x74439e853f10d6) (w 0x13be48989fa874f 0x4a411084dd0b6d 0x4dc348873b0e1e 0x10fc3a045a18262))) (q (q (w 0xebc48083fb076a 0x62435bc3871116 0x13c410e873f02aa 0x1cf41d3812f0b42) (w 0x16c4423883303a2 0x11b422a43a78f7e 0x16862c5812d0702 0x55c50681370ab6)) (q (w 0x16d4278821d0b36 0x14741d3874303a6 0x211c29f88330b76 0x1c3c0e8873d07da) (w 0x1b2437186910e76 0x1d1400c817d0d5a 0x2224206852c83a3 0x7cc12981c91562)))) (q (q (q (w 0x14fc28e8139072e 0x2d2c3a0841d0d92 0x1d0420e86c917b2 0x21ac0cc43a79696) (w 0x13fc1fd8ab08ab7 0x279a2cdc37d04a6 0x26a4145828d1276 0x874292859f0b36)) (q (w 0x56423e87110392 0x1b8c00c8a210e7e 0x211a145c17d0d5a 0xa2c444859b0b3a) (w 0x1d0420e8a210e7e 0xb6c1d3873d1696 0x1b8c0be86ad0032 0x107415e41d183a2))) (q (q (w 0x1b8c0e8874303a6 0x1d040be86ad0d92 0x74616d80191696 0x117c037c06f03c5) (w 0x29bc371428b9112 0x5f435686c903a2 0xaf62ad853e851b 0xfb429f886b14a1)) (q (w 0x1ab40e8828d0e7a 0x1b240f986e302fa 0x1cf41f6853f0a3a 0x119c21b43a7851a) (w 0xad425984030ff6 0xe0c27f83ef07f6 0x12fc263853b0b52 0x72c10a8aa70e7e))))) (q (q (q (q (w 0x1284348873b0392 0x4c4097873d0462 0x120425a41cb889e 0x20b45d586708707) (w 0x62435b873e886f 0x72c21b815502b2 0x21ac423859d0e7a 0x16c442287a70a7e)) (q (w 0x24a0c4c12f0f7e 0x115c47c8325173e 0x136c25f81ef0f8a 0x131400384bb0aba) (w 0x1cec3878b3d00a6 0x147442385bb0d22 0x74c42287a70a7e 0x1d0c0e9882d09ba))) (q (q (w 0x163423684c68127 0x60c02b838108ae 0x60e42385bb0b42 0x130c0c180ef0ce1) (w 0x5640ab82190b42 0x6243a181d30126 0x16ec1d381370262 0xfb43f28847099a)) (q (w 0x1a4439d870f0e8a 0x5f435686c90dc6 0x1cf40e887390032 0x166c39f4093851a) (w 0x74c3a18a211112 0xa2a0c1c6c90392 0x288423e873f0b36 0x640be86ad0dc6)))) (q (q (q (w 0xa3439e809305b6 0x14fc28e81f28313 0x19c41048b508397 0x60c364882d042e) (w 0x1cf424288470b3a 0x131402b8b3c8517 0x115422b83810b1a 0x5640ab891103de)) (q (w 0x72c09b81310516 0x14740c181890e86 0x211c29f859d0b76 0x1b8c348873b0e1e) (w 0x1cf40e884a10d92 0x1ab41468485091e 0xb6c00c809302fa 0x15e5a886708033))) (q (q (w 0x26ca049c7e90329 0x1cda0bec34d017e 0xa8439e41838bce 0x107421084230e7e) (w 0xe020c4c73b0e1e 0x72e2c583d90732 0x41422781830dc5 0x1b8a0c1c7390ce2)) (q (w 0x60c4e186ad0312 0x8dc39c8671020a 0x178a0c1c6e30e8e 0xd3405f89ab1702) (w 0x1ce439b8105046e 0x19c43a287430dc6 0x5f20c1c7470306 0xfda0bec0bf10aa)))))) (q (q (q (q (w 0x5fc1fb418982ca 0x105451d41d182e6 0x8720f7c44b089a 0x28740f689e102b2) (w 0x12ac25482b905d6 0x14c414e851f10f2 0x9842f5821b0a5e 0x272210dc34d046e)) (q (w 0xa2e298821d90f2 0x5542f18af50955 0xd3405f83cd1702 0x1ce439d870f0e6e) (w 0x1b8c3a383d7046e 0xba45d8428d884e 0x1cfc0dd825f0a5e 0x1b8c3a38237051a))) (q (q (w 0x19c421386ad0306 0x181c5d08736851b 0x1efa150c7390372 0x68c0a1873d0836) (w 0x14bc29b88230542 0x1d1c11b825f02ca 0x1d0400c86ad0dc6 0x8dc5da42a1851a)) (q (w 0xed440a42db8dc6 0x106416d873885d3 0x1d043a382a10e7e 0x19c2146c671051a) (w 0x984297879116f2 0x1b8c3a38237034a 0x108c4e142a18df6 0x1d1c11b82a11762)))) (q (q (q (w 0x1bec14681830dc6 0x6b40f482608307 0x1d1c0c18737046e 0x19c437d828d0dc6) (w 0x7a60d287fa8307 0x60c146c1050ce1 0xeca0c1c7390df6 0xdfc22c42a1871a)) (q (w 0x60c48b874085b7 0xe66118879a85d7 0x1b8c0d28bcb04c5 0x5940d143a78ce2) (w 0x106c39e83d98286 0x2e3413143ed8032 0x100220ac52f0b96 0x125c0d98233098e))) (q (q (w 0x16c42e5826304be 0xedc3df852f0aee 0x1a4439d870f0e7a 0xf5c25087390dc6) (w 0xf643a283a707da 0x20821d3c019074e 0x116c1008a99012a 0xe3410881750966)) (w 0xd40d188af0766 0x1ac0190286 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(12,12483739734),(26,5132063718714041873886259923247190),(43,100065759379479),(47,8117414157133615882380),(49,1425454),(55,116010960470195),(73,1292593569416470570),(87,1012721393541574235948188950557),(91,117570471193471488694116358),(110,37783396492985339442855968),(111,73449401725068866288173190),(134,702614870398582801),(138,9664208929),(146,2170465435547780508135207559380998),(148,2028404386284037923464322595741730),(150,1819509228529057826),(158,59488916139414104623763767096611553320),(159,127008761110663),(165,1035943925054292115),(168,119309226336310),(174,36574175502952482124341280),(175,1342130966160039946),(177,601696894284350887331099623488),(184,1058449279075721355),(190,8458542304514273450104985848602655),(193,138551351525462),(196,15839617199),(206,1058449279075868826),(207,13872514559911175979096),(212,13577348635934796931113),(229,1819515279668748387),(232,1925297),(234,14757656497436332810258),(235,36272091640008663909163026),(236,11289920815357093109778),(240,1099011912359174291),(242,1139547611231649980),(244,1360184401426079791),(247,1121528812595069104),(267,4058558448232655183894),(269,11419319741546961422224856298497859665496098856992),(270,15385670021749374943292),(319,127558852468871),(320,14794739153262386675778),(323,138555110088899),(324,34759975017706602023346201),(325,11843895159597141033020),(326,53332085841953),(330,1468229558448218118),(336,133056612327590),(338,12987070831177367224400),(342,1486246156249423882),(350,60476293988390),(352,2515308503280075497729613917339700),(364,60475287265306),(365,13651108587333000773682),(366,12470512451469814947858),(367,846853145309220565352855535686),(368,14228807826),(372,1040455771018879081),(373,864793394781487190),(378,133605830836370),(381,12654903332112488210463),(384,56826565873199333472240387547522990146),(394,122408203798455938494070850),(399,86441553801713006451875865),(407,1121515617918664857),(408,1441220604597854240),(409,16174784688),(410,1693419987324608565),(411,16644776088),(412,106113610784913),(431,2515266406971510306941989988876316),(437,16913244316),(438,12987016787981636993041),(448,194620672491619),(449,1139544311153205436),(450,194621209395299),(452,12618090910408166268950),(453,16242229475),(454,16242262243),(460,851240807075020832),(462,139104395952316),(463,14020088509751603503195),(464,139104395952285),(467,5132063719014613045221951476867104),(468,16175169771),(476,16175161537),(478,20106865608529699711243525526577807394),(480,277330306866276256178634031138),(481,297137347494842340577020018722),(482,12618090910408166268998),(484,5132063721131893495085172481769519),(486,170159794802593255868650828357602610855967),(488,9335174029561080512725),(489,16980517096),(495,1288077324331507737),(497,7708172341677700124820318760296474),(500,522480786076352562),(505,247725469443809305),(511,1639371844329750604),(513,1639378441600868428),(515,1585388571379564576),(517,29319845736440270149992480),(519,14647165200672710262850),(522,560805946174095100510472327351181949288480),(530,14352071353534306369582),(532,309521584070648515997811310680),(536,931027628072796170682523721760),(558,16644243545),(565,42041886288384958145472215909275230255),(567,495428948319354906),(568,136905372819687),(571,8855301942176215605295),(572,13724936101522781667380),(573,921139219441970303187357696050),(577,139104597016753),(578,9335173958633989521455),(579,1117027414004564156),(580,1134992874514653275),(581,9298280542513307254996),(588,27506309415048039130251290),(598,2398346971950310744090),(599,136355885326525),(604,3473518),(605,14351864145614343323654),(606,10551929453568162258970),(607,1747451634491129890),(608,282280554242613596177530372114),(609,14942159955973048975366),(610,15089733908562725388294),(611,1842027226665910306),(612,231450889044006),(613,34156213156227836360917024),(614,3514655),(615,3547451),(616,1715935237420761138),(619,3318037),(620,3350805),(623,3449113),(624,3547417),(625,3416349),(626,2941038),(630,563010433809350716),(631,76473450484245343789138077),(632,481918149437308975),(633,277331515939669825596508405794),(634,1805998429646946338),(635,14499591248083033849922),(636,12765583798204147130397),(637,873801694353678470),(638,1328616869145673762),(639,13355929156955920621615),(640,3350827),(641,11179569179659203772447),(642,2580783),(644,60476361138214),(645,34156213156227835220058150),(646,3186995),(648,37782916774043986845720624),(649,57128644878783260614418486),(650,2028404386283927193453136806371334),(651,231459210584102),(654,3547447),(655,3383611),(656,175934544551968),(657,170159462373815660608977650023685861687327),(660,309519165923766777377276010522),(661,1427696060947824674),(662,15705358563),(668,3547457),(669,3187043),(670,2028448957264014187361744988487686),(671,3539054),(672,846779546028163211),(673,3187015),(674,14942313105852063088706),(675,15052993570294320398402),(676,1360181103092432943),(677,12064621030353373036610),(678,156547503123621811077211596800598703620128),(679,32040223946946570214768650),(680,4612122915974116802589),(681,63475320946320323218677814),(682,2711851),(684,3187027),(687,4612122915974116933661),(689,1058448728716075162),(690,3514711),(692,3383643),(693,2842911),(695,3514715),(698,124804368777350),(702,3247018815222586794006),(703,495428948319420442),(705,61816607172050968150277726847409750098),(706,3285347),(707,80273610948643),(708,80273610948675),(711,15237506058024618049574),(712,1099011913835569335),(713,109412398870107956040917039),(715,111829918476953286232129607),(718,3416427),(719,3481963),(722,1396207697397170198),(723,517249969260297448407461202620828462153794),(725,80273610948709),(726,80273610948638),(727,1035908187906162790),(729,139102985822269),(730,11585073225236054728730),(731,2028404386284037923460473700827142),(732,226507516346456),(733,3416435),(734,3449203),(740,1089951383434608754),(743,8523413642095958089750),(744,1080944184179867760),(746,1116972981198831736),(747,1053922586415644778),(749,3121262),(750,657604719695413264),(751,15200959387733858983968),(754,66527836307544),(756,563013732478582876),(757,309514329630138468605683433504),(758,3579060201952221806617),(759,238046415151126),(760,1441187618846146589),(770,132505983885488),(784,563010430923399216),(802,14020088505352482938909),(834,15827815375332907941905),(839,2629742),(850,13577366650333239574576),(853,123615100291544634567647238),(855,1441220604597805088),(857,117269494144196338226946082),(858,122407096840658888262115334),(860,29319808829428677921341469),(862,1441187618846318624),(863,122105197422654854925770786),(880,837749804301860922),(910,1925346),(966,869298093920878737),(967,131956831797359),(968,3383583),(969,2629919),(970,1445673074652561430),(971,1400679960406212646),(972,1117019159009239136),(973,495431697165582368),(974,10551947470165694996502),(975,86447346525242053827764246),(976,3579082729848245190688),(977,157784281055264),(978,563012083009585200),(979,3449209),(980,3088705),(981,176479737380968),(982,4464634540573453582368),(983,837722313356206107),(984,133606435258599),(985,3383599),(986,284755528881373903497283764246),(987,4464634536726975152160),(988,12986944725439260139551),(989,2892063),(990,194065950040086),(991,3383406),(992,3088695),(993,1396163716932059167),(994,66528239009880),(995,495449291499372576),(996,495449291499438112),(997,495449291230937120),(998,1589803657770450970),(999,1080943081916342302),(1000,3481959),(1001,517972787932479526),(1002,33247858386374253621887008),(1003,3394610782210772688922),(1004,194071923425368),(1005,3547423),(1006,102814672461867),(1007,1022595298862823700555704303647),(1008,1441214007527989280),(1009,1080949679992873053),(1010,3506286),(1011,495445990749503519),(1012,2482463),(1013,86441553801713007995387935),(1014,708131022280062442320593084447),(1015,8855139778499468304443),(1016,1058439924568932382),(1017,886420383052296136777274245190),(1018,131956831281259),(1019,1288079525166710815),(1020,10551974509357860085791),(1021,1360145915297792047),(1022,91280762353386738126553118),(1023,911200340408615246573121175600),(1024,8965991420966902775942),(1027,1288082823433150489),(1028,16980541611),(1029,2398346977998832664602),(1030,9186937963152710967343),(1031,2398346977998832746528),(1032,391843407506702367),(1033,1139544312562671847),(1035,1139547611231568050),(1036,139104396075234),(1037,176473763995670),(1038,2398346971950310744086),(1039,37782916796576829731733536),(1040,80273610948694),(1041,3514721),(1042,2892097),(1043,19647258443765337676832797),(1044,3449143),(1045,1292586425543950368),(1046,495428397959561242),(1047,100065357209654),(1048,132504104599712),(1049,3416379),(1050,2213875024314985824278),(1051,851266649558089786),(1052,80273610948698),(1053,707150362641645626),(1054,1134987379708313724),(1055,864771402066083904),(1056,80273610948704),(1057,616566985867709920896671514656),(1058,3440750),(1059,3407982),(1060,139102986444960),(1061,1040432131049119914),(1062,3481903),(1063,4058576463180450881574),(1064,3383607),(1065,4464634531777360658464),(1067,157783609884694),(1068,3449175),(1069,2810143),(1070,26599578080272879938953242),(1071,3383639),(1072,3088727),(1073,157783609982998),(1074,100065961238662),(1075,819735405792378934),(1076,103366643761299),(1077,3547439),(1078,106115489980576),(1079,139101174358176),(1080,1040432131183337622),(1081,136345415245854),(1082,136351656386614),(1083,2892119),(1084,3416445),(1085,14315123807345938333762),(1086,13282155690358707970088),(1087,1139516821147631770),(1088,103366643826827),(1089,29319845722916825407553568),(1090,129758144192687),(1091,1139547611097555175),(1092,1139547611231699122),(1093,1094504467595583658),(1094,3416411),(1095,2842967),(1096,1094503917571162290),(1097,12765664863547799822362),(1098,1139547611231748312),(1099,1121524407836917846),(1100,132504104698016),(1101,139104395731104),(1102,131957099716638),(1103,127558852468911),(1104,1035891143059628115),(1105,1134992872366907451),(1106,8486340029205837258813),(1107,8929061886975671803965),(1108,106664373141638),(1109,11745247262),(1110,15503745190),(1111,130303940485286),(1112,1085494516071661743),(1113,29319808829438021958082586),(1114,292760366205886486),(1115,102816082608267),(1116,133056746578150),(1117,1053905541636317214),(1118,1089999759597133854),(1119,1053905541636317280),(1120,85768349671451),(1121,272377940511996783909891465238),(1122,131957099716711),(1123,1035913683047768091),(1124,2809966),(1125,60475287265302),(1126,133605831155925),(1127,3481969),(1128,131957100232815),(1129,136905372786854),(1130,128654538301536),(1131,16912711773),(1132,1925309),(1134,1441187618040840209),(1136,3383667),(1137,209461327659040),(1138,5050894460773731803735194545209366),(1139,103366643761203),(1140,103366642786347),(1141,309521584107519482296655028257),(1142,226503757889568),(1143,15503999015),(1144,1042418959786439299165665550374),(1145,247607957051741242705001398278),(1146,2028466291749516060052333485178886),(1147,231462835003508),(1149,1135043453391888414),(1150,94905289007702009469853725),(1151,194071923327064),(1152,1139543212648317098),(1153,2213875031463086571546),(1154,1139544862318485724),(1155,139102986403957),(1156,139100838338653),(1157,139104060145781),(1158,13873091057497521627240),(1159,12886081569),(1161,132506990731465),(1162,1121529914053189863),(1163,16980517039),(1164,4612181467718820167712),(1165,206724628684888),(1166,231462835003480),(1167,1693485962854604888),(1168,1080959577744744497),(1169,824257149912080554),(1170,170435509936150),(1171,14020088508102268911676),(1172,1288079523354763293),(1173,3449191),(1174,1693419988130127897),(1175,102815746965555),(1176,1914090317993599018),(1177,1094477526070509718),(1178,1094477526070542490),(1179,1441255788969852960),(1180,85767678812187),(1181,133605831188693),(1182,4612181467718820233248),(1183,1292581477406097430),(1184,1292586425544015904),(1185,10551929440923711389721),(1186,1094498968359362743),(1187,27808651491856696322809878),(1188,9298276039463637147826),(1189,563016481593213016),(1190,495446542653210650),(1191,4612181467718820184138),(1192,84628054184646193696653329),(1193,1292566082363932698),(1194,1441220604597633053),(1195,136905372786864),(1196,601693871821921604457302712362),(1197,16174678121),(1198,113650834045416353091297312),(1199,29319698112917294823981078),(1200,10551803340134145040406),(1201,231455318671448),(1202,12765709902292852490266),(1203,29319845736440270149648410),(1204,32039522930116279035576326),(1205,16175169711),(1206,1099011914909311159),(1207,60476830924822),(1208,133606435250346),(1209,60476361138218),(1210,2029367045683685834774),(1211,16309379303),(1212,4058720595963397283865),(1213,4058720595413641199645),(1214,3579082729846030458906),(1215,1558330689396105298),(1216,495443791457959967),(1217,869297544366366874),(1218,4612208486566060326944),(1219,4058693556221140877343),(1220,544997684701618264),(1221,1121530463808970968),(1222,1139547611231781084),(1223,15839617067),(1224,16242270438),(1225,8966135548799832473746),(1226,132506990280809),(1227,8929066404873044705419),(1228,136905372827879),(1229,133606502392039),(1230,102816283967515),(1231,86441553801710807428620317),(1232,1974504),(1233,16980541660),(1234,1012721393541574235948188950538),(1235,106114684526745),(1236,134156727894228),(1237,14020088512500852293692),(1238,60477501997088),(1239,4464580488581832114208),(1240,8892393559566422908960),(1241,1032515441575152628765896966170),(1242,10551947485558790660121),(1243,4612194985665601699900),(1244,1139540462862344379),(1245,3210026233041032314911),(1246,1040455770951762054),(1247,495413553277386774),(1248,563013732478451772),(1249,60477502095392),(1250,1292583676697788442),(1251,16174678125),(1252,14020610960294868123708),(1253,69293514628534381390676508779802746962),(1254,104576400452743212436971546),(1255,16175161520),(1256,15772434541),(1257,34758794277436860271902742),(1258,12618009843415447429145),(1259,7158129430352400441490),(1260,16175169681),(1261,13318999627365622546498),(1262,4464503924087350042641),(1263,103674724075314193145274400),(1264,277331515939669829996165791810),(1265,106115422879904),(1266,132504104689824),(1268,252561531298705554139634548742),(1269,1288114707726852118),(1270,29319845736440268606144543),(1271,132506923630768),(1272,12765709898993713274909),(1273,11806208973588706598929),(1274,1139544860371943580),(1275,16175169725),(1276,111829918476942290041921591),(1277,1139532215182966941),(1278,9335115460773275992221),(1279,1643868843061608482),(1280,1139516821147566234),(1281,16174129257),(1282,1878064824006098994),(1283,495422350444281894),(1284,1558361475721682970),(1285,1085473625686147217),(1286,1396179110363324454),(1287,16175161489),(1288,132506721984657),(1289,1540294300922478614),(1290,1715924790516842528),(1291,37783211944482009621430304),(1292,3579082729848245288992),(1293,76473524271219437389439130),(1294,297140974714950986839901093940),(1295,29319845686869884500394006),(1296,9335174031210683621558),(1297,846779545692643467),(1298,15503999111),(1299,4612181450124486377504),(1300,16712081639),(1301,15772434619),(1302,129205234262170),(1303,129205569806490),(1304,123616834470152191827386402),(1305,134698295476312),(1306,27808651527870649867649046),(1307,13282196222757367775281),(1308,1878064273109434418),(1310,136904701657289),(1311,11806479192865622065184),(1312,1139547061408850107),(1313,1089974476467519658),(1314,522480786076352594),(1315,842273746773524627),(1316,139103993299101),(1317,129205234262194),(1318,1094503914685292727),(1319,616566985867709920896671506464),(1321,1094477525197996179),(1322,103375185313602399407587400),(1323,10551785325185745502233),(1324,1094478076094898330),(1325,170436315242534),(1326,16175161576),(1327,139104597450940),(1329,1139547611231699156),(1330,136905372786914),(1331,921139219441970303187357958226),(1332,139104597409979),(1333,4058720595963329904665),(1336,157240564908063),(1337,12617969311018801094687),(1338,1288077325875019807),(1339,702630267789516861),(1340,4058576462630694944797),(1341,10201538649),(1342,15503507561),(1343,15975290227836303171606),(1344,517249969341432039186687935647780430217282),(1345,12987070831177165439005),(1346,1121529913046376658),(1347,132506923581610),(1348,1099011915513610422),(1349,8929021365024385925136),(1350,7158183480145401471146),(1351,873801694353686703),(1352,846779546095443998),(1353,1139543759182545066),(1354,1139547061408858300),(1355,106665245892783),(1357,1135043461848514738),(1358,12550815898),(1359,133606435250342),(1360,1094503917638443174),(1361,139103993348283),(1362,837755298839748666),(1364,309521584144385946649568280610),(1365,138548934877277),(1366,9298248963432396005392),(1367,1896079222515580978),(1368,1139547611231781052),(1369,8486321992267675230262),(1370,129207784399023),(1371,824250548479680542),(1372,132506923581615),(1373,15906234534),(1374,9799082014),(1375,111225640025578960065454128),(1376,111225640025577860217970735),(1377,65289410570967669760229521),(1378,1121528814205984944),(1379,1139544862318485692),(1380,16175169585),(1381,563012083009732650),(1382,1134992876326101023),(1383,68725987057694),(1384,12987070831177165439006),(1385,6511279937255747590003686883328032),(1386,495449289687171097),(1387,106115422830746),(1388,4612208486566060097565),(1389,1053925882802675799),(1391,1089954680358510679),(1392,129208119345182),(1393,129200267509790),(1394,106394622530856391981580320),(1395,108203104102101054196080678),(1397,127005875363945),(1399,16174678187),(1400,16174784687),(1401,134156727894237),(1403,1135040155125456982),(1404,16980517040),(1405,85772310077578),(1406,1121528813869506649),(1407,846779546229514387),(1408,16174669995),(1409,846779546229465235),(1410,9335137998014611202235),(1411,139104396075184),(1412,9298276039463032807607),(1413,13651113095330339184727),(1414,1139547061408899260),(1415,130304745889970),(1416,1089939836951568413),(1417,1089956880120168541),(1418,9150404784419448447030),(1419,1094498966211616915),(1420,12987016787981905428497),(1421,102816284008587),(1422,102815746990234),(1423,1094478076094898346),(1424,869298093987963025),(1425,842270998262898835),(1426,153824247165813226898073070772647151149090),(1427,102816149790886),(1428,9335169523210190807223),(1429,103367622207080622914215958),(1430,127554489729054),(1431,10470252690),(1432,68725718106141),(1433,1139547061408465073),(1434,601692660903849129569289732122),(1435,601695987405275505502815215642),(1436,126451421405214),(1437,127001244287006),(1438,1396179110363324438),(1439,103366643802259),(1440,128658296397871),(1441,85765866643483),(1442,1288115259294613535),(1443,1950117466483327023),(1444,1139516821147631786),(1445,16980517057),(1447,55011733120625824411942943),(1448,100065758928919),(1449,85768014356507),(1450,6862891406993494630427),(1451,15436529831),(1452,102264782405655),(1453,79167052046361),(1454,495454786842656815),(1455,13087752347),(1456,1396163716931960863),(1457,11806425149670160719904),(1458,1441187618913247257),(1459,139104396075178),(1460,10552384389708092006422),(1461,238046348001302),(1462,86742641432381106170314774),(1463,2398288416358994722833),(1464,52782397054999),(1466,6936818045462236225706),(1467,106115489857681),(1470,176473763995674),(1471,292766963275653146),(1472,238046415151130),(1474,1288061931168718877),(1475,130307631538351),(1476,123617277192009961460531234),(1477,4464580488581832212528),(1479,123315045737123898500644930),(1480,68725987057750),(1481,127008761045127),(1482,127008761110703),(1483,6899789433930282745942),(1484,508965585724768303),(1485,1288112508703596570),(1486,11744755728),(1488,106390084321065885076029457),(1489,7707793551371443539972945437532246),(1490,96217066422358),(1496,1121493071755526230),(1498,495449289687269407),(1499,96768768688167),(1502,4612181467718618890272),(1503,106114617417881),(1504,37783101322561060226703377),(1505,4611951758295341195293),(1506,869298093920854161),(1507,309514329630138465305336471574),(1508,97314161565728),(1510,788192062968700977),(1511,495428396751511581),(1513,62128178995217),(1515,126451287154774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076535,get4 s2076535 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076535 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6cc11984fd0279 0x24ac131825f06fe 0x1efc422852f082a 0x1a4439d873d076e) (w 0x1b8c3a2801903e2 0x2f2401a413d8832 0xe9c39f8419027a 0x60c25087390df6)) (q (w 0x1f2201ac6ad05d6 0x10340c4413d868e 0x22244048922874f 0xd1c3e343d988fa) (w 0xfac1fd8439096e 0x8c42e3847b042a 0x98c12f86bd1462 0x211c297859d0b76))) (q (q (w 0xf643a1837f0f7e 0x123c25086910e76 0x1b8c20c80191792 0x85639f873d0a5a) (w 0xe3446782e90885 0x181c55885350596 0x6e40bf817b04c6 0x1cfc20c8019034a)) (q (w 0x5d455882a085d3 0x50c17481a3115e 0xd41d38019042a 0x1bec39c86ad05d6) (w 0x2f2422540358306 0x856202873d0846 0x10144cd817b1619 0x1f8210ac215160e)))) (q (q (q (w 0xbae20e82e98d1e 0x60c37d82150e82 0x263c1104215806a 0x8d4130852f0a3e) (w 0x1c444fd89390c9e 0x104c0f4844a87b3 0x1b8c210853f10d6 0xfb64ff840283d3)) (q (w 0x10063a081ad1731 0x7a639f86e303d2 0x13fc1f782b50805 0x10844b944158b3a) (w 0x110e20384b6886f 0x60c37d821503d1 0x5ec58341e9806a 0x101445c84051562))) (q (q (w 0x11ee0d28b06842b 0xfb226dc47d14bd 0xfbc0c982b50266 0x12e42ce884d09fe) (w 0x136c3a1837f108e 0x1cec3cd82310466 0x108c21384a10d22 0x203a099c6e302b2)) (q (w 0xfb637188890392 0x131c15a85a90805 0x16740e784ff07de 0x1d0c1bf884709e2) (w 0x1284348873b07da 0x1b8c0ac8423084e 0x211a0e7c133034e 0x16a43a1837f082a))))) (q (q (q (q (w 0x8c411984c709b6 0x56409981a7039e 0x108c10a873f0a5a 0x1b8c348873b0e7a) (w 0x221c099c4270942 0x8560ac87d4839f 0x8540d284131589 0x1cfc1cb84850dc6)) (q (w 0xad61c683ac842b 0x8c411a864f08d6 0xe5c1e381cf042a 0x222a099c6e30266) (w 0x6b41cc41cf82ea 0xd40998741083a 0x8560f486fb0306 0xe6625c81551261))) (q (q (w 0x1034558838b07ea 0x4cc3a081ad083a 0xec4097884e87db 0x100e1e581ad083a) (w 0x55c10c854f0685 0xc9c1d8812f0326 0x15a441182c306ee 0x14bc29b8ad30f66)) (q (w 0x1cec10382630c5a 0x6b420e80190dc6 0x100c39b83cb052e 0x103425b834707b2) (w 0x1b8c1eb821507da 0x4cc3a081ad0e72 0xd437d818303d2 0x55c200873e82af)))) (q (q (q (w 0x1b8c01a81e90266 0x27f201ac1830df6 0xa3401a41339226 0x12c201ac6fb0e72) (w 0x108c2424157868e 0x1fec28282208327 0xd344f641e982b2 0x86619c8034842b)) (q (w 0xa5e3fa88c50edd 0x1b0a1ecc1ab1105 0x1f6c1f6c66b14ea 0xd343aa44018b02) (w 0x125220ac78b0807 0x11ae2e5825f0946 0x2864242c231167d 0x268433e44b190ce))) (q (q (w 0x98c24b81b5076a 0x11c02284b114ea 0x1e9c2c087db0a72 0x1f6c1f683770af6) (w 0x177a1f6c3770b02 0x29d440887910392 0x1bf436586730963 0x19f21f6c3ed069a)) (q (w 0x13761da84db889a 0x1c3436d84b10d05 0x100c1bb43ed87da 0x1a0453a87910aee) (w 0x2502201c78b0db2 0x13c653a84b1869a 0x22ac41e883b10ce 0xfb406380c5008e)))))) (q (q (q (q (q (w 0x12aa1f6c2130806 0x1e0c22583fb090a 0x11c1a68ba10baa 0x1e8a201c755008a) (w 0x97c11f84c70362 0x15dc2978379171e 0x100a242ca750f22 0x139c3c888790aee)) (q (w 0x21d43c5868114ea 0x48407883ed0636 0x8c451686d287db 0xd3449e83d90842) (w 0x2b421ecc6cb0d86 0x14dc3c8882314ea 0x13c437e44038a5e 0x13f620188dd0cd6))) (q (q (w 0xf641a680ad12f9 0xf6627e86cb0cce 0x2b407584b10d95 0x14960d589ba8a0b) (w 0xf6438686db0d06 0x1c2c292868087b3 0x18c1ec831b10ea 0x115a1ecc0f107da)) (q (w 0x5cc11643ed85aa 0x6941a688830462 0x1b0c33385050d96 0x100e20182628a0b) (w 0xdda2adc7db14e9 0x100c37e834d0802 0x1a0a200c1a50a0a 0x100e38686db1376)))) (q (q (q (w 0x100a282c34d0f41 0x1a02200c1a50802 0xc6c43a870b1376 0x3c41ec81a50802) (w 0x1006097819087b3 0x108c33d854d15c5 0x5ac511458d8842 0x166e0b98b1c82d7)) (q (w 0x24f22cec54d15c1 0x198c339834d0b1a 0xbc2a7458d8cda 0x14fc19f83410842) (w 0x112c1fd8a8105aa 0x2e841bc8783058a 0xc4c18c8755069a 0x15c418d876b0e5e))) (q (q (w 0xdda2d0c5e30b02 0x15dc24a825f0946 0x13a43c887a70a5e 0x128c53a85f68947) (w 0x180430c80f10bfa 0xe1c17a45c78636 0x183c2a6861503ba 0x24f421084230c22)) (q (w 0x17e43018609069a 0x1514357812c8bbf 0xb140d8852f0bcf 0x29d424289bb0f22) (w 0x1a3e26684bc890b 0xf661ec85c70c2d 0x2c9c0fd81a1045d 0x1ade2518a710b8f))))) (q (q (q (q (w 0x1e8649981bb0f01 0x5040cd883b045d 0x11a41a687a103f6 0x208c24a837706da) (w 0x98c29985370f4e 0x2a420cdc213034a 0x66c2e386b701a6 0x26843a8419b81e2)) (q (w 0xddc1b683b5069a 0x14dc3d38823092e 0x18c0d582630a66 0x66e09080f10336) (w 0x171e0b0824b16e9 0x98c3c286850a6d 0x171e2e381a50376 0xed43c2859b0899))) (q (q (w 0x3ac24b836d015a 0x14dc3c887a71046 0x6ac131852f0a66 0x66c34185c700c6) (w 0x66e09080f10636 0x38a2cdc24b152d 0x2b4071cb1d02ee 0x98c297879101d6)) (q (w 0x92c2cd80630356 0x3c40cd87310d02 0x92c07145c78242 0x3ac25886fc8d0b) (w 0x1c2c18d8685015a 0x4842e3866b0e1a 0xf6405380a501e2 0x342cd85fa8963)))) (q (q (q (w 0x31c06285dd0bbe 0x185c18d81210d0a 0x29c1ec84b10c32 0x33c12f43d981e2) (w 0x208c29784bd06ee 0x33e28d8851099a 0x10ec0d2844d0f09 0x14bc24b8263076a)) (q (w 0x257c27487910f4e 0x2cc3ab443b81d2 0x1984341808f0876 0x156c2c044b18db6) (w 0x1e4453a45c786ee 0x177e4aa85dd8a5e 0x1b0c18d835b0b8d 0x19ac386870b0c96))) (q (q (w 0x15e410e86d48bf7 0x157c1bb81a5035a 0xc6c323835b0482 0x23c25180ec843b) (w 0x190210ec31b043a 0x12c418d821d0aa2 0x1fa40cc421d8636 0x235c4be44b181da)) (q (w 0x10843e446b7815a 0x10240b483f68f43 0x1fa60bc822c8fab 0x200e22587f58302) (w 0x191a402c4210f7d 0x1904251880f94ea 0x234240ac31b0aa2 0x5e40b081691362))))))) (q (q (q (q (q (q (w 0x252c06e8231045a 0x154454e81dd0cba 0x128c320881514e2 0x1bf2251c31b0aa2) (w 0x1c242c882cf13e2 0x1e9c24a846708d2 0xddc2bb857b0ad2 0x19ac32585fb06b6)) (q (w 0x2a72251c31b0946 0x205605685fb8392 0x5a403188050efd 0x97c118822d02c2) (w 0x21562c085770a72 0x2154444c8d706ed 0x128c34186b70e1a 0x27643c144a38636))) (q (q (w 0x1efc25583fb0856 0x14dc43c882306f2 0xd6c120852f0a62 0x1c2c3c5865f12aa) (w 0x3c41ec81170946 0x8c42ee825e87b3 0x1ade02380628bbb 0x1a1242ac24b0455)) (q (w 0x2df446e48ab814e 0x22ac056859b0d62 0x1c6437f80f10cea 0x26aa45cc3d90c16) (w 0x1d8423482d509a2 0x482268c1c903ba 0x177c36648b99172 0x1d9437f86530cea)))) (q (q (q (w 0x124c18a81ca8bbf 0x3741ae8455094e 0x1e9c3b089ab08d2 0x77447087bf10f2) (w 0x14bc29885330392 0x1c5c3ac8955153a 0x1d9437f86530482 0x72e4d9876081bb)) (q (w 0x2b418acb7d12a9 0x194c33a85df01ba 0x1d8c3b288b9022e 0x37607883d90dfe) (w 0xc3a1aeca750d95 0x20721ecc26f04e6 0x29945a048b98356 0x23c46548db91a2))) (q (q (w 0x1b2a47cc5fd11bf 0x6ac21b4911927a 0x6ac4eb8062886f 0xb245c74923834a) (w 0x1292498c37706f6 0x2e3c2a383790572 0x98a49cc3190626 0x24e449841b18362)) (q (w 0x1d2c34981b1098e 0x10ac4f049398c12 0xc4c1c9897d87b6 0xde425282b10632) (w 0x24e41a6896506ee 0x26861ed89e09273 0x2ce24f3c42300c5 0x27f644e867d12ee))))) (q (q (q (q (w 0x5a403184210cf5 0x2e2412f49ff82c2 0xb140d885e69447 0x1f1c29783190626) (w 0x179e1a687bf127a 0x19ca518c42100c5 0x19dc33686630bce 0x23c43184bc9477)) (q (w 0xd04181837690c7 0x15a441180e914a3 0x98c29785370f22 0x1b2c006834d1246) (w 0x89c43185fd10ce 0x24e2113c0ad0392 0xf6435782d5143a 0x216429785770682))) (q (q (w 0x1e44162888d10f2 0x12f450f84e709d2 0xd341898319011e 0x18c21086d29273) (w 0x18a530c16102d2 0x2d84131818d02c2 0x13a43c888290a5e 0x8a416c8a61097a)) (q (w 0x31406980ad044e 0x89e34280f1018e 0x15a44118a5103e9 0x98c297853710a2) (w 0x27fc11489230392 0x314339834d0bce 0x19dc3368663015a 0x38c342c24b0cde)))) (q (q (q (w 0x89c2fb86670496 0x29e08b80f1014e 0xa52071c52b0485 0x10843bf42278a96) (w 0x90e0b0816900c6 0x218c12f81eb01c5 0x12f43c8852f0362 0x3340788213015a)) (q (w 0x45c30c86a10eda 0x29c45586db0d06 0xa561a684a8814f 0x29a295c2d51299) (w 0x191a053c0dd040e 0x1ac064454b811e 0x5b44b848ab8066 0x3a418189f09247))) (q (q (w 0x255429787910ad2 0x294632386cb0aa2 0x53c21983db09e5 0xf6432187e51502) (w 0xc644b282b116c2 0xddc32a8651047e 0x15dc4aa826304be 0x21e441488590a5e)) (q (w 0x13a43c884cd111a 0x23c25e8a1f09ce 0x1942536c8d714a2 0x223429789551126) (w 0x29b425e84e70f22 0x2b424788d714a2 0x1e14562877694a3 0x5e403181ad0272)))))) (q (q (q (q (q (w 0x694118822902c2 0x14bc5b0826304be 0x13a43c881c91052 0x294436d84bd10c6) (w 0x29c05680dd01e2 0x29b6021806294a3 0xec01689650ce5 0xde415d840f09a6)) (q (w 0x15a4271882301a2 0xc4c29785310a6e 0x9042a889550632 0x19dc34186411662) (w 0x4840258a510cda 0xb605380f1015a 0x272201dc1c91021 0x10ac11686d502f6))) (q (q (w 0xde45da84ab14c2 0x14c429b88791046 0x191c1ad824112aa 0x29c0788a9d0076) (w 0x210c33e42bb805a 0x134e211841d0cf2 0x9044e1812114da 0x524e4c0f10c82)) (q (w 0x272406e4a518082 0x19024e4c2bb014e 0xaec4e48a6f86b6 0x5ec56240a7814e) (w 0x204434142bb8302 0x1b6c0788a9d0392 0x374103802d014e 0x112c0e88704805b)))) (q (q (q (w 0x1c1c54083fb07b6 0x2e8415882c905aa 0xd0c50f834106ee 0x223443c85770fca) (w 0x139c3c884cd069a 0x123c05680e90dfa 0x1b0a053c6f70e02 0x272633581c91022)) (q (w 0x215254bc34d0df9 0x1b0c04780a71392 0x45c386866b0c02 0x272609080a781e2) (w 0xac418c897d1501 0xd0c1bb82d105aa 0x223443c857713e2 0x26fc50f84e70f22))) (q (q (w 0x1bdc38080b3133e 0x3c437e808f06b6 0x19ac386864b091e 0xb406e86c3014e) (w 0x2b44e28a70805b 0xd6e10380dc814f 0x26643ad402d805a 0x3c4408497d8ebe)) (q (w 0x2a660e486cd0cea 0x1d6c3af812f11a5 0x6ac211841d0322 0xf1c0a283b091a7) (w 0x106420f875f0eb6 0x234c031816d0eba 0x8a42758155109a 0x34c07489bf1082))))) (q (q (q (q (w 0x3c405680c7018a 0x23c54c867510aa 0x1bfc06e86750242 0x34e016860b0d9a) (w 0x218a06ec1c90b49 0xb543b041459182 0x139c44689b313e2 0x23040a2899f0392)) (q (w 0x194c3b288d70e92 0x3c43b286530482 0x1b3406981170cea 0xb61ad802d0dfe) (w 0x1d42069c7db1251 0x153433f41458832 0x1d5418d85c686b7 0xc6c4a0899e8b4b))) (q (q (w 0x2a9e3c1865b11a7 0x2b461bb87bb1251 0x2b4e43a86470d96 0x2b7646b81c91022) (w 0x2b72571c31b06ed 0x2ba6104811901e2 0x19f44fe84290cfd 0x2bb60df8a908853)) (q (w 0x10a4576858d0cc9 0x1a04537831b0f92 0x8245748683048a 0x122574c11901e2) (w 0x22443c340498016 0x197c4f882cf05aa 0xc6c3be87750f16 0x1f941bb84210846)))) (q (q (q (w 0x1e44266888d0aee 0x2b4c2d28a7509ce 0x2a02569c06311ae 0x259416a89a19342) (w 0x2cc4f88ba1058a 0xc4c3b5865f0c2e 0xde41bb831b0632 0x21642bb87e507b2)) (q (w 0x1e44266888d10f2 0x169453a84e709d2 0x12521ecc0f1011e 0x259c3d382cf0aa6) (w 0x1b2c1bb80b30af6 0xf6443a86470db2 0x1d5a1ecc8d701e2 0x1e2c33086db11a6))) (q (q (w 0xf6607888d707b2 0x163403181bf123d 0x1f24214857b0f4e 0x1a04537831b06ee) (w 0x2ba410483d90d06 0xf6608e811901e2 0x1ef41bb45538406 0x154e2a9802c91a7)) (q (w 0xddc165831b0f05 0xec33a4a6f86f2 0x23544df4ae98d9a 0x8a4056816102d2) (w 0x23c57482670456 0x154c33a80f10d9a 0xb60168203005a 0x1bf2133c2c50a79)))))))) (q (q (q (q (q (q (q (w 0x1c2c384831b0f6a 0x2ba618d87548aa7 0x45c1b54aed86ee 0x36406a822a95eb) (w 0x25ca598c36b164f 0x29840b080630356 0x8b40aa803b0bfa 0x4844e480d901aa)) (q (w 0xb457a802d01e2 0x836106802d1662 0x8b42fb89ff1475 0x3c406c811701aa) (w 0x8341b5866b0d06 0x2726103820d805a 0x5a403184370ef9 0x55439886170b36))) (q (q (w 0xddc55687d8886f 0x3c421b831b0336 0x3641168117068e 0x774052802d01aa) (w 0x1c12052c20d1392 0xc6c0b480630f42 0x3c4052870b02c2 0x35406c822d068e)) (q (w 0xb41b589c9005a 0xdaa052c02d1662 0xb4052819b8232 0x83610386cc814b) (w 0x201421bc52f11b9 0x166c0b486b10eba 0x45c06a822d0c16 0x1bfc38c80f101b2)))) (q (q (q (w 0x66c01680a506d6 0xc74313402d805a 0x3661a687b4814b 0x22b20cdc34d1381) (w 0x1d421b5c00d0292 0x20c30e459b883a 0x5a454346b196a2 0x21141818aae8f43)) (q (w 0x27060e289568fb3 0x2726211859b0e9a 0x2ab637e80d90e11 0x31406a81e503cd) (w 0x20443654aaf849e 0xfc0644af58ce6 0x1ac55781211663 0x27fc4b74b39805a))) (q (q (w 0x2dce16587c6969b 0x23c03189c91195 0x115c36b49c98d96 0x232c2dd808f0606) (w 0x202423e8467108e 0x2d343ec867e96f3 0xe3446d8b790cce 0x20240b4846708fa)) (q (w 0x2ce40e48063045a 0x1f6601680f1049a 0xe3446d813d096d 0x20240b4817908fa) (w 0x3c41168b4d80c6 0x2ce4016824d005a 0x14e446e47d98fb2 0x267c1a789409673))))) (q (q (q (q (w 0x1f663ec8a9896f3 0x2a661148179096d 0x2df61278b7b964e 0x2e0e2b783030681) (w 0x12dc3f289bf068e 0x5e423e838d11b6 0x2b440489c902d2 0x934031822b0452)) (q (w 0x19fc2b7889291b7 0x20244ff847d0fca 0x19cc1158229015a 0x19cc320834f049a) (w 0x23543f2489391b6 0x93446dc22902d2 0x1b34329899f099a 0x224e44986750e92))) (q (q (w 0x2d34366868f11b5 0x1a3e11580ad0452 0x8a43478b4d0ce9 0x2df40908893049a) (w 0x1a3e01680f10fb2 0x29223ecc44b0ea1 0x14fc1bb88d1068e 0x10341fb48938b02)) (q (w 0x71457c48db82d2 0x27fe12688809393 0x12da347c2070d1d 0x2d364fd828f0822) (w 0x24625c6c1c910c5 0x14225ccc41d0596 0x1d0a284c4230272 0x116c23388e108aa)))) (q (q (q (w 0x29944c5852f06fa 0x142439e80a911ba 0x3c43648b990e82 0x1d1c03181ab0392) (w 0xe6411640a9840e 0x93c0c981ab155e 0x45c30380a9040e 0x1e4449440a980c6)) (q (w 0x90412f852f0733 0x3c43a384558c9e 0x2abe39b86fb0ce2 0x1cdc5cfc0d30a7d) (w 0x3c40c9864f0ce2 0x1cdc03180a9155e 0x2a634787390df6 0x13ac1d8884d0801))) (q (q (w 0x8a4056815501d6 0x1cf442182310456 0x2e642848741112e 0x3c408b86070356) (w 0x115439b834d0ce2 0x1cdc37d873901e2 0x81c36444018ce2 0x1a3c03187470802)) (q (w 0x2e7c33844018152 0x115639b80630326 0x10040788b7d0c9e 0x2bd2054c68f0152) (w 0x266c54a440181e2 0x1b4c557c4050d1f 0x108c21086d50da2 0x14fa57ac24f083a)))))) (q (q (q (q (q (w 0x17f457a8b999672 0x72403180f11022 0xb14164822695eb 0xdec09b813905a2) (w 0x15dc0fc830b061a 0x13a43c8882910b2 0x1b0c18d808f14ea 0x1c0437b870b0c02)) (q (w 0x72403180f115ea 0x12544848376844f 0x14dc3d3882315eb 0x2ea646e8ba78a66) (w 0x19ac34085f70636 0x3c408b824f044e 0x2a40e48401005a 0x266c3c3422780c6))) (q (q (w 0x2b425d5c34105aa 0x21d45d6c647069e 0x2de201dc03b175f 0x69426e4bb38636) (w 0x1e9c13187e1092e 0xddc2c0857b0a72 0x1a04320831b069e 0x1004113803b0cd6)) (q (w 0x724054806301e2 0x166c202874e8077 0x18245cc82278842 0x10143be440180c6) (w 0x107421084dd8f06 0x185c59c853f1773 0x184c20286109777 0x10742108ba91797)))) (q (q (q (w 0x28cc25a4ba98636 0x1f245e8c3471467 0x2ea45ecc31b17ab 0x93c54a80631776) (w 0x1c1c20287049777 0x115a5edc41d0842 0x1f242de8347120e 0xc6c16a8bdb108a)) (q (w 0x241e37e870b0e12 0x108433e84050cf5 0x2eec4834bdd883a 0x3c408b824f152a) (w 0x29043a7490780c6 0x155c1664bbb8842 0x124414f84f70fc2 0xd541ac84b508ce))) (q (q (w 0x1f2c29c87a7068e 0xb3629f88450f92 0x1d5418d87130e96 0x2eec02580f1049a) (w 0x13de328806303ba 0x1a642abc34f0a99 0x1a663bd86590e46 0x1e0434d87270aad)) (q (w 0xc6c34c84050cb6 0x93454a455789ba 0x107421184210aae 0x2e7c32f455783ba) (w 0x2eee5cf86588d33 0xc025efc1dd1481 0xf1422c829906fe 0x193432a865d05aa))))) (q (q (q (q (w 0x16f41a7834b0692 0x21143e487cb0aca 0xc6c5ef8bbb0fca 0x3c427b85570d32) (w 0x7740e4802d00c6 0x192c2ab8b9e8603 0x18c07883010dfa 0xec0ee89070242)) (q (w 0xc06054802d0392 0x190418d855712f5 0x241c18086810ce6 0x3c40e4803b03ba) (w 0xee01680a900c6 0x89c3a8831b1361 0xc0620e87550dfa 0x2cc273888d1755))) (q (q (w 0x1dd43be8a75069e 0x1b64340865f09ba 0x155e1a788d289ef 0xc6c3698b790cb1) (w 0x1b541a78aa6920f 0x241c2028aa78cb6 0x241e210841d17ba 0x19f25d5c00b1379)) (q (w 0x241c4d84bbb954e 0x108c21084f70636 0x13de031841d1776 0x23c1a7899b0aa5) (w 0x1b0c5ed87030e0a 0xc0427b866b0c96 0xc0603184230842 0x156c2e98a7d092d)))) (q (q (q (w 0x2d8409781390e9a 0x1bf4328831b019e 0x33e33987550d96 0x38a2a9c6990d01) (w 0x2ed440881a703da 0x195425089ad0f8a 0x2eb418d8b790c86 0x256c5dd455b8636)) (q (w 0x98c3f08497034a 0x16042bd85390f4e 0x156c320834f06ee 0x18c10985530636) (w 0x93c20084b68aa7 0x10060788117164e 0x195611389b10b35 0x2ed2483c24d161d))) (q (q (w 0x18c166895b8462 0x1944389874b0ce6 0x100409086550096 0x3c43aa86fd0636) (w 0xec01680a900c6 0x1f945c189be8097 0x236c3be42cd8f92 0x3c434086990842)) (q (w 0xcec185440180c6 0x1f943e489bf0aca 0x236c4ec88d08cab 0x119c1a387b694fb) (w 0x256c587c4b3096e 0x2c1a4adca7d0636 0x19f433d8a7d838a 0x1f245c1c41d0842))))))) (q (q (q (q (q (q (w 0x241c4ad8641069e 0x18c07884010636 0x9344838b0e8803 0x484200870b0636) (w 0x3c401d804b16fa 0x1f9201dc02d0152 0x14bc5b08263031a 0x13a43c884cd1052)) (q (w 0x182c08b8653133e 0x3c4366808f16de 0x10143af404b8dfe 0x14fc200c8d5083a) (w 0x256e03181dd152a 0x20dc3058b3916f6 0x18c10980f1022e 0x236c46a48378942))) (q (q (w 0x194c5becb9f16f7 0x1bfc3a4804b106e 0x3c4016803b0cea 0x99a01dc0a900c6) (w 0xde405e83250652 0x1e4441180eb06ee 0x14bc29b808b010a 0xa2a133c8dd16de)) (q (w 0x10743a0828b838a 0x193c1208b9f12aa 0x1b241338607022e 0x1a4439d870f01e2) (w 0x1d1c1a687450df6 0x2bdc1c3896c906f 0x1cfc2d3896d88ce 0x1c3c21184210e7a)))) (q (q (q (w 0xb1429f87470e76 0xddc1bc83250652 0x2ce42c085e31742 0x178a2d3c747069a) (w 0x34e4b684a901a6 0x108c210873d0e7e 0x45c32782411386 0xd3441b85a70c0e)) (q (w 0x1d1437d80f10e8e 0x2f4194853c8953 0x1e9c23380eb092a 0x22c04284b50f22) (w 0x14cc1a3834b0692 0x99c5b7824f0a5e 0x3c4303812111ba 0x1ce4348873b0e1e))) (q (q (w 0x1cfa042c6710df6 0x1074210874114fa 0x45c3278b9f106f 0x3c4364808512db) (w 0x1cdc33884a90e8a 0x18c054803b0e72 0x12dc0ee8b26810b 0x1cf439f84050792)) (q (w 0x107421184210e82 0x48459c853f049e 0x12a437d80f10c0e 0xec39c87370ce2) (w 0x25b404280630152 0x1ce439b86710952 0x3c403180a90076 0x21612687e88077))))) (q (q (q (q (w 0x1a02054c24d0739 0x2a521cec6d914ea 0x12a611581dd010a 0xd343a8496d849a) (w 0xd343044bad8f0a 0x2b3c3414bdf8c32 0x196c1208784959f 0x1f841318ac917c3)) (q (w 0x1d425f1c52f04be 0x99a5f2c65b0166 0x9044e14be7869a 0x2fae3a5835e97d3) (w 0x1f7e13187df0a5d 0xd561ac83550a8d 0x25221acc23d098d 0x4bc0cc494983ba))) (q (q (w 0x2c7c499850302aa 0x2fa43ab450383ba 0x23c45c4bed8ca2 0x18243ab8bef846e) (w 0x86a5f8c6e50d96 0x11dc3c287670e4e 0xf1c550421b8dde 0x1dfa550c6eb0dda)) (q (w 0x55411b877712e2 0x139c4198223043e 0x52455080bf0fee 0x108c0e481e30016) (w 0x1bb20a4c0630842 0x2d020f1c6eb122a 0x7bc0bf81d11332 0x118c232847f04f2)))) (q (q (q (w 0x139c4468341059e 0x5240f180bf0fee 0x52603184210846 0x54618885c702a1) (w 0xd343bb89150efd 0x123c227821b0292 0x1084211841d17e2 0x24e410a414980c6)) (q (w 0x185436b8789017e 0x17fa0f1cbf10de2 0x171e360821b8a4a 0x171c05f89c50fed) (w 0xd3429286da938b 0x78c16a89c517be 0x18c5f8848f0292 0x182c5f786e68293))) (q (q (w 0xb320f1c7650d9a 0x179c37a4525817e 0x1a2436f86e90bfe 0x14945cc8bde9543) (w 0x2fc40f181491542 0x52601d806301e2 0x89c2cd89990e99 0x28844684bef8846)) (q (w 0x7445834bf38f1e 0x5444c58b4117eb 0x5465f9847d00c6 0x2d04392832f1315) (w 0xd1c4c689050822 0x108423e8bf302a2 0x11dc131415180c6 0x1dcc443877a8823)))))) (q (q (q (q (q (w 0x7e40c782228e4b 0x1b4a0c7c08f03a6 0x27141a3818f1492 0x544208872505aa) (w 0x1e4441988290a5e 0x2fc3fb84e709d2 0x108c2108bef0b8e 0x237c365415180c6)) (q (w 0x171e05f89be8823 0x1f9c392c8df0d81 0xd40a88411138b 0x1074200897c82a3) (w 0x23c0d588cb0a12 0x3c40a886cd0c16 0xd40a4812100c6 0x8dc26941498076))) (q (q (w 0x25f63418acf1476 0x2f7433e89990cf1 0x2e6451dc41d0846 0x19d42fb866912fa) (w 0xd403180f10292 0x293c3a641498076 0x108c37287570b36 0x904421497d80c6)) (q (w 0x1bd432486ef0dd6 0x8840c5826097ef 0x139c3c888330a5e 0x2fc5fdc0eb17f3) (w 0x25f45fb88a317fb 0x25f6031841d0846 0x2fde3728b9f0c91 0x25f45fb88a31385)))) (q (q (q (w 0x221c376497d91ae 0x229a5ffc6ef0dd6 0x22940c786591442 0x2fe44198829046a) (w 0x108c3f584e709d2 0x1b4a600c0bf0842 0x300436886d5110e 0x108c2108bff17de)) (q (w 0x2c44df4c01883a 0x1b2c328808f1807 0x301e04789be980b 0x149405f834f0c8e) (w 0x18c6008bf7180a 0x8840948b609803 0x13a44198829043e 0x1b9c3f5823509ce))) (q (q (w 0x1b3432987491182 0x30043ac86950e2e 0x25f601a806312fa 0x270a269c4d31385) (w 0xd3c26986831476 0x19cc3208669046a 0x52408b897d0cea 0x52601d806301e2)) (q (w 0x19f2600c79312a9 0x30160d281ad15f2 0x17fc37a831b09f9 0x1862604c6c10de6) (w 0x14bc5fc823711ba 0x1e7405f8791137e 0x1632605c08f17e2 0x303634086830636))))) (q (q (q (q (w 0x302c36d88750429 0xd46048c0d17e2 0x2fc40f1867497e3 0x86c33441e3806a) (w 0x2dbc304421b8d82 0x98c0c68b6097e3 0x1e4429784e91052 0x1f940478bf10fd6)) (q (w 0x23c5f887eb099a 0x2f744d8867c9813 0xc6c0d589ad083a 0x302660486810bee) (w 0x1fdc21bc791086d 0x302436586670bfa 0x19d402587489813 0x3c40f1821b1812))) (q (q (w 0xec01a814900c6 0x1bcc5d986488097 0x2fe418088a283c7 0x78c05f87eb137e) (w 0x78e0478063019e 0x23043f5823516d9 0x78c37386530e92 0xb320f1c063011e)) (q (w 0x2fc11a834f17f6 0x1b3436086470d96 0x78e01a806303c6 0xd3c10dc31b1431) (w 0x19d43348673046a 0xd40f186410d02 0x3c40a4804b022e 0x2454384404b8076)))) (q (q (q (w 0x63c38387030e0a 0x52620e84230842 0x13a446588331052 0x2fc3f5808f09ce) (w 0x3c436186fd0cd6 0x1c144cd870883c7 0x10845ed818f0e06 0x232c41988290846)) (q (w 0x1c3404784e709d2 0x13f433580bf0fd6 0xc6c36e80630dfa 0x18c07881e30e16) (w 0xd430086dd0d86 0x63e01d804b0dfe 0x139c4198149173d 0x2c425e84e91052))) (q (q (w 0x52633586c30dfa 0x1c2c18d8b790df9 0x19ac361864b0292 0x1bfc36e818f022e) (w 0xd403180f10096 0x2fe43fb404b8076 0x18245ef85248293 0x78e0e4857e831f)) (q (w 0x19e43418acf149d 0x10742118a3b0cfa 0x13f611b89c28603 0x19e2180c3010d06) (w 0x81c025499b9676 0xc6c0d585048097 0x302649486488a0b 0x1f6c28285ff022e))))))))) (q (q (q (q (q (q (q (q (w 0x3c41a683770b02 0x29245524c0b8636 0x204c378854d068e 0x1bb460586f5181f) (w 0x108c21086ef0dd6 0x1a2403180f1083a 0x302e18d86e50dbe 0x3c40318b990bfd)) (q (w 0x19245528ad09823 0xc6c6058c11022e 0xd407886f30dca 0x1fda605c04b0076) (w 0x8dc3ab8c118f46 0x18641e686089827 0x6ac0c586030c1a 0x24c20c5c421083a))) (q (q (w 0x1c4c3ab86ab0636 0x1d54304874b0d26 0x1e4441187f901d6 0x984046852f0a6e) (w 0x62c1e6cc13103a 0x2d145a18bf88317 0x3c40c581171146 0x63c0d583cc8c1b)) (q (w 0x2aac2928bec831f 0x3c4306818f022e 0x204c12b8b0c831f 0x108c2cd874d0e9e) (w 0x2f2c22543cd8842 0x30440d281ab1242 0x63c0788121079a 0x107401a804b1816)))) (q (q (q (w 0x183601d80630842 0x228e2cd822713b1 0x196c35cc31b0d71 0xd1c2a64c138f06) (w 0xc6c20288a7096e 0x190c32f86591026 0x8c411a88a50c9a 0x190c5fc87f88c87)) (q (w 0x107445180bf1826 0x228e03184210846 0x6942cd82270895 0x190e321865a914b) (w 0x229405f8bf9046a 0x183408b88a3168a 0x3c420e84230842 0xd40258c0b031e))) (q (q (w 0x2f52306c03b00c6 0x1e6c3aa831b0462 0x2fe618d87c4914f 0x1fe2453cc11114d) (w 0x1824609c7e5099a 0x209a453c8a70356 0x209e6098651046a 0x10143a7815908dd)) (q (w 0x1d4411a80b10896 0x30560d681a50ca2 0x11343df83b50b71 0x196c60bc31b0b73) (w 0x3054292834f0cbe 0x45c41381a5035a 0x302c0c7860d114e 0xec01a806301e2))))) (q (q (q (q (w 0x8dc5fe418f8096 0x3042413c7e70c1b 0xec3a486e701e2 0x107446a875f08f6) (w 0x209c3b287e700c6 0x3c40c786e70e92 0x12420c7c03b00c6 0x214a453c3950722)) (q (w 0x241425b84670462 0x25dc33f854d068e 0x2f7433e86790cf6 0x19cc20e84230842) (w 0x1a0418d866d0cc6 0x45c46e85f6920b 0x1f24297834f0c82 0xc6c60689050f7e))) (q (q (w 0x18c07886730d02 0x63c025803b006a 0x17d435c860897fb 0x2ff433a46b98c2e) (w 0x2924382418f831e 0x1f941bb8421068e 0x1e44266870d0aee 0x3c409087f7042a)) (q (w 0xd3c4f64bfd8dfe 0x1bf45fe81170c96 0xc6c36e806301e2 0xec01a804b0e16) (w 0x63c335818f0dfe 0x4144dd86ca8077 0x81c03186090356 0x2f7c421404b8e6e)))) (q (q (q (w 0x28b4118824f0c32 0x14bc46e8062831f 0x26ee08280eb0f22 0xb541c4831111c9) (w 0xec430a837d025e 0x23c1e38915075a 0x184c30786110bfa 0x108c20e89bb0c0e)) (q (w 0x216402580630842 0x26ee08280eb09d2 0x27b6031810511b9 0x1e4453a81690e7d) (w 0x8c411689ed0a5e 0x2b40318421020a 0x1d1c1a6884293db 0x23c0c987410e7a))) (q (q (w 0x107408289ed103a 0x210e03181ab0846 0x18424f6ca611639 0x210c309860f031e) (w 0x4144dd80ad13da 0x18c2108423083a 0x1b2a0c7c2070096 0x1f7a421c737011e)) (q (w 0x4143cd81050462 0x27b628486c89377 0x4140d5824b0fbd 0x298611889c2945b) (w 0x18c51688f90c0d 0x4145cc48f9820a 0x63c10388f8945b 0x4144218bf0831f)))))) (q (q (q (q (q (w 0xc6c49c887491f3 0x1eec082834d06ee 0x121249cc10501d6 0xc64189872f0ed6) (w 0xddc091831b10ea 0x1e4442685770322 0xd340d5810509d6 0x29d428286d88247)) (q (w 0x2b411681550246 0x48e47c81051272 0x2c3a0c8c105086d 0x1b6436a86d3080a) (w 0x100c0c88a7510ea 0x108420e81050246 0x101425b41238356 0x99c1a3834d0e8e))) (q (q (w 0x1b243a287410e7e 0x48c387873b0d22 0x23e4210841d020a 0x23c1a68ae48247) (w 0x2f9c3a341918806 0x1cec34886c90e8a 0x14dc41181910e1e 0x8c412788b904c2)) (q (w 0x23e408281ab0246 0x93c5e584b68247 0xc6c469834717be 0x181c2fe8617011e) (w 0x108420e81050246 0xc6c20489b08247 0x10843aa859b0e9e 0x1df20c8c10500c6)))) (q (q (q (w 0xddc18d85a103a2 0x18c59c8581069a 0xed452e4403820a 0x1e143bf831b092e) (w 0x10740c884030f16 0x18c59c85d30842 0x4cc3ba4191820a 0x93c398878309ba)) (q (w 0xc6c5d484428807 0x10740c8824f0806 0x2ce42c084210846 0xf220c8c10500c6) (w 0x1cfc2d3824f149a 0x64439b873d0e8a 0x48c2108423020a 0x18520c8c063031e))) (q (q (w 0x18245ef854d1292 0x184430785f90c06 0x2c3a1e4c6170636 0xc6c1e4824f1796) (w 0x48c0c886070c2e 0x18c20e84230842 0x2f52091c18f020a 0xc6c49e8619049e)) (q (w 0x28b403141918c2e 0x181c0c886088793 0x4140c781230792 0x14bc1cc86468247) (w 0x4145b788dd011e 0x48c031804b031f 0xb5448a86148097 0x10841a0860f0c22))))) (q (q (q (q (w 0x1f843098b9f0846 0x139c3c8888d0a5e 0x17d453a80b3069e 0x18c02586090bfa) (w 0x1d1a025c123020a 0x14bc130824108aa 0x193c0d589290f22 0x18c02586070e6e)) (q (w 0x99a025c123020a 0x1a443a2864f069e 0x4140c7870f0e76 0x185c5d985f4831f) (w 0x23e45d7818f0c0e 0x48c08280630096 0xd543d180ae8097 0x2bb418d87b90592))) (q (q (w 0x1a4c38986510eaa 0x18c0d581050e96 0x141446d8660815f 0x1084082865f0cb2) (w 0x1df41c38944831f 0xb5418d87870eea 0xd3c1a08377059e 0x108c210818f0166)) (q (w 0x41459c85810ae2 0x16040578063145a 0x63e08280631672 0x193c0c8c4371251) (w 0x18c103818f0e6e 0xc6c568418f820a 0xd3c103861704cf 0x63c30386090bea)))) (q (q (q (w 0x12e091804b020a 0x48e25282b913c1 0x2d820c7c2790759 0x22d4274818d1052) (w 0xe66082808f14ea 0x1b5436884710da5 0x1084211841d0732 0x5a452143c980c6)) (q (w 0x10de08288ca8807 0x200a221c1ad1375 0x23c36a89bb034a 0x10dc047882f018a) (w 0x110e1e480630886 0x115620e810505d1 0x108c3a081c51761 0x7144014471883a))) (q (q (w 0x11540568741090b 0x41429f87db01d6 0x110e031844308e2 0x23c465839900c5) (w 0xf243f24455820a 0x1b2c3238929099a 0x12c221810508aa 0x11c40828b9e89bb)) (q (w 0x110c26e87370c9e 0x4ca221c04b00c6 0xdae127840506d6 0x23d426280870615) (w 0x119c248829f0a8e 0xd1c1a58349096a 0x1f243e587a710b2 0x1acc1314471908a))))))) (q (q (q (q (q (q (w 0x2e404684bb09bb 0x1abc07580ed017a 0xddc2c085390fb6 0x1b4a275c105069a) (w 0x108436a86d106d6 0x11c21b5c41d0846 0x1f6c04680eb017a 0xdac238c53f1196)) (q (w 0x1b6427586db049e 0x1a1c36286cb10ea 0x41403184550d9e 0xac41a1436b8886) (w 0xd2c42387c7111a 0x2bdc0aa895888ab 0x2b4091822d0456 0x21e441180eb06f2))) (q (q (w 0x14bc29885370f22 0x1cec387810504c6 0xca43a38421083a 0x6944e74505864a) (w 0x1d04210873f0b43 0x8c414545a7883a 0x1d0408282630a0a 0xd342d38747083a)) (q (w 0x98a145c7370e8e 0xddc2c085390b4e 0x20dc3a3834d0516 0x3aa145c737020a) (w 0x8fc3ed86bf0d6a 0x4144e1853f135a 0x1e9c19a80e28a0b 0x11341da8845176a)))) (q (q (q (w 0x6940d681a70e82 0x14143a3824f0fbe 0x1d1414584370116 0x1cec34887370d92) (w 0x18c066836b0e1e 0x110c0258213020a 0x18c2a980ce8117 0x87434c428b820a)) (q (w 0x41403180cf0516 0x156a145c0630732 0xa2c36c821d09ee 0x84c0828063019e) (w 0x24a46008746819f 0x193c5cf8105106e 0x110c04580cf0e6e 0x22e025810500c6))) (q (q (w 0x33e08280ad05b1 0xb3210ec2070115 0x59c116428b8166 0xdae5cf864e866b) (w 0x92c0a38a4d1681 0xbd42ba80970402 0xe660ee80c7018a 0x153221bc1dd10aa)) (q (w 0x17242c485870636 0x10441d44438baa 0x110e020844289ef 0x110c1a680411079) (w 0x31c06284f70887 0x13de21084230426 0x14163a781691639 0x110e282803f0885))))) (q (q (q (q (w 0x13dc22181db10a9 0x110e21b84210846 0x121427bc0c7172d 0x107422187410082) (w 0x2c3452088d08887 0x93c254824f0732 0x1042ba44438886 0x31406381dd05ea)) (q (w 0x141608282d8890b 0xd9a2a9c1dd10a9 0x59c00a8075050a 0xf458e80e101b6) (w 0xc6c49e40758496 0x76c020807486cf 0x33c5da82310456 0x1d412784a880eb))) (q (q (w 0x4140318443019e 0x1e0c507877c80eb 0x108420e81050946 0x904069444380c6) (w 0x193c3a3873d0e7e 0x2aac22187370e8a 0x22c10e8075020a 0x1084211803b0096)) (q (w 0x272446840d380c6 0x34e02580d311b6 0x4145f682cd06d5 0x140a1b5c0ad1556) (w 0x7744ff80c9012a 0x110e126810500c6 0x2a5448381db1661 0x34c1b5824d0886)))) (q (q (q (w 0x12c045821d00ea 0x5a41fa436b8076 0x1efc5f144438fea 0x41403180d30fea) (w 0x12c045821d00ea 0xdac4b6836b0076 0x36a025c08b043a 0x1d6125822d02ee)) (q (w 0x32a045c24b0669 0x2342069c0090016 0x1e120bbc78f070e 0x32a10ec6ef0c1a) (w 0x8742cd4335807e 0xd210ec41d020a 0x33c1b5c04b0792 0x255c2048b40819f))) (q (q (w 0x27ba1e4c1c50896 0x2fc55044a3838a 0x104608284110a0a 0x20e437088271079) (w 0x140e082803f0082 0x140c0398a6101b5 0x1b02281c03d020a 0x14943704505817e)) (q (w 0x140c208455b9072 0x18c02580350076 0x218a067c0cf06d6 0x2fcc36a878103a6) (w 0xf2405f841d020a 0x4140a88bff17de 0x1084211841d006a 0xdae067804b00c6)))))) (q (q (q (q (q (w 0xd944fd832f1585 0xf412b807300be 0x4140a883350793 0x34e069886516be) (w 0xcd600680110ab5 0x27ec0128bc90099 0x3840398347066a 0x41412b803d01b6)) (q (w 0x41401a815101a6 0x12c01d80cf06d6 0x105c25b40cf840e 0x25f2069c25706ca) (w 0x81c02580cf020a 0x546413878a819f 0x1b94379831b09d5 0x1a2436f86e90dea))) (q (q (w 0x4140a88754866b 0x1d5c11b881c82a3 0x209c21d4365820a 0xc6c0828365017e) (w 0xa7c0cf82de86cb 0x1aac2ae8b8f0532 0x1e9c41187b901d6 0x14dc1a9879110be)) (q (w 0x28fc441852f0a66 0x1a4c3898757046e 0x23418d81050e96 0x209c507877e833f) (w 0x10840828365033e 0x258c274419f82a2 0xd4e0828bfa85bf 0xd9621084090e9d)))) (q (q (q (w 0xed41b282df0ff1 0x67c0d2844d0896 0xcd40c581510636 0x5460828063043a) (w 0x1bac376831b181d 0x1b7c37286f30dde 0x30441e6418b8d12 0x98a0cfc10500c6)) (q (w 0xb7e118821d974e 0x27cc1308643015d 0x2d143c8852f0aee 0x62c0cf88a30d72) (w 0x1074211842102a2 0x12c01a80cf00c6 0x4cc32f40af820a 0x1cc45dc87830eea))) (q (q (w 0x2bd20cfc423083a 0x1e9c2bb819f0636 0x13a43c88231046a 0x229405f87f906a6) (w 0x10840a8818b015e 0x414031841d0846 0x2be02580cf006a 0x1bd437283670de5)) (q (w 0x62e1a6852482a3 0x1d5a0cfc7550f16 0x544609810509fa 0xb7c3cd4335820a) (w 0x1bba16fc31b020a 0xb7c0d281ad15f2 0xb7e03183350de6 0x26b219acc130ea9))))) (q (q (q (q (w 0x16e43a84353820a 0x18c1a981a5035a 0xb7c19a8c130636 0x12c0678035015e) (w 0x7cc47481988097 0x33e1268a4c815f 0xb7e20682571561 0x182a19ac3c70945)) (q (w 0x1d6c031833516de 0x107421188d50ebe 0x23c3b188cb00c6 0x81c02587390d9a) (w 0x1d6a1a9c04b0ec6 0x108c46a875f066a 0x3145284335883a 0x724115888106cb))) (q (q (w 0x83438c808f12de 0x3dc08a8653066a 0x1ce4031823106a6 0x232a106c04b0ec6) (w 0x18c45c860b066a 0x1b341068763011e 0x1d8a1a9c04b0e72 0xd4e1a9804b040e)) (q (w 0x112c07780ad0fe9 0x6b43af8367838a 0x133429c836b84ba 0x18c19a87e50a7e) (w 0x45439c808f0ec6 0x12c1a9820d0d9a 0x8360258763040e 0x20440e483650455)))) (q (q (q (w 0x182c38c88d502e2 0x92c031808f16de 0xcd45bd85de866b 0x12c366808f1196) (w 0xfb40e48a4a866b 0x1d9421b876108d2 0x2e6459c85c10e92 0xe6454a43538e72)) (q (w 0xd4c200895b10aa 0x2e6446a8b39091e 0x194a1a9c24b00c6 0x18c30583530322) (w 0x1ce410683350e92 0x76c57f41918096 0x10412581711082 0x29c43fa435391aa))) (q (q (w 0x1d7c13181a50896 0x14e43f284cd05d2 0xba603183530a7e 0x97c23481cb0a61) (w 0x235c12084d1130a 0x230432987490eca 0x644174865316fa 0x1ce41068749066a)) (q (w 0x283c3af41918096 0x83620e88d50397 0xdac0e4823116d1 0x14fc4b784cd0a72) (w 0x454031820d0fca 0x64439c86cd011e 0x31442042e98096 0x15241164335818e)))))))) (q (q (q (q (q (w 0x8c412d8041066a 0x4541a9853f10d6 0xba40c880f70ca6 0x9721b2c04b00c6) (w 0xd4c29f8539035a 0x18c07b8653022a 0x10419a87f486d7 0x1d7c12e81a50896)) (q (w 0x14fc29c836506d6 0x3dc329811506a6 0x646174804b0322 0x3ba174c79703f1) (w 0x3ba1a9c7e5099a 0x2fc031823716da 0xd9602586cd0e92 0x10043af81330eb5))) (q (q (w 0xdae38c841d0846 0x23c1b2876506a6 0x2fc39c80630d9a 0x12c0c886e70e92) (w 0xe66413874886cb 0xf362598813090d 0x2354200875f0eb6 0x1f9c1f6c41d0846)) (q (w 0x18c1cc8765040e 0x12c0c886e70e92 0x6b4310440186ca 0x5643ae81cb8396) (w 0x18c11b820d08de 0x2b02208c749017e 0x1d8c3ad8799121a 0x115c4848340882f)))) (q (q (q (w 0x1034347443785aa 0x6b45ae875d082e 0x105e3df85cb0b62 0x5645ae825b08dd) (w 0x10ec507875c8877 0x81c1b584170ebe 0x100408a84110eca 0x1d2405f806306ca)) (q (w 0xd9602581910dce 0x87c110812903ed 0x139c27488331052 0x1d64031808f133e) (w 0x2fc39c87170d2a 0x64437382350e92 0x12c1b2865301ee 0x81c1f68b9e8253))) (q (q (w 0x4a436683990eca 0x18c1b2865301ee 0x12c0c886e70e92 0xe6412b87648253) (w 0x12c0c886e700c6 0x834031421f8252 0x95c0e58764841b 0x18c23781590eba)) (q (w 0x87c08a820d0462 0x1b9c3a480bf0252 0x18a0e5c04b0322 0x8c43a480bf0292) (w 0x5245cf87488293 0x4a40e5865301ee 0x12e02581910dce 0x23ca094c1d30afd))))) (q (q (q (q (w 0x1f144b784750112 0x52602586728113 0x190417f868500e9 0xc44120898b0916) (w 0x243c2fb858d09a6 0xf1c3338acf0d06 0x19ec4bb841d0cfa 0x199421186790842)) (q (w 0x113203ac04b0076 0x19e41e38075038a 0x199420e84230cfa 0x179c2fb40758096) (w 0x19dc3368663121e 0x55452d82288323 0x72e29f851d140e 0xb1c21f823f0785))) (q (q (w 0x16c43d283fd124e 0x19f2106c7bf0bb2 0x4c433c820d1382 0x198c33d81cb0272) (w 0x8364bb848f0cee 0x55416a897f0459 0x21ac10681950cfe 0x1f9429f81910ade)) (q (w 0x142433c834d00ea 0x83602586650cce 0x8a40ad81c90111 0x55409b81310cf6) (w 0x19fc0ca819712ee 0x198c29f894b10d6 0x142433c86770cda 0x10a4507867a8113)))) (q (q (q (w 0xc6c08a80890842 0x199c1068681181a 0xd3402586650ce2 0x19a402586830292) (w 0x103455840898096 0x4de09782a08263 0x262c1da843f0cf9 0xfec15f832f093e)) (q (w 0x4dc23e8ab103ca 0x72c2d881390cf2 0x4de51d866f0f7e 0x4c609b81310805) (w 0x2f7433e81330cf1 0x4ce337841d0846 0x2bc09781391659 0x14742e58497076a))) (w 0x4cc29f87bf10d6 0xc6c10e810f0c82 0x2be33881310d02 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(12,12483739734),(22,1135009921240342615),(26,12886425686),(29,105564794527897),(36,95667377799306),(37,864786796234940447),(43,100065759379479),(47,8117414157133615882380),(49,1425454),(55,116010960470195),(58,343046001972360465165984137421708868640833),(66,139104127246490),(68,41874576555389218433442810985185755184),(69,102814874550411),(73,1292593569416470570),(82,7084234324780115484736),(83,5718905044048961339423),(84,139104395952315),(87,344396995975151922850102151259146445774878),(91,117570471193471488694116358),(103,1139544312159625399),(105,16980222109),(108,309519770017737215563647942678),(110,1396214301983170582),(111,73449401725068866288173190),(113,307039355139028688265290203164),(134,702614870398582801),(138,9664208929),(145,517249969260297448407461202620828797698114),(146,2170465435547780508135207559380998),(148,4243246565901516333082),(150,1819509228529057826),(153,9334899264346091020318),(158,995355997298688032),(159,127008761110663),(162,131948845293658),(165,1035943925054292115),(168,623996740063332010269107240992),(171,139104597409885),(174,36574175502952482124341280),(175,1342130966160039946),(177,601696894284350887331099623488),(181,846779546028187787),(184,1058449279075721355),(187,1094506666081501295),(190,8458542304514273450104985848602655),(193,138551351525462),(196,15839617199),(197,309518258860462696725544697887),(199,15571148995),(200,3894579208415425494469618478620702),(201,1139547602372182063),(205,4612208496463812714556),(206,1058449279075868826),(207,5111781274651539804483145202663455),(212,13577348635934796931113),(216,1441187617638187025),(231,1094504467595583677),(232,1925297),(234,14757656497436332810258),(235,36272091640008663909163026),(236,11289920815357093109778),(240,1099011912359174291),(241,806204810465861658),(242,1139547611231649980),(244,3947873480190300905498),(247,1121528812595069104),(266,37782510941183409924603935),(267,4058558448232655183894),(268,837757502158413910),(269,36573585126071831024336928),(270,626454483856473270054608568352),(275,1139541005302448175),(289,1135009921911193711),(307,299610809352798466242626445341),(319,127558852468871),(320,14794739153262386675778),(323,138555110088899),(324,34759975017706602023346201),(325,272376128488520100194845712413),(326,53332085841953),(330,14020088509750865256508),(331,131957100691567),(338,12987070831177367224400),(342,1486246156249423882),(346,133056612335847),(349,136905372786877),(350,60476293988390),(352,2515308503280075497729613917339700),(358,272376128488520100194845712410),(364,60475287265306),(365,13651108587333000773682),(366,12470512451469814947858),(367,1139547611231772829),(368,14228807826),(372,33247489406456233065758742),(373,62126769430560),(378,133605830836370),(381,12654903332112488210463),(384,623997039011063785929463562270),(394,4611978769997433643034),(399,86441553801713006451875865),(407,1121515617918664857),(408,1441220604597854240),(409,16174784688),(410,842259452384034912),(411,16644776088),(412,106113610784913),(425,60475220115478),(426,123314123386407213708361757),(428,123616354697178088592392221),(429,2698534465695404445832035511303675535685845022),(430,10552357314777906937887),(431,2515266406971510306941989988876316),(435,10552623080486128050198),(438,12987016787981636993041),(448,194620672491619),(449,1139544311153205436),(450,194621209395299),(452,12618090910408166268950),(453,16242229475),(454,16242262243),(462,10552654602933063311392),(463,14020088509751603503195),(464,139104395952285),(467,16980467887),(468,16175169771),(476,16175161537),(478,20106865608529699711243525526577807394),(480,277330306866276256178634031138),(482,12618090910408166268998),(484,5132066182502242653197920573218961),(486,76473708761183123578609852),(488,9335174029561080512725),(489,16980517096),(492,623980117370530091627346403415),(495,1288077324331507737),(497,7708172341677700124820318760296474),(500,522480786076352562),(502,76473708522458250144907311),(505,247725469443809305),(511,1639371844329750604),(513,1090000315057922230),(515,1585388571379564576),(517,29319845736440270149992480),(519,14647165200672710262850),(522,1135043453593067613),(530,14352071353534306369582),(532,594249002253457507842127495198),(536,931027628072796170682523721760),(539,7505348284329798124371714026913818),(545,129207784399002),(554,4058720595412903002138),(558,16644243545),(565,1020159311048953521966351392800),(567,495428948319354906),(568,23112091075058508775828477923467412745641575841823),(571,8855301942176215605295),(572,13724936101522781667380),(573,139104396075057),(577,139104597016753),(578,8965959893569011671185),(580,1134992874514653275),(588,27506309415048039130251290),(593,132506923630737),(596,9335169497371264868506),(598,2398346971950310744090),(599,136355885326525),(600,33247194222517308220497942),(604,3473518),(605,14351864145614343323654),(606,10551929453568162258970),(607,1747451634491129890),(608,282280554242613596177530372114),(609,14942159955973048975366),(610,15089733908562725388294),(611,1842027226665910306),(612,231450889044006),(613,34156213156227836360917024),(614,3514655),(615,3547451),(619,3318037),(620,3350805),(621,127555160899614),(622,960738188240665840963843014688),(623,3449113),(624,3547417),(625,3416349),(626,2941038),(630,563010433809350716),(631,76473450484245343789138077),(632,309514329630174509497061736479),(633,277331515939669825596508405794),(634,1805998429646946338),(635,842259452384034902),(636,12765583798204147130397),(637,873801694353678470),(638,563010430923399200),(639,13355929156955920621615),(640,3350827),(642,6863008500583537827867),(644,56628540211247),(645,34156213156227835220058150),(646,3186995),(648,37782916774043986845720624),(649,57128644878783260614418486),(650,2028404386283927193453136806371334),(651,231459210584102),(654,3547447),(655,3383611),(656,175934544551968),(657,170159462373815660608977650023685861687327),(658,272376128488520100196657659935),(660,309519165923766777377276010522),(661,4243246583495850123290),(662,15705358563),(668,3547457),(669,3187043),(670,2028448957264014187361744988487686),(671,3539054),(672,846779546028163211),(673,3187015),(674,14942313105852063088706),(675,15052993570294320398402),(677,6715317452202982998039),(678,156547503123621811077211596800598703620128),(679,32040223946946570214768650),(680,4612122915974116802589),(681,1094477526070435994),(682,2711851),(683,29319808829410534100279318),(684,3187027),(687,4612122915974116933661),(689,1058448728716075162),(690,3514711),(692,3383643),(693,2842911),(695,3514715),(698,124804368777350),(702,3247018815222586794006),(705,61816607172050968150277726847409750098),(706,3285347),(710,37782510927672060481372190),(711,15237506058024618049574),(712,1099011913835569335),(713,109412398870107956040917039),(715,111829918476953286232129607),(717,131948845154351),(718,21468381178664740097135174569581210960743912177694),(719,3481963),(720,16175161393),(722,614047579331280552468920139807),(725,80273610948709),(726,80273610948638),(727,1035908187906162790),(729,139102985822269),(730,11585073225236054728730),(731,2028404386284037923460473700827142),(732,1085464275340607576),(733,3416435),(734,3449203),(739,4058693556219932827670),(743,8523413642095958089750),(744,1080944184179867760),(746,1116972981198831736),(747,1053922586415644778),(749,3121262),(750,6973261108767610896415),(754,66527836307544),(756,563013732478582876),(757,309514329630138468605683433504),(758,3579060201952221806617),(759,238046415151126),(760,1441187618846146589),(765,12550619187),(770,132505983885488),(784,563010430923399216),(802,14020088505352482938909),(810,272376128451613101248544497686),(850,13577366650333239574576),(855,1441220604597805088),(856,819738700904062999),(857,117269494144196338226946082),(859,1105966),(862,1441187618846318624),(910,1925346),(914,56221765722366878559764511),(966,869298093920878737),(967,131956831797359),(968,3383583),(969,2629919),(970,1445673074652561430),(972,1117019159009239136),(973,495431697165582368),(974,10551947470165694996502),(975,86447346525242053827764246),(976,132506923581627),(977,157784281055264),(978,563012083009585200),(979,3449209),(980,3088705),(981,176479737380968),(982,4464634540573453582368),(983,837722313356206107),(984,133606435258599),(985,3383599),(986,284755528881373903497283764246),(987,4464634536726975152160),(989,2892063),(990,194065950040086),(991,3383406),(992,3088695),(993,1396163716932059167),(994,66528239009880),(995,495449291499372576),(996,495449291499438112),(997,495449291230937120),(998,1589803657770450970),(999,1080943081916342302),(1000,3481959),(1001,517972787932479526),(1002,16175161531),(1003,3394610782210772688922),(1004,129754184155226),(1005,3547423),(1006,102814672461867),(1008,1441214007527989280),(1009,1080949679992873053),(1010,3506286),(1011,495445990749503519),(1012,130304745889946),(1013,86441553801713007995387935),(1014,708131022280062442320593084447),(1015,8855139778499468304443),(1016,1058439924568932382),(1017,886420383052296136777274245190),(1018,15906332826),(1019,1288079525166710815),(1020,10551974509357860085791),(1021,1360145915297792047),(1022,91280762353386738126553118),(1023,911200340408615246573121175600),(1024,8965991420966902775942),(1026,27716837423),(1027,1288082823433150489),(1028,16980541611),(1029,2398346977998832664602),(1030,9186937963152710967343),(1031,86444911419898189041623068),(1032,391843407506702367),(1033,1139544312562671847),(1034,12549775387),(1035,1139547611231568050),(1036,139104396075234),(1037,176473763995670),(1038,2398346971950310744086),(1039,37782916796576829731733536),(1040,80273610948694),(1041,3514721),(1042,2892097),(1043,37782289463144991374442527),(1044,3449143),(1045,1292586425543950368),(1046,495428397959561242),(1048,132504104599712),(1049,3416379),(1050,2213875024314985824278),(1052,80273610948698),(1053,707150362641645626),(1054,1134987379708313724),(1055,864771402066083904),(1056,80273610948704),(1057,100061598179351),(1058,3440750),(1059,3407982),(1060,139102986444960),(1061,1040432131049119914),(1062,3481903),(1063,4058576463180450881574),(1064,3383607),(1065,4464634531777360658464),(1067,157783609884694),(1068,3449175),(1069,2810143),(1070,26599578080272879938953242),(1071,3383639),(1072,3088727),(1073,3209981194294905790490),(1074,100065961238662),(1075,819735405792378934),(1076,103366643761299),(1077,3547439),(1078,106115489980576),(1079,139101174358176),(1080,1040432131183337622),(1081,136345415245854),(1082,136351656386614),(1083,2892119),(1084,3416445),(1085,14315123807345938333762),(1086,13282155690358707970088),(1087,1139516821147631770),(1088,103366643826827),(1089,29319845722916825407553568),(1090,129758144192687),(1091,1139547611097555175),(1092,12987642820766038949920),(1093,1094504467595583658),(1094,3416411),(1095,2842967),(1096,1094503917571162290),(1097,1069656667355880050842063798304),(1098,1139547611231748312),(1099,1121524407836917846),(1100,132504104698016),(1101,139104395731104),(1102,131957099716638),(1103,127558852468911),(1104,1035891143059628115),(1107,206716307021912),(1108,106664373141638),(1109,12013764763),(1110,15503745190),(1111,130303940485286),(1112,1085494516071661743),(1113,29319808829438021958082586),(1114,292760366205886486),(1115,102816082608267),(1117,1053905541636317214),(1118,1089999759597133854),(1119,1053905541636317280),(1120,85768349671451),(1121,272377940511996783909891465238),(1122,131957099716711),(1123,1035913683047768091),(1124,2809966),(1125,60475287265302),(1126,133605831155925),(1127,3481969),(1128,131957100232815),(1130,128654538301536),(1131,16912711773),(1132,1925309),(1133,16980467899),(1134,1441187618040840209),(1135,495443791457812511),(1136,3383667),(1137,209461327659040),(1138,5050894460773731803735194545209366),(1139,103366643761203),(1141,309521584107519482296655028257),(1142,226503757889568),(1143,15503999015),(1144,1042418959786439299165665550374),(1146,2028466291749516060052333485178886),(1147,231462835003508),(1149,1135043453391888414),(1150,94905289007702009469853725),(1151,194071923327064),(1152,1139543212648317098),(1153,2213875031463086571546),(1154,5132063681534628720380168655601694),(1155,139104127246514),(1157,139104060145781),(1159,12886081569),(1160,55010736973933346067759136),(1161,132506990731465),(1162,1121529914053189863),(1163,16980517039),(1164,4612181467718820167712),(1165,206724628684888),(1166,231462835003480),(1167,1693485962854604888),(1168,1080959577744744497),(1169,1094503917570973871),(1170,170435509936150),(1171,14020088508102268911676),(1172,1288079523354763293),(1173,3449191),(1174,1693419988130127897),(1175,102815746965555),(1176,8276094665860160089353457924046865),(1177,1094477526070509718),(1178,1094477526070542490),(1179,1441255788969852960),(1181,133605831188693),(1182,4612181467718820233248),(1183,1292581477406097430),(1184,1292586425544015904),(1185,10551929440923711389721),(1186,1094498968359362743),(1187,27808651491856696322809878),(1189,563016481593213016),(1190,495446542653210650),(1191,4612181467718820184138),(1192,84628054184646193696653329),(1193,1292566082363932698),(1194,1441220604597633053),(1195,136905372786864),(1198,113650834045416353091297312),(1199,29319698112917294823981078),(1200,10551803340134145040406),(1202,12765709902292852490266),(1203,29319845736440270149648410),(1204,32039522930116279035576326),(1205,16175169711),(1206,1139547057717436570),(1207,60476830924822),(1208,133606435250346),(1209,60476361138218),(1210,2029367045683685834774),(1211,16309379303),(1212,4058720595963397283865),(1213,4058720595413641199645),(1216,495443791457959967),(1217,869297544366366874),(1219,4058693556221140877343),(1220,544997684701618264),(1221,1121530463808970968),(1222,1139547611231781084),(1223,15839617067),(1224,16242270438),(1225,8966135548799832473746),(1226,132506990280809),(1227,8929066404873044705419),(1228,136905372827879),(1229,62679277158430),(1230,102816283967515),(1231,86441553801710807428620317),(1232,284361177878842018727354259843162006341577589333229634),(1233,16980541660),(1234,1012721393541574235948188950538),(1235,106114684526745),(1236,134156727894228),(1237,14020088512500852293692),(1238,60477501997088),(1239,4464580488581832114208),(1241,1032515441575152628765896966170),(1242,10551947485558790660121),(1243,4612194985665601699900),(1244,1139540462862344379),(1246,1040455770951762054),(1247,495413553277386774),(1248,136905372786833),(1249,60477502095392),(1250,56221765722369079529177119),(1251,16174678125),(1252,16980517009),(1253,69293514628534381390676508779802746962),(1254,104576400452743212436971546),(1255,16175161520),(1256,15772434541),(1257,34758794277436860271902742),(1258,12618009843415447429145),(1259,7158129430352400441490),(1260,16175169681),(1261,13318999627365622546498),(1262,4464503924087350042641),(1263,103674724075314193145274400),(1264,277331515939669829996165791810),(1265,106115422879904),(1266,132504104689824),(1267,11677851751),(1268,252561531298705554139634548742),(1269,1288114707726852118),(1270,819711762802016303),(1271,132506923630768),(1272,12765709898993713274909),(1274,1139544860371943580),(1275,16175169725),(1276,111829918476942290041921591),(1277,1139532215182966941),(1278,133606769811486),(1280,1139516821147566234),(1281,16174129257),(1282,1878064824006098994),(1283,495422350444281894),(1284,1558361475721682970),(1285,1085473625686147217),(1286,1396179110363324454),(1287,16175161489),(1288,132506721984657),(1289,1540294300922478614),(1290,1715924790516842528),(1291,37783211944482009621430304),(1292,3579082729848245288992),(1293,76473524271219437389439130),(1294,297140974714950986839901093940),(1295,29319845686869884500394006),(1296,9335174031210683621558),(1297,1012731670813146649328397598752),(1298,15503999111),(1299,4612181450124486377504),(1300,16712081639),(1301,15772434619),(1303,129205569806490),(1304,11677851755),(1305,9335043396577268711512),(1306,27808651527870649867649046),(1307,13282196222757367775281),(1308,1878064273109434418),(1309,1139547602371862558),(1310,136904701657289),(1311,11806479192865622065184),(1312,1139547061408850107),(1313,1089974476467519658),(1314,522480786076352594),(1315,842273746773524627),(1316,139103993299101),(1318,1094503914685292727),(1319,616566985867709920896671506464),(1321,1094477525197996179),(1322,103375185313602399407587400),(1323,10551785325185745502233),(1324,1094478076094898330),(1325,170436315242534),(1327,139104597450940),(1328,103911231332384),(1329,1139547611231699156),(1330,136905372786914),(1331,921139219441970303187357958226),(1332,139104597409979),(1333,4058720595963329904665),(1334,1187886),(1335,871584749912597875665628561425),(1337,12617969311018801094687),(1338,1288077325875019807),(1339,702630267789516861),(1340,4058576462630694944797),(1341,10201538649),(1342,139104396075153),(1343,15975290227836303171606),(1344,517249969341432039186687935647780430217282),(1345,12987070831177165439005),(1346,1121529913046376658),(1347,132506923581610),(1348,1099011915513610422),(1349,8929021365024385925136),(1350,7158183480145401471146),(1351,873801694353686703),(1352,846779546095443998),(1353,1139543759182545066),(1354,1139547061408858300),(1355,864759854442192960),(1356,1139531664621789362),(1357,1135043461848514738),(1358,12550815898),(1359,133606435250342),(1361,139103993348283),(1362,837755298839748666),(1363,41210936098294595000270728518506381343),(1364,309521584144385946649568280610),(1365,138548934877277),(1366,4908818530841300756292857697140758),(1367,9335169526511544623292),(1368,1139547611231781052),(1369,8486321992267675230262),(1370,129207784399023),(1371,824250548479680542),(1372,132506923581615),(1373,15906234534),(1374,9799082014),(1375,111225640025578960065454128),(1378,1121528814205984944),(1379,1139544862318485692),(1380,16175169585),(1381,563012083009732650),(1382,1134992876326101023),(1383,138544975421470),(1384,29319845736440266794197021),(1385,41875712355470533529755884903651868703),(1386,495449289687171097),(1387,106115422830746),(1388,4612208486566060097565),(1389,1053925882802675799),(1390,5111781293392435924909946780778527),(1391,1089954680358510679),(1392,129208119345182),(1393,12987052816778924843040),(1395,108203104102101054196080678),(1396,1116946039942357079),(1397,127005875363945),(1399,16174678187),(1400,16174784687),(1401,134156727894237),(1403,1135040155125456982),(1404,16980517040),(1405,85772310077578),(1406,1121528813869506649),(1408,16174669995),(1409,846779546229465235),(1410,9335137998014611202235),(1411,139104396075184),(1412,9298276039463032807607),(1413,13651113095330339184727),(1414,1139547061408899260),(1416,1089939836951568413),(1417,1089956880120168541),(1418,9150404784419448447030),(1419,1094498966211616915),(1420,12987016787981905428497),(1421,102816284008587),(1422,102815746990234),(1423,1094478076094898346),(1424,869298093987963025),(1425,842270998262898835),(1426,153824247165813226898073070772647151149090),(1427,995398333932773533),(1428,9335169523210190807223),(1429,103367622207080622914215958),(1431,10470252690),(1433,1139547061408465073),(1434,601692660903849129569289732122),(1435,601695987405275505502815215642),(1437,127001244287006),(1438,1396179110363324438),(1439,103366643802259),(1440,128658296397871),(1441,85765866643483),(1442,1288115259294613535),(1443,1950117466483327023),(1444,1139516821147631786),(1445,16980517057),(1446,76473450376141908490027165),(1447,55011733120625824411942943),(1448,100065758928919),(1449,85768014356507),(1450,6862891406993494630427),(1451,15436529831),(1452,102264782405655),(1453,79167052046361),(1456,1396163716931960863),(1457,11806425149670160719904),(1458,1441187618913247257),(1459,139104396075178),(1461,238046348001302),(1464,52782397054999),(1465,4169459609949857644561),(1466,6936818045462236225706),(1467,106115489857681),(1468,240187873930778806523334483997),(1471,292766963275653146),(1472,238046415151130),(1473,1139490427767218206),(1474,1288061931168718877),(1475,130307631538351),(1476,123617277192009961460531234),(1477,4464580488581832212528),(1478,6604326221794318213146),(1479,123315045737123898500644930),(1480,68725987057750),(1481,127008761045127),(1482,127008761110703),(1484,495431696293036049),(1485,1288112508703596570),(1486,11744755728),(1487,495445988937555997),(1488,106390084321065885076029457),(1489,7707793551371443539972945437532246),(1490,96217066422358),(1493,1040455770951762067),(1494,1135039055009685597),(1499,96768768688167),(1501,5030631847936351928743985414856736),(1502,4612181467718618890272),(1503,106114617417881),(1504,37783101322561060226703377),(1505,4611951758295341195293),(1506,869298093920854161),(1507,309514329630138465305336471574),(1510,788192062968700977),(1511,495428396751511581),(1512,9334899244554814988376),(1513,62128178995217),(1514,76471494611393044653211680),(1515,126451287154774),(1516,76471494611393044653203488),(1517,9335119959969285799983),(1518,1139541005302095902),(1519,1134986277444886544),(1520,9298239962829606625341),(1522,1080949679992332315),(1524,563010430923178013),(1525,307037240588872625725987373084),(1530,16980517099),(1531,6862891417438855102495),(1532,544999333969010775),(1537,4058549426188382871574),(1538,1139446443141357598),(1539,4058675539622400090138),(1540,86445058993852979486130207),(1542,76171476657679193709215774),(1547,8892123343590257336407)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076535 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1992098c085096d 0x12c333804b015e 0x22602580890cd2 0x23ec33f84850aa5) (w 0x1a0c2c687c5022a 0x2be33886810636 0x157c320867b0842 0x19c410386810636)) (q (w 0x283c21441378d06 0x2b3c2c680af022a 0x19c4340831b0d06 0xc6c2af8641026e) (w 0x81c33886830d02 0x4542428640815f 0x12dc1a387c9021e 0x4de0ee822b120e))) (q (q (w 0xd040e483471531 0x25b20a4c2d5086e 0x1f942b78149015a 0x52633988450b7a) (w 0x1a0418d81370cfe 0x19c433d8421040e 0x2a545ee8148826f 0x4dc1038a4d0cfe)) (q (w 0x12c33280af0ce2 0x22602580890cd2 0x2be1a383711465 0x22f409bca5b08c1) (w 0x4e42f483a508ce 0xed433c852d07f6 0x11341a689570896 0x6b433e81a50ce6)))) (q (q (q (w 0x12e43e8853f0a3a 0x1a0c0a4c67b0842 0xc6c48f415b8cce 0x1efc2e5815b0d02) (w 0x19c40d6867d034a 0x30140adc67b0842 0xfec47d88ea8397 0x25dc22583b50cfe)) (q (w 0x108c33c8c0d089a 0x1a0c0d6867d034a 0x283c0e5420d8d02 0x6b433e81ab0bee) (w 0x72e044804b0cca 0x125a10fc34d0eed 0x14ec35942a18636 0x96c1038c0c85ff))) (q (q (w 0xfec3df85d90956 0x19c40d28acf0896 0x1a0c21081ad0cfa 0x19f21b2c67b04b7) (w 0x6ac2fb81ad141e 0x12c332808906ca 0x12c3328c050396 0x14e412e40898112)) (q (w 0x8c420e81cb8a7e 0x72a1b2c6650cfa 0xdae118867b0842 0x19c43398a0f0321) (w 0x1d41b586830323 0x12c33883650cca 0x108c09c884e80eb 0x23ec33f89770cf2))))) (q (q (q (q (w 0x97429987a7092a 0xdac03a86810636 0x19c433382310cca 0x283c2fb40758096) (w 0x6b433e815b0356 0x19a403a804b0cca 0x19a203ac0890096 0x1d4044804b049a)) (q (w 0x43c2a84075840e 0xc6c341864102b7 0x1d4338824b0d02 0x22412680890096) (w 0x45203ac04b0cd2 0x19ec18083c70946 0x108c210867d0cf2 0x6440a44089883a))) (q (q (w 0x52631081ad0cfa 0x64634186670112 0x8345c58a030a21 0x19cc33e867b069a) (w 0x1a0c11b841d0842 0x19f2106c6810636 0xc060d281ad182e 0x644340820d0c42)) (q (w 0x6463418213006a 0x1cc1e4886501b5 0x45401e8041157a 0x19bc29f853904c6) (w 0x29e2106cc051476 0x30141068641021e 0xb4452a420d9476 0x12fc26385430a8e)))) (q (q (q (w 0x8cc168c3b7077e 0x97415082c70586 0x208c29c85cb06ea 0x14fc3df80af0aca) (w 0xc6c10e86730fca 0x2be33b866d0cc6 0xdf41cd83ad0cf1 0x19ec0ac84ff140e)) (q (w 0x12cc1da83fb080a 0x172c2cf84670542 0xc6c3df84b90f8a 0x4cc18080af0cfa) (w 0x2be3408213006a 0x119c41184070969 0x8d412f88530a6e 0xc6c0578641021e))) (q (q (w 0x19940c8820d0d02 0x84c01a803b0096 0xb5422c403b80ea 0x81c01d40af83a6) (w 0x14c06189688323 0xd0419f82a50036 0x15a441183c50712 0xb542ec85e110be)) (q (w 0xd344bb867f1356 0x108433986790cf6 0x6e18d86630846 0xae42a282c709e5) (w 0x66c1ba84ab08e6 0x1a0c3368673159e 0x1efc2ec87e51046 0x14e3318677025a)))))) (q (q (q (q (q (w 0x1a0c11b801b0c41 0x66c23a8052841b 0x69c341867304b6 0x8dc18d801b041a) (w 0x16e2029c6830d02 0x644029419b834a 0x84c01a804b0cca 0x19020c8c03b00ea)) (q (w 0x28ec482810f0266 0xb0c16884968267 0x159418d8375058e 0x1efc2e587e51046) (w 0x12440d483bc841b 0x12d425b846707f6 0x8341a3834b0692 0x1efc2e585b10636))) (q (q (w 0x4540e285b8841b 0x83433e8bd10f92 0x19dc33686630ce6 0x81c34082330636) (w 0x83629f853904ba 0x8340d6819b0cf9 0x4cc10386810636 0x84c01a804b0cca)) (q (w 0xee0c8803b00ea 0x1a0c044801b0d01 0xd411881490037 0x22633386830426) (w 0xed40d281ad09b5 0x22434082a10c42 0x8c400d87bf0b96 0x6e3418213006a)))) (q (q (q (w 0x199400d820700a5 0x1d410980350096 0xd343a7401b8076 0x2e0c08a40538efe) (w 0x72a044ca3b120a 0xec0448c050462 0x6c03a8213006a 0x118200dc04b0cca)) (q (w 0x130a01dc45f00de 0x6041fa406f8186 0x12c00d867480eb 0x12e060806e8037) (w 0x147409c8b610cd5 0x1a9c37d84230a7e 0x93c50d406f8e06 0x3bc07c80ad0c96))) (q (q (w 0x1bc361408981da 0x28944de406f8036 0x93c4fd81308183 0x4560e4896e8187) (w 0xd3449382310456 0x1b7438380c30e1a 0x2b405f864b14ca 0x28f446580ef01f2)) (q (w 0x23c03786f90dfe 0x1334361866b0df6 0x1bf43df85d90fca 0x6c35387050842) (w 0xecc06e84648187 0xc2c1c482cf0e12 0x1bfc061870b0636 0x19ac37d808f00de))))) (q (q (q (q (w 0x14743f285650d86 0x1c1421086fd0a7e 0x222061c01b0d4e 0x3bc056838d010a) (w 0x249c3ee83ea810b 0x214386834d07fa 0x2fc4e086dd0e0e 0x232c077890f015a)) (q (w 0x19ac37d808f0dfe 0x17643f284cd0d86 0x1bf425c859f0f7e 0x2161be87050842) (w 0xfbc0aa8115045d 0x2b405f833d0dba 0x1c2c18d830b01de 0x167c061837d010a))) (q (q (w 0x1f9425c84cd0aca 0x108437d86fd011e 0x1b0c35386ff0e0a 0x216037801b0cd6) (w 0xd3420e89d10bd1 0x2a24386870708ce 0x1c245108387122a 0x1b7405684428113)) (q (w 0x25bc26681d301de 0x1c1a061c08f0fca 0x1a9c061841d14ca 0x5a411740c38df6) (w 0x74c07786dd015a 0x1f944b784cd0392 0x128c48740dd811e 0x45633586fb14ea)))) (q (q (q (w 0x21642298afd0615 0x45427384e90b76 0x37420e8707078e 0x1a9c16a80c306fa) (w 0x1b0c37d808f0dfa 0x6c03780850cd6 0x21437e86a70112 0x22600d86ff00de)) (q (w 0x2fc38383670db9 0x29d4077841d121e 0x159c2b287db0fca 0x23c37e86a70712) (w 0x1c2c18d866b0d86 0x6c37f86fb0112 0x1c241c380c08113 0x1bc00d80850112))) (q (q (w 0x6641dd812480df 0x8040978293092e 0xf141c48079010e 0x7b4103870b0636) (w 0xb5452284590392 0x172c37b870106fe 0x216425c884d0f7e 0x1a9c21188450b7a)) (q (w 0x5644c340858e06 0x2260e481dd0dba 0x224232814b05e9 0x1bf433580850e12) (w 0x1bfc382852d0df6 0x1a9c381842300de 0x128c38340858036 0x243c24b83b5076e))))))) (q (q (q (q (q (q (w 0x1efc2e5866b0fee 0xc6c21187e5099a 0x6044fb40c18dfe 0x125c1db8a4d0e0e) (w 0x1c2c18d80c10dba 0x108c3df85cb040e 0x1c0c37d86fd0d4e 0x1bfc03780851322)) (q (w 0x3e432540858036 0x30e1a7864a8183 0x155a06ec0f9173d 0x81c037411581f2) (w 0xed40fd83ae8263 0x172c233849708c2 0xd12099c7bf0f8a 0x27a20a4c0bd0556))) (q (q (w 0x23404381490536 0x118c167830b0612 0x119c1da82b50112 0x216444687c5092e) (w 0x1efc42288470b96 0x1bec37e866b0636 0x1bdc34587050842 0xe5c03786a70dfe)) (q (w 0x6c098870b010a 0x119c0ab83408113 0x52e42387c5111a 0x107438388d91619) (w 0x103436e80bf0296 0xc6c33586a71482 0x1c2437d82d50e16 0x283c383414b8dfa)))) (q (q (q (w 0x1534487894b083a 0x1c240a5870d069a 0xe5c35386f70d16 0x1bec18d86fd07ae) (w 0x4c438580850112 0x4ca0a5c01b0dfe 0x1a9c4098707083a 0x4ce1c386fb0636)) (q (w 0x4cc54d81fb0765 0x1c2c044814b070e 0x1bfc03780850262 0x3e4324401b8036) (w 0x21609c8ae680df 0x1de2044c2450455 0x19ea098c77f1696 0x24a2099c6ed0fee))) (q (q (w 0x17d20a5c34f1056 0x1d520abc0f90206 0x1df43c5865f11fa 0x2b3434141918de6) (w 0x1bd43fb86828333 0x55c08685f68337 0x4a459a8760821b 0x72e07c896082af)) (q (w 0x9aa106c11d13c9 0xb7210ec2470232 0x21ec00184690ab2 0xddc171854f0246) (w 0x48e07a86528007 0xcca099c1330e9d 0x1d4212dc01b04ca 0x97632d867d01ba))))) (q (q (q (q (w 0x125c0cc84350955 0x64418d87c906ea 0x208c26785cb0bb2 0x8243f2853f0f7e) (w 0x8c412888d704ba 0x14a20c8c01904a6 0x19ec334864116a6 0x11ba0ccc6830ce6)) (q (w 0x19d43a48159017e 0x23440c8875d0dce 0x6c031823104b6 0x96e5a5801a8323) (w 0x67a132c1191131 0x5443e48c0d0636 0x64135820901e2 0xa9642188ca833f))) (q (q (w 0xaae0868bf70a4a 0x99446b81c3033d 0x20cc0be877a856b 0x72c5e184e703a6) (w 0x1964047823b01f2 0x19ec36986ed0efe 0x99415a84210e9e 0x8ec41a42b58032)) (q (w 0x23c05f82650ca6 0x19d43a4876502b2 0xad43ae86cd0dce 0x6400d806304b6) (w 0x242c5fc42658322 0x149215ac68102fe 0x1bcc3aa86170206 0x12cc1a3846717f2)))) (q (q (q (w 0xad40bf81c11092 0x6408c826b0412 0x13345ec839c8573 0x9ac10480f10fca) (w 0x17d406e860885a3 0xd1c16ec7c70596 0xad40e08849021a 0x974168820904d2)) (q (w 0xae4171c8d10036 0x23440c880190036 0x6944b942b984ca 0x182a180c11904d6) (w 0x3c407a826b0382 0xc04199c653137e 0x1d240ac808f017e 0x1d7436686e70cea))) (q (q (w 0x6400d80630572 0xae613288d10322 0x2fe455f81a91551 0x1a0c34083fd0b26) (w 0x19ec33486770cfa 0x12e42cf88cf0cc6 0x18443fd85fe8603 0x14a19ec53f10d6)) (q (w 0x40c53781510ff6 0x21ac18081c1067a 0x6943f2853f1046 0x54608c826b0412) (w 0x67c0cc81c10555 0x640a888d704ba 0x1d841048a9a82a3 0x148c1be81c903a6)))))) (q (q (q (q (q (w 0x1d7c3b281591596 0x1d7436686e70cea 0x5443ac86950e2e 0x64413288d10572) (w 0x23640a8c01b00c6 0x66607c8b788323 0x99600d83b902a1 0x6a0abc1e302ad)) (q (w 0x40c2d242ab84a6 0x9aa15cc6cb0c12 0x6c08c830183a2 0x6219ec2ab02a2) (w 0xaac180826905a2 0x301a134c01b02a2 0x9a436686751182 0xcf400c830101e2))) (q (q (w 0x9a600d81510556 0x196c33e80f91775 0x9a420e83ed0b36 0x18c155833d0412) (w 0x9a613280190036 0x17dc18d82cb06e9 0xaae33e8acf0d02 0x6c08c82510601)) (q (w 0x82455342d182a2 0x196c33e830181f2 0xcf620e859b0ebe 0x67e46b81d1033d) (w 0x2304329823b02ad 0x1b9c33a87490eca 0xcf446b819f0d9a 0x99413482d10322)))) (q (q (q (w 0x6c031801902a2 0x55e08c89e482a3 0x193c33880dd0e6d 0xb34081861681bb) (w 0x64615a8bf90572 0x1d04303810316e5 0x2b423381910ce2 0x212450084b3068e)) (q (w 0x8740b9817f0382 0x64612481190412 0x64412482e301b9 0x96c00d815111a2) (w 0x67e473896e8323 0xcca132c21d02e6 0x1ce404782651182 0x23440c886cd0cea))) (q (q (w 0x6c124825b11b6 0x55c00d419182a2 0x82400d425b82a2 0x6441ec89e484cb) (w 0x96c06e801b02a2 0x1df418d819884d3 0x19ec3a786d30cb2 0x99413484210e7e)) (q (w 0x244212dc06304b6 0x1b6c43a85fd0206 0x2e82134c2ab0f86 0x1cdc3a086070206) (w 0x72413486710e8e 0x208c0b981c10452 0x87442287e51052 0x6c0a882450412))))) (q (q (q (q (w 0x9a612d88d10322 0xb72155c1c10555 0x9ac15581c1021a 0x208c46b83d904ba) (w 0x91413482090fca 0x234400d819102a2 0x234413480dd04b6 0x2b74569425b84b6)) (q (w 0x4340c88063181a 0xd0a06ec0dd04bb 0x21e42bb89f10006 0xb242738791111a) (w 0x2cc0a58929058a 0x1cec39b87450c0e 0x193c33887470e1e 0x235c086826504ba))) (q (q (w 0x6c213820d02ae 0x96c1eb819102a2 0x6c0e8821c8007 0x52a0abc25b02a2) (w 0x19c439b87410596 0x47401686070c9e 0x7044f1414b81e2 0x52c10480dd041b)) (q (w 0x5440ab81910006 0x222c52140dd8036 0x91c10e817f02d2 0x52c180865a8297) (w 0x1e3c2cd867d0e82 0x96c00180dd083a 0xe0a8801b00c6 0x1d7c0b9841d033d)))) (q (q (q (w 0xb412289e504d6 0x1b3433a8739011e 0x18c0a881910006 0xd3c32040038036) (w 0x2f04303402d8ce6 0x14945aa82cc81bb 0x6c10180028297 0x6e60686708007)) (q (w 0x189a0a8c1030429 0x18920abc10501fe 0x18720c8c62f0b8e 0x16720cfc1050226) (w 0x19e433d867108ba 0x19b40168a3b0ce6 0x85621084230cc6 0x87618e80810ca9))) (q (q (w 0x13bc524425b8df6 0x2f6c38187050e0e 0x96c2118421083a 0x20418e85570c96) (w 0x189c37d86f902ae 0x61c00186fd0cd6 0xadc1728bea84b7 0x15dc1bd83770592)) (q (w 0x18244ee80ed0f22 0x2dda12ec7130102 0x1d5412e82658236 0x1d1212ec0cd043a) (w 0x128412e826997aa 0x61c001845d04aa 0x18bc238863c84bb 0x18cc30f862d0c52)))))))) (q (q (q (q (q (q (q (w 0xc102845d04ba 0x1a0212ec255030e 0x187418e820517aa 0x61c001825d0ce2) (w 0x7042f9425d84aa 0x19c2155c10301fe 0x9ac10282ab056a 0xc12a825d01e2)) (q (w 0x300c372425d830e 0x6460c8821d0ca2 0x186c317834f0295 0x1cda0c8c1910102) (w 0x11740c8864f12f6 0x12a405689be8323 0xae65ea863c856b 0xad415c808104d1))) (q (q (w 0x81422e81910492 0x64612e81870006 0x19c430e802d14d5 0x9740c380030322) (w 0x3fc07c861a805b 0x187408486408323 0x97401681918322 0x155a016c1870006)) (q (w 0x18e43a0865b0102 0x10740c380030b36 0x195c557865884bb 0x1d341e6874e84d3) (w 0x10842118557044e 0x61c001845d04ba 0x18d45578636844f 0x1cf4557873e856b)))) (q (q (q (w 0x9a411382b50102 0x108c22e825304ba 0xc01682150842 0xc0c88205030e) (w 0x29fc3774215830e 0x18e40408b291126 0x61c00188d10b36 0x11745a58741083a)) (q (w 0xb420e81870006 0xd1c1ad4227842a 0x19e433d84b712ee 0x19c43368bdd0cc6) (w 0x81422e82270ce6 0x108421181870006 0x89e10a8255005a 0x9ac15581c30cf9))) (q (q (w 0x85412a822701e2 0xc12d802d083a 0x9942fb402d830e 0x14c1dc8784842b) (w 0xddc210841d069a 0x1e4426685770fca 0x1fdc5ac80ec844f 0x61c001801b044e)) (q (w 0x18fc196878a84b7 0xc22e825a84bb 0x1b8a12dc205030e 0x16043ed801b0fee) (w 0x1822134c8d706ee 0x11d426342b584ca 0x15dc24a89511262 0x13a43c887a709be))))) (q (q (q (q (w 0xad439b808101da 0x18bc389874b0eaa 0xc00d87570d26 0xad612d8205030e) (w 0x1b9432880810395 0x16043ed86730c5e 0x22240c380030e6e 0x96c22e82b50397)) (q (w 0x96e10281870006 0x42408882150c81 0x3c413582ab0c3a 0x61c001825b0213) (w 0x96e3fb8670842b 0x19cc31783df0e6d 0x2f7c1b68bac8557 0xc743a342b586ee))) (q (q (w 0x247422642b98c7e 0x3b415a84e90386 0x1d5439b808104ca 0x11741bb88d70c5e) (w 0x27aa132c1870006 0x874121822d044e 0xd3431f87470102 0x6c22e837704ca)) (q (w 0x8540c38003040a 0x99607586708487 0x108439f80810c6d 0x3b40568a2f0fca) (w 0x1f6c102801b01d6 0xc12185811046 0xc0848215030e 0x9440e54109830e)))) (q (q (q (w 0x1fdc46c86ec8397 0x9a40a582270842 0x11740e582510912 0x9140c380030036) (w 0x64200dc109040a 0x61c001801b04a2 0x44430e401b8212 0x3fc2f941098206)) (q (w 0x18d2084c1090bee 0x25044a14111863a 0x1bf40c180bf069a 0x55c36e86270e1a) (w 0xc016801b0cd6 0xc7437d414b830e 0xb400d86270296 0x1c320a5c1870006))) (q (q (w 0x2b44a14183952e 0x7743ed824b0456 0x155c55685810c96 0x1bf418e808106ee) (w 0x19ac0ab81830df6 0x61c00186270e1a 0x6e0a5802d0036 0x1e72016c11b1415)) (q (w 0x24ca0a5c38910b6 0x46c10c4183803e 0x66e0cd87568397 0x197a10ac11b0671) (w 0x866379878b1786 0xb0c16383270a8d 0x90e55286e4844f 0x9a632480b30dc9)))))) (q (q (q (q (q (w 0x86632f80f90431 0x194215ac2cb0d49 0x17a2166c9610f3a 0x96400d42d187fa) (w 0x18e418e874085bb 0xc0656d873e85c7 0xc9e312831d0dc5 0xcce30d831d0c9d)) (q (w 0x16bc2ea89890ba1 0xcf60c384768673 0x22a1adc1f10d61 0x72c01a408b818e) (w 0xd960338b028397 0x16da1b3c39313c1 0xf143874127824e 0x17d21b5c26f0e56))) (q (q (w 0x22ca1b8c609069e 0xff43ae4375816a 0x22342dd89ca8727 0xe6e13b845e8733) (w 0x2c7c1cec17304d5 0x76c00a43af8492 0x1b8c18d86e68773 0x1e00381d48777)) (q (w 0x1dca0eacab70cf5 0x1dda1dec77b083e 0x1cfa1dfc77f083e 0x48c33a43c397ae) (w 0x2622086c10d0c16 0x37432741238836 0x1d9418d874681bb 0xf36128886c8793)))) (q (q (q (w 0xf66376841f0dd5 0xf7e32b841f0cb1 0xfb63a6841f0e9d 0x19721f7c0f30ca5) (w 0x1b92200c63b01e6 0x1ff433d44079812 0x1bbc20d86ea8823 0xc1618283a2882f)) (q (w 0x1e0c3a0831b0ebd 0x10a61dd86f28747 0x19ca21ac34f0ea9 0x19a221bcb531686) (w 0xebc599443b9196 0xdb21d7c24904d6 0x67c33544438206 0x106c2d7445782ae))) (q (q (w 0x285414a44718ba2 0xd3c3da4295869a 0x12161dc822a88ef 0xa5a060c0c10cd5) (w 0x76c117448787f2 0x1e9c218448b82da 0x10c62c0857b0a72 0xdec219842f135d)) (q (w 0x30c37e442f8862 0x576217815c8187 0x30408781050c81 0x10be12784848183) (w 0x10c641f81050b59 0x12463df852f0be1 0x12a6381841f0e09 0xb6a25fc1210155))))) (q (q (q (q (w 0x10244b542db85aa 0x13462a084848987 0x134e33c841f0cf5 0x97a26dc06b162d) (w 0x238c25344eb8a6e 0x15e1ad805689df 0x4c4c9435b83ee 0x2aa279c27904ee)) (q (w 0x3dc2fa407780ee 0x2fc1a045038202 0x148e3ce856b0a23 0x4243188b5b0ce9) (w 0x1d7408287048213 0x14e451f45298cf6 0x189c079866a8a83 0x3f430d45498c96))) (q (q (w 0x78e0f18b348aa3 0x154e5b2807f0f29 0x181215ec1390579 0x2d40f1455783a2) (w 0x6d430741e38476 0x5f6419817c8ab3 0x3dc2a8455b89ce 0xe4e1c9875e8aa3)) (q (w 0x1bfc32980f70ce9 0x215c07440c18182 0x3c43c681088abb 0x15fe3f787068abf) (w 0x154430e81070c81 0x5ac06f45498a92 0x15460b0822c81bf 0xdc2c3c0c50029)))) (q (q (q (w 0x15d22c4cb1f14b2 0x161c06f458d818a 0x31c2c640df82d6 0xe4e1c9876482d7) (w 0x97c0d282311519 0xbcc17e85908b0f 0x190408585f68b1b 0x161e2c382628b27)) (q (w 0x167632d810f0ebd 0x169636681050ccd 0xde52c8037163d 0x202a281c5030b25) (w 0x164e0a182010392 0x22ba2d3cb4b0f11 0x9e41cd45ad825e 0x2d4402b86668737))) (q (q (w 0xba609c82e880af 0xc3a1d4c4090751 0x204436845af90b6 0x68a2dbc73d0cf2) (w 0x1e745aa45bd96ae 0x230c39e45c981d2 0x6122e9c6710d92 0x20941bd418582c2)) (q (w 0x24e04980ec8bbf 0x16e172805b0a79 0x27da29eca23171d 0xd343a945e18826) (w 0x177e2ef88dc8bcf 0x1e9c150c3b50541 0x17e620e821c8beb 0x98c12f814f1711))))))) (q (q (q (q (q (q (w 0x18361a6833e8c07 0x22a230cc3890df9 0x76c5914621808e 0x11a4430892c8c87) (w 0x6c37f46559656 0x20a447781f88037 0x1a162b283c48ccb 0x1bba2b5c56b0689)) (q (w 0xf1c0c7468f83a6 0x1a960e989028d33 0x1aae05f856b0fed 0xf4c2f0849b14bd) (w 0x1b9c2f8865287a7 0x172437246b18dfe 0x23042a942cd859a 0x172637f86cd0c62))) (q (q (w 0x2a3a35ac41f0eb9 0x3f42a946b98376 0x1afe0b685868aa7 0x1b3e19180810615) (w 0x57a0f1c35103c5 0xc415982ad0aaa 0x15bc1118511068a 0x11642e085bf099e)) (q (w 0xd444d942ad817e 0x170607e89428aab 0x211a187c565061d 0x59403a46e1940a) (w 0x1c060598a5680eb 0x6ec0d183ab13dd 0xa3439c473182da 0x3e439c428d8df6)))) (q (q (q (w 0x8340e586710c9e 0x19c20e5c28d01e2 0x72c30387390206 0xa361a683768397) (w 0x22d23cac0430005 0x6dc546479780ae 0x1c443dcc161048a 0x1f7e15d86b88fbb)) (q (w 0x9343278be90e8d 0x1cfc20c81cb0496 0x6040e747ef8df6 0x73c12287ee839f) (w 0x201c39c41cf8032 0x1f6c104862d0ce2 0x1ab420e86c90a7e 0x1fee17586fa8fdf))) (q (q (w 0x1fbe0e586ad0fde 0x1cfc3a38bd30f49 0x181c44587a59562 0x275c0d281b902fe) (w 0x1fbc2a88b3f02c2 0x73e00c8711039e 0x83a3eec7dd0031 0x1f760e787dd0006)) (q (w 0x72c0018bcd1359 0x1f7437d873f0832 0x1ce422e815c8fdf 0x1f7437d87450396) (w 0x2a8a3eec7ef039e 0x11745de47ef870e 0x1fbc3a387390006 0x643ee81cf0396))))) (q (q (q (q (w 0x1f7449186ad083a 0x2f4c26541cf8032 0x106c0e58745076e 0x15c4b744cb8df6) (w 0x1fbe5d187388fbb 0x132e37d81b50995 0x14cc0dc8bb711e1 0x132c1db85870c0e)) (q (w 0x106c36481cb0e8a 0x1bec0b081cf0e7a 0x132e00c87110f72 0x5fc30383f50f49) (w 0x16f40d2817b0372 0x73c00c81610996 0x132c0e8852c8997 0x13941d247a5839e))) (q (q (w 0x5b43d285bc8ffb 0x73c00c84cb0a5a 0x1e9605989be8997 0x1e5a113c22706f1) (w 0x6b400186710396 0x47410647978d5a 0x1e5c10686fa9007 0x1e94327480b8032)) (q (w 0x200c02b880b0236 0x1ab420e81cb0032 0x290a08dc7970df6 0x174c04981cf02aa) (w 0x1bec124841d0396 0x181c0d780190f2e 0x5e454a40938d5a 0x142439e47a59486)))) (q (q (q (w 0x15c10487a5039e 0x46c30381af0126 0x1bec12486ad0d92 0x24e39b80190f2e) (w 0x5cc0bf8ab11485 0x24e04986708237 0x9ac303811d00ad 0x14740d281af03ee)) (q (w 0x1074364853f140e 0xb2c28547978d5a 0x47439c8607035e 0x145c11441af883a) (w 0x9ac0d281970a0e 0x1ab420e83b7035e 0x1cf40e78a42832f 0x1d1400c86c9032e))) (q (q (w 0x5543cb41978412 0x47406e4197832e 0x290c0b9826b134e 0x65c09c873d039e) (w 0x1ab420e86c90396 0x24e00c80930e8e 0x19c406ec0571195 0x1ab4049841d0396)) (q (w 0x65e28e835a8127 0x1fec00c82450125 0x1d0a049c1cb0d5a 0x1efa0d7c0930996) (w 0x290a1adc73f0832 0x2e721dbc16d11b2 0x72c188873906da 0x5b447345078126)))))) (q (q (q (q (q (w 0x142e428835b03e6 0x106442281eb0991 0x1afc0d9873f01c6 0x142c297825f04c6) (w 0x1a4439d80cd049e 0x128410981cb0e22 0xb1c16985448993 0xd3c22a83790682)) (q (w 0x1cdc39c8847111a 0x7cc0e4822b015a 0x4b420c88451052 0x8c411e81b30e7e) (w 0x15dc12f82630d7e 0x1c44348873b0a5e 0x132432781cb0e1e 0x1b2404986fb035e))) (q (q (w 0x934285422b8032 0x6404986c90456 0xd444e68ad88457 0x1cdc02384f70c9e) (w 0x7cc0e48563015a 0x1afc29788510ad2 0x15a169c1cb0e22 0x147430381f70f2a)) (q (w 0x10644d6853f036a 0x8ac3a382d30e7e 0x1b240e586fb035e 0x15a0d7c0190126) (w 0x4743c6422b977e 0x72c5e08ba30c0e 0x2d2208ec7390832 0x15c08e874702c2)))) (q (q (q (w 0x7dc0e4822b0c9e 0x24c364801903e6 0x10644228829035e 0x4761ad85d90e7e) (w 0x5b443480471749 0x64049811d048a 0x21a4597411d835e 0x8ae0238820835f)) (q (w 0x5ec0ce88690066 0x64049816d0346 0x8aa169c11d025e 0x8ae019809300d6) (w 0x24c11581610451 0x6404985510032 0x9243f787468457 0x6411582d30e7e))) (q (q (w 0xb4c39f84190bb6 0xb4e3ca86068457 0x14bc37d81cb0a41 0x58452143418456) (w 0xb82264c0190126 0x14b422f83d103c2 0x141c26481cf08fa 0x73e00c83d7084e)) (q (w 0x15141aa82c30f8d 0xca411e812d098e 0x57412f81b3064a 0x1a4439d8745135a) (w 0x8ac37d81cb0e1e 0x89e113897883c3 0x8f6163832b06f5 0x14bc20c81cf03c1))))) (q (q (q (q (w 0x1f720e7c3410aee 0x97c0d980e303d6 0x73c3ca862d15aa 0x1b240e586910e76) (w 0x8ac37d80190426 0x73e250852f0832 0x6d416587ff1631 0x1bec0e581cf0c0e)) (q (w 0x16c42bb84190456 0x6d415a41cf8682 0x89c11e853c83c3 0x18b456a86030366) (w 0x1d1c0f086070f2a 0x1c3c348873b039e 0x8ac37d811d0396 0x16c42bb852f0832))) (q (q (w 0x4761eb835b0e72 0x1cfc00c84cb076d 0x68a049c093023a 0x584549411d82f6) (w 0x29ec2dc41b38032 0x24c5a58740839f 0x54e0a983c083c3 0x161a113c9c707d5)) (q (w 0x29943a2422b82c2 0x1d0211ec0930e82 0x161a15ac0930376 0xed437d84930f52) (w 0xad4546844d048a 0x1d0400c81cb0e22 0x1eac4aa42e18126 0x62192c1cb0df6)))) (q (q (q (w 0x8f457b82e102c2 0xe7c39b41b38366 0x89a11ec8790e72 0xf0c1bf84b90b3e) (w 0x16f40aa816d0e7e 0x1cf404987410032 0x24c3a081b30376 0x1cc41c541b38e86)) (q (w 0x6cc1c680930e82 0xed43d641b38032 0x2d9c1c64227834a 0x111a170c0930e82) (w 0xb82113c44b044e 0xb861c6801902d2 0x1ce4001845d0f6d 0x1ce45c887450396))) (q (q (w 0x6cc4cc874515ee 0x1d1c1c580930e82 0xfc4521432985c2 0x9141948019071a) (w 0x2bdc27743298032 0x982195c7470396 0x72c2f18539101a 0x12ac5c887388683)) (q (w 0xfec19587450682 0x1bec3a3838b072e 0xaec3a2432b8462 0xaec57b82268577) (w 0xe2c35681cb0656 0x290c00c42bb8df6 0xca415d838d02d2 0x1d0417080190366))))))))) (q (q (q (q (q (q (q (q (w 0x23dc29942bb8126 0x124c11e85cc85c3 0x174c0018b50847b 0x1ab40e583ad0ce2) (w 0x11340d282bb0366 0xeb2194c0930e82 0xca4211873d0576 0x2bda15dc1b30d5a)) (q (w 0x72c113846714d2 0x108400181ce8653 0x1d1435684050e7e 0x1d1c57b823c839f) (w 0xfec22281cf047b 0x6cc00c86fb0652 0xaec1e38745076a 0x8f20e7c0930e82))) (q (q (w 0xfec1e38745076a 0x24c3a082bb0896 0x70c04987411696 0x73e0498741039e) (w 0x1d0c39f84e50109 0x27b435640858846 0xaec1da80850b42 0x1ab40e7873d0d92)) (q (w 0x21604987410366 0x6ce22482e104bd 0x119c3a281cb044d 0x9342098a5f1562) (w 0x6404280930e82 0x143a0e7c1e10df6 0x1540ec83850b0a 0x4e40f981f7074a)))) (q (q (q (w 0x11841128a8683c3 0x1efc211873d070e 0x255429788050e7e 0x193c37d87470396) (w 0x1d040e780850496 0x6412280190126 0x8f61228018844b 0xaee25583db0685)) (q (w 0x1cdc46b86710166 0x14c42b487bf10f2 0x97c32787470a5e 0x8c40e781cb0496) (w 0x8f611e86fb0032 0x1d042de84451109 0x8f439f816d0126 0xb8600c822500c6))) (q (q (w 0x214170838700e9 0x8f439f822500c6 0x92c192864e80eb 0x6444b8745048a) (w 0xed40e787470126 0x1cfa112c07508ce 0xf8415e423d91b2 0x17643e884a7074a)) (q (w 0x8f421188050972 0x73c3a386c90272 0x1d42338231076a 0x5842de4075844a) (w 0x18c15ec1bb047b 0x64049874100ea 0xa03ac225072e 0x24c3a087110d72))))) (q (q (q (q (w 0x896107801900ea 0x15741f9805903b1 0x1acc28688cb031a 0x2d4440d86af04c6) (w 0x1b240e586910e76 0x1d1c042844f0426 0x18b437d8019039e 0x2e6416940598ce2)) (q (w 0xe1c3d0418d8396 0x108c210873d0e7e 0x1d040428059031a 0x16637d80190126) (w 0x1654286853909b9 0x15421181e103b2 0x63609c81f703e6 0x2a1c297837d0b1d))) (q (q (w 0x72c11f825f02d2 0x98c17f838483b3 0x21443e8852f074a 0x1cec0ec818d0a32) (w 0x108c10981cb0d22 0x89444b83d70272 0x113c0e78747076a 0x1b240498741010a)) (q (w 0x11fc0f7418d8032 0x8240cb41cf8e22 0xdf437d83a50b2a 0x2140e78a89031a) (w 0x4e42118741076a 0x24c11288970d92 0x21409b86c8831b 0x14b429f851d0936)))) (q (q (q (w 0x1b242118139031a 0x89444b8741078e 0x1ae403141378126 0x1d0438881370273) (w 0x6603a80190126 0x24c3a081c300b1 0x6ec03140598032 0x24c3a0801900b2)) (q (w 0x6940e589ac8033 0x16615a86ad0842 0x1cfc02c81c30df5 0x1cf202cc0930e82) (w 0x16400c80850f62 0x69415a86ad0a12 0x11343a040598d92 0x6602c80190126))) (q (q (w 0x191411083fb131d 0xc642a340598476 0x8dc27640758626 0x24e23485e8810b) (w 0x17c209bc8f50611 0x7ec114418d81ee 0xc520cbc24d02c2 0x1e14056867d01ee)) (q (w 0x196c1228707032e 0xa5c4e141978496 0xe2c1fa859d0462 0x92c3838197126a) (w 0x50c122818102ea 0x50439484d0832f 0x31c2e841cf832e 0x65c59f40c7818a)))))) (q (q (q (q (q (w 0x65c01985d0832f 0x17420cbc141039e 0x80402281db008e 0x4741144197832e) (w 0x7fc0fe8161023b 0x10643f24197832e 0xc344218672839f 0x2cc32c41d9878a)) (q (w 0x19ac44e89ac83c3 0x1d4405f86ee83df 0x55e0ab86fe83fb 0x1f920ffc1d31059) (w 0x9145ba42258836 0x171a11fc1b702c2 0x35445542b580fe 0x23c2d78a7485a7))) (q (q (w 0xbfe1bf83e885c3 0x18c433a80fd02ad 0x22fc3ad40fd88ae 0xc5630c86fa82af) (w 0xb8c3af43258e12 0xcae56786748653 0x1d021a0ca770dfd 0x19f432d8639136a)) (q (w 0x1e443df841d0b36 0x30419e82630a5e 0x18c00d803f067b 0x11400182050116) (w 0x1fd44fb822c807f 0xce01f81670066 0x1ce404086550e91 0x19d43b087650c62)))) (q (q (q (w 0xfe00182dd0ec6 0x8fc0ee820500c6 0xfac236812482cf 0x1f403d81a90926) (w 0x26fc2d885cb0b3e 0x55c3cc87bf0972 0x1d84318875f0eba 0x1c5c3b186750eb2)) (q (w 0x3c41d9806305ba 0xebc1c688d1015a 0x2a54520896d07f6 0xc12281fb040a) (w 0x59c0ee8b4b047e 0x1f6040873880f7 0x81411f844f007d 0xfac5c085a2807f))) (q (q (w 0xfc3b08a9b06fa 0x3c40aa80ad0726 0xb743ae88d50cea 0x8a40b48089073a) (w 0x81403d823f048a 0x4bc03e84b0807f 0x12dc5938afb1266 0x5e40aa8881152a)) (q (w 0x19d4101863101e2 0x5a446a8089073a 0x1ec11f82450452 0x112c01f4089840a) (w 0x5cc0bc82dd0112 0x18c03d82450452 0x119c3db403f847e 0xd1c101845d0abe))))) (q (q (q (q (w 0x1ee12984b3096e 0xce400989fb1465 0x11419b845d054e 0xa5c1e78027023e) (w 0x10c4378413081a 0x2aec5c382030282 0x1d12013c07b04a6 0xa5c3408755043a)) (q (w 0x3c42098b87081a 0x9c101863d10de 0x1a0418f875480f7 0x2261bb85810fb6) (w 0x21bc078803f0de6 0x9c3a283470c7a 0x94c03d84b708ba 0x117404440278406))) (q (q (w 0x3c408c863d0e8a 0x1bcc3aa834d079a 0x1ee013878b007e 0x174173845103ad) (w 0x8ec1a68375142e 0x226101845c80bb 0x224541805d0f99 0x2d43c5823b03e2)) (q (w 0x17601f86f30cbe 0x197c02e80f90d01 0x176013875500f6 0xf3203dc2030321) (w 0x1ee03d808981e2 0xf34031412580c6 0x6a601f842882cf 0xb5c09684d700e1)))) (q (q (q (w 0x254404f847308ea 0x18945ac892d0d9e 0x59c10a81190bfe 0x138434486e9019a) (w 0x15ec3d3885f0b02 0xd341bb85770dc6 0x39a04fc1250dea 0x192410180b316b2)) (q (w 0xddc2c087db013e 0x49437a834d0352 0xfc031802700ba 0x96a04fc03f0cd2) (w 0x1f243f2831b099a 0x1fdc53d894081cf 0xe2c4fe812d8406 0x50c0d0829707f2))) (q (q (w 0x594096889c8343 0x6dc07381a10346 0xea45c384d281cf 0x2e1c1e1412d8896) (w 0xddc18d83a90896 0x4b43fb87910aee 0x1fdc101861c825b 0x1f243f2832d099a)) (q (w 0x6dc02e80e7025a 0xdb448f878481cf 0x2f7c12e87a70aee 0x85408c84e90f22) (w 0x39c1a688d70336 0x6dc02e8027007e 0xf3455580e6825b 0x9c092809f025a))))))) (q (q (q (q (q (q (w 0x10643ec409f80c6 0x9ac3a780f10f92 0x68c22e817502ca 0x6dc5c381430406) (w 0x1d4422e812281cf 0x6dc55d844b0406 0x2a6c3a941258e9a 0xfec1f6852d0126)) (q (w 0x48c3a8844b0986 0x6dc10181fb08ba 0x494073874d0eae 0x176013805d01ce) (w 0x112c1be8acb0ea1 0x2e1c1d9875700a6 0x6dc0d1816502aa 0x130c3a840938286))) (q (q (w 0x1d343f2822507da 0x9c04f805d0126 0x9e2668205030e 0x9c101807b0555) (w 0x9e1028187013e 0x1e6420d8a7b0bc9 0x68c0a1805d8eb6 0x8143b181b702ea)) (q (w 0x1ee10180270ebe 0x1d8a049c4b50ec9 0x1f9c3a4405d80ba 0x59433a875d0832) (w 0x3c402e81430346 0x1d7c101807b04d6 0xfc01386e7036e 0x6dc225405d840a)))) (q (q (q (w 0x107c3f3407b80ba 0x1d6c135875d01e2 0x1ec5c381810812 0x1743a4803f0dce) (w 0x9c33a81b7004e 0x17620d8750804f 0x1ee16a834d0a45 0x194a03ec07d0f39)) (q (w 0xb7433a409f842a 0x424079809e81cf 0x1d2439c80810b8e 0x107400186310dce) (w 0xb74073875f00c6 0x27e013803f00c6 0x3cc50582510ca5 0x18c07380f10212))) (q (q (w 0x9c0018631013e 0x1f944e788d481e7 0x1d2403e84cd0386 0x1b9c04f806301ce) (w 0x9c0018631007e 0x9c03182dd01e6 0xfe3c88b9a804f 0x2e6203ec47d0905)) (q (w 0x840c1409f8846 0x190c0ba83648043 0x3ce0ba893481cf 0x19cc32085550d05) (w 0x14bc298879101d6 0x3ac2aa84e6824b 0x19ac32586fd0e1a 0x2512092c12504be))))) (q (q (q (q (w 0x4b600a857504ee 0x24b4313418386ca 0x1e9c297825f0e16 0x29620d0c4e90f22) (w 0xbfc38440f381e6 0x60a0d4c7050e06 0xc1084037806e 0x75e5b585668307)) (q (w 0x192c33580f50c01 0x1a643ef40f58a06 0x54e1c881528407 0x46a102c1cb04c9) (w 0x3fc10e411b82f6 0x16e139805a843b 0xba2087c10f0921 0x106416842258846))) (q (q (w 0x96e07f85f8847f 0x12b20d4c4a90351 0x277c185425d8356 0xa9e18d87b684cb) (w 0x38a155c24d0969 0x1ff2071c1eb029e 0xb463ad876102ae 0xb760d386af09e9)) (q (w 0xb9e0c883ef0c61 0x1fe2174c8ff0519 0x19aa17fc2370ab6 0x19cc33486830bd6) (w 0x9c4388182866f 0x18c415a86e68307 0xad633a87490d9a 0x101a19cc1650b79)))) (q (q (q (w 0x1fc4df4343968a 0xd6e001810886ab 0xd6a1b2cb5308dd 0xd6e0788215079a) (w 0xe160f281811319 0x17da1c8c2370aa5 0x19ac1c9c67d036a 0x1bfa19bc337073f)) (q (w 0x2b450443918722 0x11640e48870874b 0xebe227837d0716 0xede383841b0e05) (w 0x19e21e0cb130f11 0x621e6c6d1011e 0xf8a01ac035004e 0x211c1b285d9111a))) (q (q (w 0x15621b2cb530f7e 0x2d0403143cf8836 0x1bbc20c86ec87a3 0x6be0d7822c87c3) (w 0x152a134cb4304d1 0x3be1a180ef01ee 0xd0e27488291679 0x20cc2da85b313f1)) (q (w 0x141436543e98b76 0x219c0e4898087d7 0x1c44337894508ca 0x3413b80110026) (w 0x24a4407401184f2 0x1de416d877084ef 0xfbe3a087810ea2 0x8d41fac79111d9)))))) (q (q (q (q (q (w 0x197c5c286f2880f 0x5b413c83f88813 0xe0a22bc6bf088b 0xdfc375438386c6) (w 0x2acc369445f8dda 0x119618d87ca88c3 0x11b636688630ce9 0x201a23ac5bd0005)) (q (w 0x1ada23fc5810fb6 0x20042b144838036 0x20fc01384828923 0x9c07e4483804e) (w 0xd1605f8344894f 0x2aa256c0270035 0x170431b40ab85e2 0x18ea178c73f0cf6))) (q (q (w 0x12c633f87430b82 0x6940dd83d11359 0x1da4585873a87a3 0xe3e1ca838f0e96) (w 0x243a25cc31b0611 0xb6c30844c7804e 0xb6c33d44c98c1e 0x1822265c6790ce6)) (q (w 0x16ec30386150992 0x18c5a088471732 0x7241c6813f008e 0x2c24182011266) (w 0x182a264c4c70012 0x18242fb85f3043a 0x2d044d644d18c0e 0xc26880630356)))) (q (q (q (w 0x5040a380631682 0x2400584830992 0x842264c01f098e 0x11c00184d1804e) (w 0x26b416a859a89af 0x12c410281c908b2 0x1e444708229015a 0xcf4297824b163a)) (q (w 0xf1c490816904c6 0x2a7c09f837d09ae 0x120c013814704fe 0x18c26380090016) (w 0x81626480470006 0x1e84490878f1359 0x92c064433d8716 0xcf40ee8a4d153a))) (q (q (w 0x11c102800b0012 0x2c24184c70992 0xa020c0410012 0x170431c4205808e) (w 0x250a19ec67d03fa 0x14544a140b7816e 0x1f8419e44b18d7a 0xd4004800b0906)) (q (w 0x18c3f284cd040a 0x10429f8539008e 0x1bbc258867c898f 0x18e439387670d36) (w 0x9fe1e3827e8963 0x18fc39980b70d65 0x8cc3b686a10d06 0x2d6421d40b78662))))) (q (q (q (q (w 0x8cc1e980b68467 0x26b43f081a70962 0x2c24180171386 0x133410280350012) (w 0x14e402380630fca 0xc2a00bc0410a7e 0x9fc37540b78aca 0x69e20e84230dde)) (q (w 0x3b4099815916b1 0x1e443d981950822 0x1040d687e10a5e 0x2a7c004800b0906) (w 0x11c0bb8063028e 0x9fc10284a7027e 0x1d4410e867c8267 0x5dc099875f0c72))) (q (q (w 0xd409f8047040a 0x18a099c27f0082 0x81407e804705d6 0x9c004800b0906) (w 0xb54040893e827f 0x1d4433e8639067a 0x81409f83290f02 0x4cc004800b0906)) (q (w 0x4ce13f8041006a 0x4fe19887930f39 0x18fc21180810b8d 0x51e3bb87570d06) (w 0x51c33c88270e99 0x4cc00b81a70846 0xd4004800b0906 0x129c02380630082)))) (q (q (q (w 0x131a004c3d3040a 0x4cc00480470f1e 0x2410284a68013 0x5e17b80aa8013) (w 0x251417a806d01e5 0x6ec0d140ab83ba 0x212099c14102c2 0x21651387c70872)) (q (w 0xde20acc41b1385 0xa9a0cac4ab0856 0x14e423541a788ce 0x207a102c56710be) (w 0xcc2119c42d0866 0x1fc3ce427f904a 0x446088875a85ef 0x6ba19ec31d0815))) (q (q (w 0x278c08c8161048a 0xba2208c027041e 0xf1c11e42e9865a 0x104622680270822) (w 0x9c1e38aef0b79 0x68c0a18774885b 0x1142ea4439883e 0x12600780488877)) (q (w 0x18ec10680f107e5 0x9c36b80491006 0x9c0f3867f0392 0x79e18d8a828093) (w 0x9c36b807f1195 0xc33f841d0c76 0x1d82106c6bb0f02 0x83433f863b01fe)))))))) (q (q (q (q (q (q (w 0x91c590420d8006 0x9c36b87010cba 0x11ae29f87db0ea6 0x1d82016c2470059) (w 0xf1c3c4878705d2 0x108c3bd8773080a 0xb4200846b0842 0x71c22583b50cfe)) (q (w 0x47c3a9863b1422 0xb635d8003041a 0xa3408fcadf0e85 0x260c06a8b050f12) (w 0x10843c8877b0aee 0x1d8403f88cb100e 0x1b5c078802d0cfe 0x8343a9863b004e))) (q (q (w 0x279435d80490006 0x108429f402d841a 0x283c3bd40498ef6 0x96c10e87810842) (w 0x1aec001863b0e86 0x3563a9867f0ec2 0x1d0c56f81510b4d 0x1f9c20e87810006)) (q (w 0x1d8406a86150206 0x19fc01686f10ea6 0x144038402d8d76 0xa8c23980a10146) (w 0x125426a895502a6 0x1e1c35782dd05d2 0x69458389570f12 0x1d4c35d87690d3a)))) (q (q (q (w 0x138429c8397084e 0xddc2bd87a70b02 0x98c01687090226 0x44c1bb85810a72) (w 0x1e2206ac02d0e12 0x1d4c06a834d14fa 0x546514878681ab 0x14e442287a712ba)) (q (w 0x3543bd80490842 0xb438481130d76 0x24f44e487888093 0x1aec02487730846) (w 0x1d4c01687090226 0x12417587808093 0xb438481130d76 0x44c17586ba8093))) (q (q (w 0x12206ac02d0e12 0x18ea024c63b023e 0x6ac56a40d581aa 0x1aec01687090c2a) (w 0xbb44ed887c82a7 0x28a43c38495092e 0x14dc3d3882306ee 0xb2408f88dd0a66)) (q (w 0x44c3b4872b058a 0x185401687090c76 0x1dcc06a87810092 0x177a0d5c6bb0846) (w 0xde2106c113065a 0x542151c7890bce 0x108c3b981ab041a 0xb4384863b0d76))))) (q (q (q (q (w 0x3543c080490c2a 0x546024863b02a6 0x1714038815b08f1 0x12542a3854509b2) (w 0x28c3c382ef00a2 0x47c51483770142 0x1da439582c50592 0x137c3d380230256)) (q (w 0x237429b88230a66 0x44c30a809f0ee6 0x12406a878102a2 0xb438486bb0c76) (w 0x1e1c1e982a28047 0x14dc4118023041a 0x185406a878111ba 0x1c2435d81130092))) (q (q (w 0xc3b0863b005a 0xb60df84108047 0x3c41e08b190ec1 0xffc28085a88093) (w 0xac01c83dd02be 0x12458880d10956 0x138c0c380430c2a 0x8843c8857710f2)) (q (w 0x8ec05884e71066 0x8c5c284cd0fca 0x19fc07887890cba 0x3ac33f402b8de2) (w 0xde42c087db0073 0x1e0416585e70093 0x1d8401181bf1516 0x17640ca405184b2)))) (q (q (q (w 0x11bc293851f1046 0x2f1430a40718442 0x197402480230596 0x1d8403882310476) (w 0x1572024c7610bce 0x83c03f8ac50b5a 0x8c33f8bbf0c76 0x1e0402880270dae)) (q (w 0x133401c40498092 0x8ec038c2210a4e 0x16f2024c0490cba 0x8c015826b02ea) (w 0xef44df402b804e 0x18ec0b2867f00fe 0x1b5c0118bbf0b7a 0x1284109802b004e))) (q (q (w 0x1c2015c04900a2 0xae0158709046e 0x98c29787910071 0x2be40d281bf0e12) (w 0xae01587890046 0x18ec3848bbf0cb9 0x8c07f810501f2 0x1bc405f87528073)) (q (w 0x197412586f08093 0x1d4c028c0b3017e 0x1c63b0803905b2 0x8c3968a8f0091) (w 0x1c43b0803905b2 0x1261168048813f 0x2b4038809f02e6 0x1c63b0803905b2)))))) (q (q (q (q (w 0x2b40b9817b0091 0x14454786f08093 0x1cb40248753017e 0xac37840498046) (w 0xe41fc815502da 0xef420d87810ec2 0x1c401187730716 0x594011402b8092)) (q (w 0x1b5c047855c80a3 0x1440d1812f0286 0x1d0c01580490046 0x1e1a028c7610072) (w 0x1e9c4ab844d0542 0x1e0436b84bd09d2 0x1dec1d984190286 0x1d0c01c8051071a))) (q (q (w 0x12403880230ec2 0x6ec011402b8056 0x7443bd40238056 0xac01187810832) (w 0x291a011c67f00e2 0x85c4e1402b8286 0x5ec1144039937e 0x1460a1811c8093)) (q (w 0x9c37c81db0c41 0x75a038c16d00a2 0x27e37e8325017e 0x50c050c1d10345) (w 0x1bec18e86fe8147 0x224404f40d1804e 0x1e403886dd01a2 0x254313866b00d2)))) (q (q (q (w 0x21c4051816f107e 0x7e438801f004e 0x19ac37e82d50559 0xf5c0a183b306fa) (w 0x8c00f81c90dba 0x1bec01386a700e2 0x28940b14069804e 0x1c60a180270346)) (q (w 0x1c40b9817f1115 0x1a9c034801f070e 0xe345ca401f804e 0x1a6013801f0d4e) (w 0x7c38284191195 0x1e404a862701f6 0x11441f81df10e2 0x1a9c3358069008e))) (q (q (w 0x2bac24b401f804e 0x1c1c514870b0646 0x3b427487a7003e 0x1e404a862701f6) (w 0x20fc0ef88710df6 0x1a9c02380450cd6 0x9c3008069004e 0x7e01386a70086)) (w 0x289a034c0b50c95 0x38c1b50202 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1425561),(3,1338782651207984607975840436797446),(4,16711606407),(8,133603750535278),(11,7859263322892843270280),(12,1491030),(13,105565397712943),(15,127005874454574),(16,133603213631623),(17,1982578),(19,1581239),(21,8523238035801190350995),(22,132504104689839),(25,136901748514955),(26,1523798),(27,8965964399369407094918),(28,33247858381874501278490646),(29,1099011914909302966),(31,1860069661379649562),(32,12550856839),(36,102816284025002),(37,122407096840672632358789126),(40,8523238035801391882410),(41,1135035756072149085),(43,12215058455),(44,940929339204261472491953954842),(45,2028471242300489109506482273075206),(46,131948845260890),(47,8117414157133615882380),(49,1425454),(52,7084252335878412132379),(55,6862891410292029530143),(56,37783101322549517166567441),(58,123314123386405015691821122),(59,534854175943384603354314457224),(61,2535585955985303265378411156332566),(62,1139547611231387825),(66,309519166034469777960820236320),(68,106114617417761),(69,12550643851),(73,1098999267974938720),(80,129204361707686),(82,7084234324780115484736),(83,5718905044048961339423),(84,139104395952315),(85,133605830910135),(87,111829881506892948957519927),(91,1932092624492707862),(96,12886179873),(97,864776896872423488),(99,8855279414832968810608),(103,1139544312159625399),(105,16980222109),(108,309519770017737215563647942678),(110,819738702447378463),(111,73449401725068867697614982),(113,2515266397298923009770605854867484),(115,102816619356307),(119,708157924237167049704187617306),(121,133603213631642),(122,105563586428961),(126,12886147105),(132,10201727009),(134,10470162465),(135,495449289687261213),(136,1035911484024758359),(138,3579078226246335963158),(141,1139547607473242289),(145,66528037625944),(146,623995229127724698075595538458),(147,247607957310063223078670909446),(148,4243246565901516333082),(150,8965959893568273334406),(152,1053948423999193194),(153,1085470326815842439),(155,465522895143708307142464802077541291606022),(156,1085474175442182190),(158,995355997298688032),(159,37782289463144990367801366),(162,131948845293658),(163,623991298642828192320917463072),(164,12765628834200420605963),(165,284753715345052498618726211606),(171,1053968764360220768),(172,508963387104264224),(173,563003285641371677),(174,4464621025927824416800),(179,106113610784814),(181,1022419930287661190),(184,1058449279075721355),(187,1094506666081501295),(190,1032515439619671655611281924127),(193,1117019713463271574),(194,8707709982337003806860),(196,15839617199),(197,309518258860462696725544697887),(198,1441187618846138397),(199,15571148995),(200,85772108308513),(201,1139547602372182063),(203,1080966727188471920),(204,29319808829440772280672285),(205,1288168044376326176),(206,1058449279075868826),(207,83569393803297),(208,710652543034858720026270597152),(211,9039449585005080797216),(212,73148646198845036336513074),(215,103366643761308),(216,1441187617638187025),(217,596758432052709468899396517920),(229,704545),(231,28723519595),(232,1925297),(234,1053942929326727198),(236,12618392664777339625542),(240,8633778846318163386395),(241,8965680630255510315037),(242,1139547611231649980),(243,106390084357094681826557981),(244,3947873480190300905498),(247,8855491103249727225886),(254,1080966172666748955),(255,4243246565351491977242),(257,1121528813870080175),(258,103670001262959567227592736),(266,12953297041),(268,623996740063539188497021026335),(269,36573585126071831024336928),(270,4058720595413574082585),(271,9298194897145512566875),(274,3800277004654618165270),(275,8892393559568301957152),(277,11806790008317904691232),(281,309519166071363266107903713312),(286,1035930730847666351),(287,563013732679901276),(289,102265051127866),(301,34155733482338971839356953),(302,19647258389713345988214801),(306,5131994359914411246737367526277142),(307,299610809352798466242626445341),(308,102265050619931),(315,86444911419900391755874335),(319,1589839392301080608),(320,14794739153262386675778),(323,138555110088899),(324,34759975017706602023346201),(325,272376128488520100194845712413),(326,12987070831177367224352),(330,37783211944481459865616416),(331,131957100691567),(338,819715611361017887),(339,4464634536726975143968),(341,139104597278907),(342,2332739577330310856679650824142879),(346,6863008534122401103904),(348,1134990677303369817),(349,7708172341677847766327454683594778),(350,1085493966584332463),(352,2515308503280075497729613917339700),(358,10552375365456609140758),(360,73148646198799955554730022),(361,121508048674971),(364,60475287265306),(365,111829881547431942942285874),(367,1139547611231772829),(368,3210102802481504583711),(369,1080947480969617497),(371,85772107784223),(373,62126769430560),(376,10552591536044666003482),(378,133605830836370),(379,86441553675610017862246425),(381,12654903332112488210463),(383,73446855664506345747865631),(384,128653061865561),(386,886398317425758371105326424087),(391,1932092074401251350),(394,12618437700773613142038),(399,86441553801713006451875865),(403,837753100084912186),(404,131951596798041),(405,16912195614),(407,1121515617918664857),(408,1441220604597854240),(409,702645111263797276),(410,842259452384034912),(411,5111761489374380108235957267071006),(412,1058472368484516015),(414,240188176272914189469111025689),(416,864776898751496253),(417,1292596318933803030),(418,12765556771658043711519),(425,60475220115478),(426,4058531411789873365017),(428,123616354697178088592392221),(429,12953296929),(430,10552357314777906937887),(431,2515266406971510306941989988876316),(434,386275075247667234890108600379),(435,33853944816845430664527938),(437,1540364119575298115),(438,12987016787981636993041),(440,702640713217318928),(442,29319808829438023770046493),(448,194620672491619),(449,1139544310683238557),(450,139104933011676),(452,12618090910408166268950),(453,16242229475),(454,16242262243),(455,24832262245),(456,475406757559489587491872391193),(457,1080943079768596510),(460,1032479775976032704315389599826),(461,16376553667),(462,106115489947808),(463,1080969473349263390),(464,139104395952285),(465,136355548889177),(466,1558361479949549659),(467,16980467887),(468,1974507),(471,111834013960417611940257874),(475,1080990367291924544),(476,7158178974346951868550),(477,102262702284858),(479,1135035764393869423),(481,128658296397910),(482,12618090910408166268998),(484,138546787590233),(486,1035927976699158551),(487,8486150854382591680561),(488,8892384612296524570656),(489,16980582641),(492,1053968769125048378),(495,1053968767111782428),(496,1080992565912526906),(497,7708172341677700124820318760296474),(500,8458391268877788209022059355234330),(501,837769589873172507),(502,128658296397914),(503,111834567619477442948628530),(505,247725469443809305),(506,157784281153568),(513,1090000315057922230),(515,1292568831142920221),(516,86447346525261846580297759),(517,29319845736440270149992480),(519,14647165200672710262850),(522,1135043453593067613),(523,1080990366889271354),(530,14352071353534306369582),(532,136351924822074),(534,9187564044323611082927),(535,626456299680560257235109888134),(536,7084207325725359611937),(538,1116958684795871261),(539,10469466139),(540,614073574335838122981802762347),(541,1116988924654305400),(545,12987016787981636984849),(546,129205704024239),(554,4058720595412903002138),(555,11806974655902626881568),(558,16644243545),(559,8634112156672665083962),(560,8634112154473641828406),(562,4464607515128875319328),(566,6715047236226615869466),(568,8855473063568490938479),(570,1035927981665894553),(571,284755528844466903997535723542),(573,139104396075057),(575,1589823998466973721),(578,58639839069354975732777094),(579,1080990369574109295),(580,1134992874514653275),(581,8670811988390866796691),(584,601709890642776143012215996550),(588,27506309415048039130251290),(593,132506923630737),(596,1053968769527701568),(598,12281446447),(599,136355885326525),(604,12618117935304398225478),(605,14351864145614343323654),(606,10551929453568162258970),(607,534848131166699065170480726152),(608,282280554242613596177530372114),(609,16175161519),(610,15089733908562725388294),(613,111834272426470836783169566),(614,3514655),(615,3547451),(616,16644497560),(617,128658296397854),(621,133605830647955),(626,2941038),(629,235299850911776),(632,309514329630174509497061736479),(633,133603750527158),(635,842259452384034902),(636,12765583798204147130397),(637,873801694353678470),(638,563010430923399200),(639,13355929156955920621615),(648,12765561280206010277919),(649,57128644878783260614418486),(654,3547447),(655,3383611),(657,27808651527885493341773846),(658,272376128488520100196657659935),(660,128655746220065),(661,4243246583495850123290),(662,15705358563),(668,3547457),(669,3187043),(671,3539054),(672,15975443353523980730400),(673,3187015),(674,14942313105852063088706),(676,105563586494497),(678,156547503123621811077211596800598703620128),(679,32040223946946570214768650),(680,103366643802266),(682,1032515441575152628214060523546),(683,132506923540685),(687,869298093920813089),(689,1058448728716075162),(690,3514711),(692,3383643),(693,1292583126337929242),(695,3514715),(698,124804368777350),(702,3247018815222586794006),(703,8855301932278463569979),(705,61816607172050968150277726847409750098),(707,96721223748140282277273632),(708,73449401725068868234485894),(710,1094496219781619895),(712,1099011913835569335),(713,4685689757393953241241532473016346),(715,111829918476953286232129607),(717,131948845154351),(722,100059920646177),(725,80273610948709),(730,11585073225236054728730),(731,1035927976698855456),(733,3416435),(734,1035927981665935530),(736,10551929459065653248025),(739,4058693556219932827670),(740,475423986966447242110038179871),(743,8523413642095958089750),(744,1080944184179867760),(746,1116972981198831736),(747,1053922586415644778),(750,6973261108767610896415),(752,16980517053),(758,3579060201952221806617),(759,238046415151126),(760,1441187618846146589),(762,1896143544348581975),(765,12550619187),(770,132505983885488),(774,12765709902292852555850),(784,13020553362),(818,15533198965825870381078),(834,15827824379233628250182),(839,8855274888140710928435),(850,4243021385370123419674),(853,3357676757270472687647),(856,11806781000567619321888),(858,128650310377568),(860,1085474175442182319),(862,1441187618846318624),(863,96722736412686121257410592),(880,522480786076221490),(910,1925346),(914,56221765722366878559764511),(966,869298093920878737),(967,131956831797359),(968,3383583),(969,2629919),(970,1253521),(972,1117019159009239136),(973,495431697165582368),(974,10551947470165694996502),(975,86447346525242053827764246),(976,132506923581627),(977,157784281055264),(979,3449209),(980,3088705),(983,837722313356206107),(986,284755528881373903497283764246),(988,106665581437103),(989,2892063),(990,194065950040086),(991,3383406),(992,3088695),(993,1396163716932059167),(994,66528239009880),(995,495449291499372576),(996,495449291499438112),(997,495449291230937120),(999,1080943081916342302),(1001,517972787932479526),(1002,16175161531),(1003,3394610782210772688922),(1005,3547423),(1009,1080949679992873053),(1010,3506286),(1011,495445990749503519),(1012,130304745889946),(1013,86441553801713007995387935),(1014,708131022280062442320593084447),(1016,1058439924568932382),(1017,886420383052296136777274245190),(1018,15906332826),(1022,495453140528414758),(1024,8965991420966902775942),(1027,1288082823433150489),(1028,16980541611),(1032,391843407506702367),(1034,12549775387),(1035,1139547611231568050),(1036,139104396075234),(1038,2398346971950310744086),(1041,3514721),(1043,37782289463144991374442527),(1044,3449143),(1048,132504104599712),(1049,3416379),(1052,80273610948698),(1053,707150362641645626),(1054,1134987379708313724),(1056,80273610948704),(1057,100061598179351),(1058,3440750),(1059,3407982),(1060,139102986444960),(1061,1040432131049119914),(1064,3383607),(1068,3449175),(1070,26599578080272879938953242),(1071,3383639),(1073,3209981194294905790490),(1075,819735405792378934),(1076,103366643761299),(1080,1040432131183337622),(1081,136345415245854),(1082,136351656386614),(1083,2892119),(1084,3416445),(1085,14315123807345938333762),(1087,1139516821147631770),(1089,29319845722916825407553568),(1090,129758144192687),(1091,1139547611097555175),(1094,3416411),(1095,2842967),(1098,1139547611231748312),(1099,1121524407836917846),(1101,139104395731104),(1102,131957099716638),(1103,127558852468911),(1104,1035891143059628115),(1107,206716307021912),(1110,15503745190),(1111,130303940485286),(1112,1085494516071661743),(1114,292760366205886486),(1115,102816082608267),(1117,1053905541636317214),(1122,131957099716711),(1123,1035913683047768091),(1124,2809966),(1125,60475287265302),(1126,133605831155925),(1127,3481969),(1128,131957100232815),(1130,128654538301536),(1131,16912711773),(1132,1925309),(1133,16980467899),(1134,1441187618040840209),(1135,495443791457812511),(1136,3383667),(1138,5050894460773731803735194545209366),(1152,1139543212648317098),(1159,12886081569),(1161,132506990731465),(1162,1121529914053189863),(1163,16980517039),(1164,4612181467718820167712),(1165,206724628684888),(1168,1080959577744744497),(1170,170435509936150),(1171,14020088508102268911676),(1173,3449191),(1174,1693419988130127897),(1175,102815746965555),(1177,1094477526070509718),(1178,1094477526070542490),(1179,1441255788969852960),(1181,133605831188693),(1182,4612181467718820233248),(1185,10551929440923711389721),(1187,27808651491856696322809878),(1190,495446542653210650),(1191,4612181467718820184138),(1193,1292566082363932698),(1194,1441220604597633053),(1195,136905372786864),(1199,29319698112917294823981078),(1200,10551803340134145040406),(1202,12765709902292852490266),(1203,29319845736440270149648410),(1205,16175169711),(1207,60476830924822),(1208,133606435250346),(1210,2029367045683685834774),(1211,16309379303),(1220,544997684701618264),(1221,1121530463808970968),(1225,8966135548799832473746),(1226,132506990280809),(1227,8929066404873044705419),(1228,136905372827879),(1229,62679277158430),(1230,102816283967515),(1231,86441553801710807428620317),(1232,284361177878842018727354259843162006341577589333229634),(1233,16980541660),(1234,1012721393541574235948188950538),(1236,134156727894228),(1238,60477501997088),(1241,1032515441575152628765896966170),(1242,10551947485558790660121),(1243,4612194985665601699900),(1244,1139540462862344379),(1246,1040455770951762054),(1247,495413553277386774),(1249,60477502095392),(1250,56221765722369079529177119),(1252,16980517009),(1255,16175161520),(1257,34758794277436860271902742),(1258,12618009843415447429145),(1260,16175169681),(1265,106115422879904),(1267,11677851751),(1274,1139544860371943580),(1276,111829918476942290041921591),(1277,1139532215182966941),(1278,133606769811486),(1286,1396179110363324454),(1289,1540294300922478614),(1292,3579082729848245288992),(1294,297140974714950986839901093940),(1295,29319845686869884500394006),(1296,9335174031210683621558),(1300,16712081639),(1301,15772434619),(1304,11677851755),(1306,27808651527870649867649046),(1307,13282196222757367775281),(1308,1878064273109434418),(1310,136904701657289),(1313,1089974476467519658),(1314,522480786076352594),(1315,842273746773524627),(1316,139103993299101),(1318,1094503914685292727),(1319,616566985867709920896671506464),(1321,1094477525197996179),(1322,103375185313602399407587400),(1324,1094478076094898330),(1327,139104597450940),(1328,103911231332384),(1329,1139547611231699156),(1330,136905372786914),(1331,921139219441970303187357958226),(1333,4058720595963329904665),(1334,1187886),(1337,12617969311018801094687),(1338,1288077325875019807),(1341,10201538649),(1344,517249969341432039186687935647780430217282),(1346,1121529913046376658),(1351,873801694353686703),(1352,846779546095443998),(1353,1139543759182545066),(1354,1139547061408858300),(1357,1135043461848514738),(1358,12550815898),(1361,139103993348283),(1362,837755298839748666),(1363,41210936098294595000270728518506381343),(1365,138548934877277),(1368,1139547611231781052),(1370,129207784399023),(1372,132506923581615),(1373,15906234534),(1379,1139544862318485692),(1380,16175169585),(1383,138544975421470),(1384,29319845736440266794197021),(1387,106115422830746),(1389,1053925882802675799),(1392,129208119345182),(1393,12987052816778924843040),(1395,108203104102101054196080678),(1396,1116946039942357079),(1399,16174678187),(1400,16174784687),(1401,134156727894237),(1404,16980517040),(1405,85772310077578),(1408,16174669995),(1411,139104396075184),(1412,9298276039463032807607),(1413,13651113095330339184727),(1414,1139547061408899260),(1418,9150404784419448447030),(1421,102816284008587),(1423,1094478076094898346),(1426,153824247165813226898073070772647151149090),(1434,601692660903849129569289732122),(1435,601695987405275505502815215642),(1437,127001244287006),(1438,1396179110363324438),(1439,103366643802259),(1440,128658296397871),(1443,1950117466483327023),(1445,16980517057),(1446,76473450376141908490027165),(1447,55011733120625824411942943),(1452,102264782405655),(1456,1396163716931960863),(1457,11806425149670160719904),(1464,52782397054999),(1471,292766963275653146),(1475,130307631538351),(1478,6604326221794318213146),(1481,127008761045127),(1482,127008761110703),(1487,495445988937555997),(1493,1040455770951762067),(1503,106114617417881),(1506,869298093920854161),(1507,309514329630138465305336471574),(1511,495428396751511581),(1520,9298239962829606625341),(1522,1080949679992332315),(1524,563010430923178013),(1530,16980517099)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076535 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27e1a4834b10f5 0x8a051c19f0c61 0x218c33740d182fa 0x154411480ad0392) (w 0x9c36380f102c2 0x9c00c826b0f72 0x199a06ac1b70492 0x8c5a785b7044a)) (q (w 0x15c07881550032 0xe341d6802700c6 0x202424d839d02d2 0x7240bc8a950412) (w 0x9c1248a9310fe 0x29ac33a40fb81aa 0x6402b89bf0c3a 0x234407d80ad004e))) (q (q (w 0x3c40b480d51696 0x8244dc8347073a 0x9c5498179152a 0x11f410740fb8492) (w 0x83a080c0271012 0x924013826b0236 0x35606a80028227 0x2b5c10782d303c9)) (q (w 0x35408082290226 0x356013824901f6 0x3ee333821d0d95 0x62080c0ff0ccd) (w 0x1f4011411394ea 0x46e0c7872080fb 0x8a05bc2cf016d 0x2c432f411d902e)))) (q (q (q (w 0xec011411f8d02 0x4d409d81268077 0x7241228228824f 0x1b6427488290f86) (w 0xb43c1412b804e 0x4ac0b6877d039e 0x1a0426680270032 0x1c2c49b88688257)) (q (w 0x1f9420d8783037e 0x3ac3c884cd0a5e 0x1d8a09ac1a3034a 0x231209dc65f01f2) (w 0x60422589c3110a 0x8c4013870b02f6 0xe5c09a814d10d2 0x97c38541358016))) (q (q (w 0x12f43c8812b0a5e 0x4d43ba88710db2 0x4ec0358065015a 0x21a411887450d02) (w 0x3b43404065818a 0x4bc49781f88257 0x207441481a50346 0x175434084e900ca)) (q (w 0x1b6402280470256 0x4ae122870b0462 0x122c0d284390ef9 0x1a04032881d1196) (w 0x4ac02280470baa 0x8b411882450e16 0x4d6023843a8257 0x1d12095c12b00ca))))) (q (q (q (q (w 0x1a0409d812b011e 0x8bc0ed86d90496 0x19609a806510d2 0x192095ca530045) (w 0xe4c0f7413582c2 0x2cdc526413b8cd6 0x1b7404786c303ba 0x2cc37d81e3137e)) (q (w 0xd3c145414d86a2 0x192c33580c10dfa 0x28a438541518df6 0x1bf436181990636) (w 0x12a42108707003e 0x19ac38281510832 0x54637f86fb0c96 0x1bf20a9c16512e1))) (q (q (w 0xeda0afc64b0332 0x189c00181530752 0x1bec361815f063a 0x81c31341538dfe) (w 0x57e18d831d0e16 0x1bf40618ad10df6 0x54e37f864b02a6 0x54c37f80c30f91)) (q (w 0x57c0a880c10cd6 0x1b720afc6ff0df6 0x5342e3870d11b6 0x192c0a881530dfa) (w 0x57c361808f0182 0xaea0a6c66b0df6 0x82a0a9c88d10f2 0x12cc0bf8a8f0006)))) (q (q (q (w 0x57e06a8279049a 0x642051c0a30c4d 0x2364201416386b6 0xd4055801882df) (w 0x63e231802282fb 0x8a0cac3870045 0x113c1c641ab9002 0x75e22d8022836b)) (q (w 0x8a0edc47d0045 0x77401141e38902 0x77e0ef802283bb 0x8a0f7c44f0715) (w 0x24ec01141f99266 0x85e4d48022841b 0x265a112c8cd0045 0x2c24011422f889e))) (q (q (w 0x96654d80228493 0x8a145c44f1619 0x2ac401142a1963e 0xa1e14380228547) (w 0x8a15dc44f1529 0x264c01142c58b22 0xb4e59a80228593 0x8a16eca4d0045)) (q (w 0xbd401141e583ca 0xbb64d9802285d3 0x8a177ca210045 0x27f401142f5922a) (w 0x5de0bb80228647 0x8a192c44f1485 0x113c1b5432d92ee 0xe1e26d802286d7)))))) (q (q (q (q (q (w 0x8a06fc0df0045 0xb7c011438b8b12 0x33e067802285bf 0x8a1c6c4f30045) (w 0x24d401143938b1a 0xef653180228753 0x8a1cdc39b0045 0x296401143c1912a)) (q (w 0xffe579802287bb 0x8a0d4c44f0351 0x4b401144018aaa 0x3ce0798022825b) (w 0xb4201bc0370045 0x49401142d1889e 0x860108022824b 0x8a201c44f1525))) (q (q (w 0x113c1f74405950a 0xe161c2802287df 0x8a008c0110045 0xe0c01142ff85fe) (w 0xe3e227838e8707 0x8a208c4910045 0x53401140ab8156 0x5be227816e829b)) (q (w 0x1bba011c17d0045 0x10d43b1417d8afe 0x8ec1f18220886b 0x1d22110c0b506a2) (w 0x21dc1e2435195d2 0xf8e1a7831b15c6 0x3820a2c1450e9d 0x1b5202fc05f0196)))) (q (q (q (w 0x2c92065c6d30832 0x74c0d440e1858e 0x90c3e441a98d86 0x3e433d44398dce) (w 0x584201443b8cb2 0x116e4648388889f 0x12ec05ec0bd01d5 0x1f2c3e48299013e)) (q (w 0x133422d8087011a 0x40436644638fca 0x3e436641018c46 0x40c333446b8cce) (w 0x2f14001446f8d9a 0x17f42d286c304aa 0x404235864708de 0x22423586468203))) (q (q (w 0x11ae0e4818e8113 0x1b420cec24b0339 0x106c3518ab5032a 0x11be36a841d0196) (w 0x12da239c1951569 0x42c32944798bc2 0x1bfc46a89fb135a 0x5cc48089130c16)) (q (w 0x6940e281c30376 0xd62085c7190896 0x185c03a82610362 0x1dac34f865f0e16) (w 0x1f24297831b0e5e 0x1c120d8c0f50f7e 0x6c4210877d044e 0xa3c4fd82af01ea))))) (q (q (q (q (w 0x5cc48980631202 0x6940e281c30376 0x78c233844b0032 0x3d608581db068e) (w 0x6ec0c280d70aa1 0xa141c689bd06d2 0x12bc0f180f5001a 0xaea006c1db08f2)) (q (w 0x272448740d7849a 0xa2a07ac0f11136 0x62085c3d304ae 0x1efc2bb86ff15c6) (w 0x95c20984b7068e 0x245c0318b4101ea 0xf4457c418583e2 0x185a0c2c0f5030a))) (q (q (w 0x14fc29c89d911ba 0x18c5a081850e16 0x104c1e980f5122e 0x89e4898b4c830b) (w 0x12cc0f882790019 0x89c20982570216 0x95c0858383030a 0x365a58bf50826)) (q (w 0x1b9c1dd81990cd1 0x7c400c86490dca 0x26b40d886fe8217 0x1bcc1dd8438830b) (w 0x119421a865e844f 0x28c44d642bb8f8e 0x1b721acc1a50376 0xa2c06b82311386)))) (q (q (q (w 0x2d2c07a83d30826 0x9345a0813881af 0x4e637587211546 0x6ec55c823d07b1) (w 0x35c09c842300c6 0x18a06bc1ef03e2 0x4e6209842312d6 0x147c2978ac904c1)) (q (w 0x195c38182350b6a 0x3d42098139118e 0x4e606b8b4b001a 0x14fc29c80f50be1) (w 0x6a2130c0d70272 0x8c448084b308ce 0x2d40ff812902aa 0x104c0f882610dfa))) (q (q (w 0x4e406b81ef1696 0x29841e9828a816b 0x3d409c80b50c96 0x1bf205acb4b001a) (w 0x104c4cc406980d2 0x124c3d4825e81af 0x35c2f0828a8253 0x4a408f40b5816a)) (q (w 0x47e2f082a281af 0x6840a881e905e1 0x18c0d280f50006 0x642ab8b4b0376) (w 0xbf41b480b50546 0x2be40bd84b70966 0x4e60f8800d0826 0xed409c80d700d1))))))) (q (q (q (q (q (q (w 0xa8c5a580f5088e 0x2be40bd800d016a 0x5ec0d940698826 0x104c05484b70de6) (w 0xd644ca40a981ea 0x35e37986ed0252 0xed451881290ef9 0x1ae40d284470f36)) (q (w 0xbf41b482850c0a 0x104c06b824d0966 0x1a4054800d01ea 0x78c2f08ac681af) (w 0x2a406b855706d2 0x2a603480b5001a 0x1c1400c8a310361 0x7141b482af0aae))) (q (q (w 0x12cc22582fd034a 0x30c12684b70d72 0x2a437c86dd0dfe 0x2d2c006841303e2) (w 0x2d4209811f00d2 0x119c2f08a5e80d3 0xa9c3be406980d2 0x640c288d51462)) (q (w 0x7140dd834703e2 0xabc2ab844b034a 0xa8c23382fd06d2 0x1a411884b70966) (w 0x3d40068b4b016a 0x1e5448740698826 0xf0205ac0fd0153 0xc6c09140c38796)))) (q (q (q (w 0x18c20e835281af 0x1d7c12a80bf0abe 0x3d407e87490dce 0x107405f894c823f) (w 0x18bc31c862505aa 0x35402b811f01fe 0x9542af80630396 0xb9c07a80fd004e)) (q (w 0x74c372411f868e 0x59a091c96f08b6 0x4a6078867d083a 0x48c59e831d0dcd) (w 0x3d4094853f0a3a 0x9c06a81010106 0x3f408f81cb0c3a 0x4060c8867481eb))) (q (q (w 0x10fa07ac11f01ea 0x2d8c0d68535119e 0x119c235411f883a 0x4a616a8a548247) (w 0x46a09cc1650369 0x191a08dc28307aa 0x2a941a78aab07d2 0x546423852b068e)) (q (w 0x1b8200dc01b003d 0x10644db416785aa 0x64618d815c830b 0x6863ce80bf0ad5) (w 0x1f920d4c6b50eb5 0x3b433d41b1861e 0x7161e4878a8367 0x1d440f1c41b0e99))))) (q (q (q (q (w 0x7fe3cf870a83d3 0x7da130c2fb0615 0x5d41ce4127824e 0x62141c1b70346) (w 0x19d4141812f16c2 0x9c36688451052 0xa0e3ae875f0832 0xa0e14181bf1061)) (q (w 0x26fc41480bb024d 0x107c373884512de 0x1d6438b875b047a 0x18c403f89570d9a) (w 0x9c366875d0412 0x6fc14180f10cea 0x9c03486cc80ff 0x6427387ea80d3))) (q (q (w 0x1d2446b836502a6 0x2efc329823b0162 0x1d9401686e7041e 0x19d4366875d00d2) (w 0x9c03f828301e2 0x3c4089867480d3 0x1d7c0e784cd0506 0x1d7401386cd00d2)) (q (w 0x1fe02380de80d3 0x2582058c4191385 0x3dc047818d0f26 0xc2c167811c81ef) (w 0x1f944b785650392 0x6b45a341138106 0x104c27f875f0b46 0x9c44f86ff00c6)))) (q (q (q (w 0x18c41be81130d9a 0xbe41978739077a 0x76c38c849f0622 0xa8c15f83fb0eba) (w 0x47c031412783ca 0x1bfc2a488af046a 0xfec3738027040e 0x2dc44b7411f8ca6)) (q (w 0x4740e4811f0d9a 0x1ce410682f30756 0x1d7c03e89fb051e 0x49c1da83c70796) (w 0xa8c15f86e70e32 0xf4c3af411f83ca 0x47e3ae811f0832 0x266a093c52d0075))) (q (q (w 0x54e0318a310846 0x636334866f0f71 0xb820e7c24b1521 0x8f6387827304de) (w 0x19343148bbf0005 0x41407c80ff0dee 0x98a11ec717047a 0x9c41a2428388f6)) (q (w 0x8f4336428584e6 0x9cc138860c847b 0x6fc13186f68517 0x125c1da844d034a) (w 0x159c42f85390b96 0x9cc137831b0612 0xa16142866c851f 0x12e2151c1050cd9)))))) (q (q (q (q (q (w 0xa12153c27304de 0xc22157c7e50ade 0x28c4139826f1192 0x223c15342bf8e46) (w 0x1ccc38b82e18516 0xafc151828e85e7 0x9c37b87170636 0x1cbc387823d0d8a)) (q (w 0x65440c428f9452 0x1cbc387828f05e6 0x18a2147c7131452 0x1b1418e82a3840e) (w 0x89410b42bf847a 0x89615786de842f 0x1cbc42c82bf026d 0x1c5c14582e10ada))) (q (q (w 0x9f413789170e66 0x14000868d0e36 0xabe387871304f6 0xb8615382bf0e5d) (w 0x1c5c3f28565026e 0x1c3c15786a90846 0x1a3438d827d04de 0x1c4c13d80050002)) (q (w 0xaaa000c28f0e3e 0x76c15f840b068e 0x1c3c389827304e2 0x9c37b866d020a) (w 0x1638b823d0d8a 0x1ccc1a6833d0545 0x1c5c3368105000a 0x1bdc13982710e1e)))) (q (q (q (w 0x8f43628713004e 0x1c3c18d8498800b 0x1cbc07980ad0e2e 0x9cc138826f000a) (w 0x894389823d0d8a 0x6545ca40058e26 0x106438f86a90e46 0x8f4362841b083a)) (q (w 0x600280010e4e 0x9cc13a8a39108d 0xa8c39740058002 0x1c3c18482a7063a) (w 0x8f4362827304de 0x1c3c170836a826f 0x89600087170e26 0x1c4c14286bf0dbd))) (q (q (w 0x1bdc336810504da 0x8f43628717004e 0x159c2b08539111a 0x1aa420f8723044a) (w 0x1c3a112c71f0846 0x9ee139826f0362 0x21140e4892b0fe5 0x1b1413a826f000a)) (q (w 0x1e413d4005847a 0x16112871f000a 0x41413982710d55 0x1b1401386f70cda) (w 0x1b7c3898717047a 0x96c4438726844b 0x19b438b80030c52 0x121213dc187000a))))) (q (q (q (q (w 0x126412780ad02e2 0x1cbc1f1831b0c9a 0x9b4138826f04f6 0x1bdc336810504e6) (w 0x1043898717004e 0x894387823d0d8a 0x223c09b41718002 0x1c4c0b887330516)) (q (w 0x9bc0d841718e2e 0x81c39741b184e6 0x2042b28629054e 0x1c5c38781b10fca) (w 0x28c411e86c50cda 0x5c60c381710e46 0x4da0d8c1b51729 0x72422c85bf0aca))) (q (q (w 0x1c5c000827304ea 0x17bc2b381368003 0x414000887100f2 0x1c5c01386f70cda) (w 0x5c4354823d0d8a 0xd5433a4001800a 0xfd407440058c62 0x3140b582e8826f)) (q (w 0x3aa010c02103ba 0x65c377416b8f46 0x68c0d2816a82e3 0x50c0c3801f02da) (w 0x2efc1f9862e803f 0x74c4e980bf086e 0x8f60b283f8844b 0x254c166424f832a)))) (q (q (q (w 0x3a2136c213086e 0x106c038426f92a6 0x1d943af875b0dce 0x1c637f86750c16) (w 0xcda138c41b0f09 0xe7c4d642738f9e 0x72408e42758cd6 0x87610e868284f7)) (q (w 0x21e4252427d877e 0xd2c1a482c0850b 0x41c2f8428b8002 0x1dfc17a8776820f) (w 0xa3e0c38a310846 0x1d42151c2570965 0xfb420d83390376 0x92c1c542a78e9a))) (q (q (w 0x25941ed82f08557 0x15a42c087db015a 0x17bc33442af8aee 0xe9416242bf96b2) (w 0x8dc23382bf07ba 0x160425584a50462 0x15e443c85770ad2 0xb0415780f28583)) (q (w 0xd34013801b033e 0x3cc19882be81e7 0x14e4013801b033e 0x3ce2bb87bf0b02) (w 0x8fc43c83951501 0x10641fe82c3108e 0x117414e8a290652 0xddc1bc830114f6)))))))) (q (q (q (q (q (q (q (w 0x9c00d819f01e6 0x189a079c001069a 0x44418e841f09fa 0xc040558023064e) (w 0xb4a011c0270a5a 0xb7454e8231015a 0x14e4198832703ba 0xb8a0cfc34d0a7e)) (q (w 0x108c20d80630986 0x446088873c855f 0xabc0cf80a50df5 0x8e01380230222) (w 0xc92052c4c3076d 0x1e12157c24b02d2 0x1e44297865b12aa 0x2b8a075c67d01d6))) (q (q (w 0xe2c37742bf8f76 0x4c0058231046e 0x10ba160c0270e0e 0x3c009800b018a) (w 0x19f4490816a818b 0x1c1c0828b7e858b 0xb4e3af867d004e 0x2f82170c105104d)) (q (w 0x9c38387850582 0xe1c0bb85248583 0xf402f80db068e 0x1d4400782c5022e) (w 0x19f40138707020a 0xe2c37780730ebe 0x4c16982310016 0xa8c1a381a6801f)))) (q (q (q (w 0xa5c3f3405f896e 0x3c438805f081a 0x4140ef87510e82 0x1d7c33e80270e0e) (w 0x1bbc1608783012a 0xb4c118800b0716 0xa005c013040e 0xb4c005817d032e)) (q (w 0x20408a400b804e 0x18e43af87410652 0x2c33e87510cb6 0x125c14d828a801f) (w 0x1d9c3c1892d0bda 0xa341bb84e90f4e 0x1d042e087910aee 0x1bbc35e8385020a))) (q (q (w 0xa341a38785018a 0x1e44297857706ee 0x3c3a083290b82 0x1c1c082800b0c72) (w 0x1d7c33e8751004e 0xd341c287848017 0x1302007c751068e 0x7ac0a782cf0a46)) (q (w 0x72412f8263023a 0x8245b088630e0e 0x20a404787670d36 0x12f43c8852f09d2) (w 0x26fc15889a080bf 0xc4c02f878512ca 0xddc50f83290632 0x223443c8577001e))))) (q (q (q (q (w 0x1d9c25e84e70f22 0x1d04047875f0ea2 0x18e2007c001091e 0x41407f87070412) (w 0x1b543af804f001e 0xa2a027c67d0016 0x12541bb828d03da 0x1e4414c87a70aee)) (q (w 0x21744af886309d2 0x123202fc08f097a 0x63c01282fd13f6 0x36c035806d009a) (w 0x184c0e0803d01ca 0x464128805f0206 0x1cc3c187670026 0x13c1d181990cb6))) (q (q (w 0x2c36a87510ebe 0x17a009c67d0e82 0x1b543b38707020a 0x3fc02f40258f06) (w 0xe8c01280130c72 0x1d9c3a0804f0f06 0x1b543af867d0ea2 0xa7c14540138016)) (q (w 0x125c1bb828d03da 0x1e443d38577092a 0x3a44af897509d2 0x13600084c4807b) (w 0xd7a027c0011349 0x4207406b8002 0x1ce000828080db 0x12ea062c0010a89)))) (q (q (q (w 0x454040db8002 0x3a60008a1c81cb 0xd9a08bc0010a99 0x402541198002) (w 0x1d600080748097 0x1a070c00101c1 0x404f40078002 0x60008462813f)) (q (w 0x27d4106839302bd 0x53e12681e503b6 0x35438381790b0d 0x5dc3e4417d8e52) (w 0x53c1b1817d077a 0xd1c1bb85810a72 0x76c12684b303ca 0x5dc515414f8f0a))) (q (q (w 0x5f60a7893d11a2 0x15420d3c4f10e81 0x69c44e41c1848e 0x65c23986d5029e) (w 0x65e0a7893d02fa 0x5420880ad0025 0x24f414b80470e52 0x5f40a78197008a)) (q (w 0x8601083a8829f 0x3ae33e8be501d5 0x48e3e2812312dd 0xd20bec2130069) (w 0x9c00d419789ee 0x40617381008037 0x2f3a0d3c2e70b91 0x9a407740f981f2)))))) (q (q (q (q (q (w 0x227404780ca81df 0x83620c865883d7 0x1d92123c4e515cd 0x416013870d020a) (w 0xa0637a81dd0305 0xa0404b8a61006d 0x9c38686f51462 0xdc0b08050806f)) (q (w 0x7743bf80270422 0xde37a82490a5a 0x8c415083f10895 0x26b44e18785034a) (w 0x108c013870d05d6 0xdc12481950eee 0x2b409240518dea 0x158c01080978462))) (q (q (w 0x144031816d0452 0xdc37a81dd004e 0x20408a8660806f 0x81c31f82b90556) (w 0x1d5c1098735006e 0x1a0c3b280410e8e 0xdc0828682806f 0x1f942668806806f)) (q (w 0x125422881f480a3 0x2740218108820b 0x19f40e389ce824b 0x27407e81090cf6) (w 0x494031841d1462 0x654164409d81fe 0xd3416a87d681ff 0x49634786d48213)))) (q (q (q (w 0x71e1a384b70655 0x8460b9817b0459 0x5540d1812f03e5 0x74c28d85270446) (w 0x12cc0bd884a83e7 0x8b60a18abb1012 0x18a124c0ad1539 0x6dc48741ad835a)) (q (w 0x3c413582818372 0x1be03786688517 0x4bc03784370d49 0x278c12881750346) (w 0x9c04480f10462 0x1d72037c0030502 0x85430840898876 0x14a433d80890206))) (q (q (w 0x354278877e8113 0x1b4c39f874f0112 0x1df2081c67b004e 0x9540f284b51236) (w 0x15dc1bb834700a6 0x1fac27487910f4e 0x45432c81030dda 0x1b4c39f808f0112)) (q (w 0x7963a7867b004e 0x2f1c273842b0509 0x94604787eb0b8e 0xa0618d82090ef9) (w 0x40a0f2c73f03ca 0x14a081c73f0502 0x148c273834707d2 0x40c37687eb017e))))) (q (q (q (q (w 0x2243a781e505aa 0x9c369873f011e 0x74c40841038cf6 0xa065e2861083cb) (w 0x1bb43ed82f70cf5 0x4c4146802d0b02 0x18dc3a78089084e 0xb601386d30206)) (q (w 0x1bb432c80ad0381 0x19ec17b89b5097a 0x22414685810fb6 0x40c31b80270da6) (w 0xa020e0c73f0e9e 0x19644af82550596 0x1d3c0448199017e 0x1b4c08186370106))) (q (q (w 0x354376867b004e 0xb43bc81c10efe 0xb608183010e7e 0xa342c087db0365) (w 0x19ec3a7825b0262 0x22439f83010106 0x40c31b80270da6 0x26fa044c02d00c6)) (q (w 0x205419340b98172 0x4c629281670a56 0x1874098841d14d9 0xdbc16585f30c5e) (w 0x4c6318862d06e6 0xf941be871d0601 0xb5419f87c708a6 0x23842b4862d0c5e)))) (q (q (q (w 0x59e31883790aee 0x76c098834701ea 0x28a07ac46708ba 0x10f20d9c0f11092) (w 0x16c41bf8441146e 0x10641fd87bf148a 0x95c2cc8adb096e 0xd2c30d80c51492)) (q (w 0x18bc16a8167069e 0xc64189863314f6 0x76c098862d0c62 0x3d40d9846708ba) (w 0x117207ac6310572 0xae407a832907a6 0x144430e40f58c62 0x12ca098c62d05aa))) (q (q (w 0x4c4193824d0fd2 0x14ac3f280ad0ade 0x18bc07a86310572 0x10cc1bc41318c5a) (w 0x14e42bb832904c6 0x14442b8856907a6 0x117431882b90c3a 0x59e31380a30c5e)) (q (w 0x9c0b180571469 0x18bc3188167017e 0x8b410541b38c3a 0x107420d80630222) (w 0xf4c193832901aa 0x18c415c81310366 0x18bc16a845d01ea 0x3d44d183470c5a))))))) (q (q (q (q (q (q (w 0x1872098c6310572 0x3d44d183470a4a 0x18b431286310572 0x94c03e826a8383) (w 0xa8203ec0f10146 0x934259815f02f2 0x2aec259415f87fe 0x474118817703f6)) (q (w 0xb3c181813707a6 0x18b430e8167017e 0x57c0e08625068e 0x4c41ff862f00fa) (w 0x3d431882b91346 0x476013862708ba 0x2fc167827b12e9 0xd1c30e80570366))) (q (q (w 0x268c0af81c10c4a 0xae407a813100fa 0x188c317845d0c62 0x13c30e407d823a) (w 0x1d4017862d0c3e 0x9c05189190562 0x14ac16a894f0c66 0x13343178631069a)) (q (w 0xbe316807d0fca 0x2fc4b785fb064d 0xbc311861d00ae 0x18c41a6852b015a) (w 0xbe317862d00fa 0x144411b856f09d5 0xce01983b8809f 0x187431780a71539)))) (q (q (q (w 0x2401980270146 0x189c02783270c56 0xd3422e80270146 0x18b416a807d0c62) (w 0x2b6a053c61d0c5e 0x82c15787b91462 0x148c193862d0c56 0xb5451a80b30c36)) (q (w 0x1f4318834d0c5a 0x187431780a700ae 0x58c051402f805e 0xbe318802f014f) (w 0x189c0cf80f30045 0x18bc30e80dd004e 0x2ce017807d0c62 0x107406ec24f00c5))) (q (q (w 0x293c079832901eb 0xd3401380230c4e 0xbc03e86310c5e 0x46208ec0b308ba) (w 0x21e407283db0856 0x251c5e384e70562 0x18cc30e80570fd6 0xd3431683190626)) (q (w 0x18c453d811d0c46 0x2cc017807d0c5e 0x8c0ca80f281cb 0x394193820b0156) (w 0xbc317807d0c62 0xca417a81108047 0x1074211830100fb 0x8c3dc80631462))))) (q (q (q (q (w 0x394193845d0c56 0x29c318802f0166 0x29c31840238c62 0x1c4427d8034805f) (w 0x65c045842e814f 0x2ce38880350032 0x240598b9f0665 0xc7439b80190ce2)) (q (w 0x39615c845d0046 0x2a740cb8be90665 0x1bec38880350066 0x3940048019004e) (w 0x8c18e845d0032 0x8c18f867481cb 0x1ce43f284cd0e92 0x9242e0411181ca))) (q (q (w 0x1b9c00486750066 0x11743f284cd0222 0x1bfc39c87190046 0x1208cc0e5004e) (w 0x25bc37381c90492 0x46436680830222 0x1607287390046 0x3f4041c35b0201)) (q (w 0x57a002c00501cb 0xd4080c38503b6 0x1004298825e8223 0x2415583330482) (w 0x9c37d87110396 0x640ee8a9d015a 0x117408882b9006a 0x446011831d0e6e)))) (q (q (q (w 0x19d208cc11f0a59 0x1ce43f284cd14ea 0x4641ff411d8d9a 0xe140ed82df04ae) (w 0x93405380628233 0x6400480350326 0x7bc38e83c2814f 0x2c6c0648afb0056)) (q (w 0x4c601a8a9d0032 0xca444b84a30c0d 0x1074211825d0e7e 0x90409880631462) (w 0x2a7405681970666 0x19c405382b90066 0x1c4401386fb0012 0xc7404e8019006a))) (q (q (w 0x276002802308ba 0x15cc198810706c1 0x1e44159852f00da 0x2040d0879d0a46) (w 0x19d43ac86ff01fa 0x2fc236873880db 0x20c36681d30cea 0xc5c190806d004e)) (q (w 0x1ce4011874905aa 0x13ec031406d813a 0x9341e9875f083a 0x41e22e8719000a) (w 0x2b419a88d71469 0x3f40838033153a 0x1c6422e80270012 0x19d4040874905aa)))))) (q (q (q (q (q (w 0x1b437387390046 0x5a446a4107813a 0x9140d3413182c2 0x4c419282310496) (w 0x1b437380050cea 0x1ac2036c107013a 0xcc43b2409d8232 0x14bc01386ff013a)) (q (w 0x1ce4040879d0f22 0x41e33a86e70e92 0x2fc04e83910ec9 0x2043ce87910a5e) (w 0x27637387490e72 0x1a40db824f0671 0x1074211807c8233 0x27408c806311aa))) (q (q (w 0x44433a81070d9a 0x1b422e8023000a 0xbb4273407d81ca 0x2b446b83411286) (w 0x9c0ee83a90042 0x863b287490e72 0x40400281310416 0x8c088867500fa)) (q (w 0x2e3204ec06d08ba 0x2b5c083c229015a 0x84366809d048a 0x1ce400280230262) (w 0x1f408081110cea 0x16072845d00da 0x1d52010c2b700d5 0x2cc32740238712)))) (q (q (q (w 0x1ed41a3826480d7 0x204465406d85aa 0x27613f828c80fb 0x2ce33e81fd0049) (w 0x13a401e87a7114d 0x48a01ec79d017e 0xcd205bc7e5016e 0x92c2a840e5808e)) (q (w 0x48e268820e8223 0x18fc098c7bd0519 0xd3c11a8a1882cf 0x45c2cb83c482d3) (w 0xd3449e82d508d2 0xa342bb88e110be 0x2164082830a82ef 0x13a4082c7a71052))) (q (q (w 0x1f9400086848327 0xa341cc85788003 0x8c409b419f869a 0x65c0ad864e8343) (w 0x2439c8033153a 0xd400c8123000a 0x1aa019c7470e22 0x1cdc3e48009069e)) (q (w 0x1ce400c8123000a 0x14146873880d7 0x1cdc3f288230e8e 0x682035c07d00d6) (w 0x1b9c0ca811f017e 0x16041bb87490eb6 0xe141a383ff0bde 0x1f6091800503b6))))) (q (q (q (q (w 0x1bd20adc3470709 0x1d4206cc6e501b2 0xdec45a8a290866 0x159c2c083891426) (w 0x6c09180050bde 0x68601a81978102 0x69e20b83d301b1 0xfb43a68ab900b9)) (q (w 0x69e0d386e68367 0x52c3a681b313cd 0x140d081ef034e 0xd4040806b0246) (w 0x77c24d818e8343 0x15f400a83b1059e 0x140a188ad008a 0x1dfa0c7c1230012))) (q (q (w 0x28c446a874f01e6 0x6c196807d031e 0x105a0c7c035072e 0x9c20e0c3d90986) (w 0xe1413e87770986 0x141468377068e 0x106c3af41cb8246 0x7ee0d4875b0986)) (q (w 0x2043ce87bb0395 0x1d34261805c8397 0x7040fd81cb07da 0x17601a8081031e) (w 0x1bac03e82e1028d 0x12b4211875b0e9a 0x2040c7805d00c6 0x17603581a1006a)))) (q (q (q (w 0x1f61f080f50ddd 0x26202ec05d0415 0x29c019408181ce 0x6c0cb80338246) (w 0x29e10f87b48133 0x6ca019c0330df5 0x2d02073c1ef0512 0x39c031878f0f42)) (q (w 0x1404c81ef0066 0xc52019c05d00d6 0x1e4442c852f08ae 0x82a04cca7509d2) (w 0x20443840338066 0x20609181dd0012 0x22dc0d181ab0091 0x1994274404982c2))) (q (q (w 0x3d6119888281cf 0xcc02e80810415 0x166c0a7875e8103 0x204031841d1452) (w 0xcc02e806b000a 0x3d407540818246 0x7ec46b8231006e 0xb7406780a50986)) (q (w 0x2413c852d0556 0x2609180050156 0x8440bd810708dd 0x640b085bd0376) (w 0xcc02e806b0012 0x1f545a040098102 0x20400480630f1e 0x27a004c05d00d6))))))))) (q (q (q (q (q (q (q (q (w 0xf1414c81290a86 0x1f943e487cb0aca 0x19f41e9832a8067 0x18c518841d022e) (w 0x19d401986630246 0x1433886770ce6 0x28a40c4889c806f 0xcc0918037170e)) (q (w 0x19c433b86730cea 0x7da01bc005072e 0x98c59e81f501c6 0xd3429c851d04be) (w 0x27543da84770ace 0xb5401b866700ae 0x198c33586730cea 0x2400286710cee))) (q (q (w 0x299c52488ba806f 0x190414880c50b8a 0xd241a5834f078a 0x1a0c2b285bb068e) (w 0x24f43f288470f92 0x19dc091848f000a 0x17633882d50cf2 0x106c0318ab90cf9)) (q (w 0x19e402e84d30846 0xdc0f786730cea 0x4f41c240378012 0x1ae091800500bb) (w 0x2be442581ad0cf9 0x160429c8263034a 0xe14404834706ee 0x14079868303b6)))) (q (q (q (w 0x20657086750246 0x199c49e81130d05 0x19c433a80050102 0x28a419140818246) (w 0x48c01b86730102 0x1a0a040c0090cd6 0x19cc002893d00d6 0x1ae00480370cea)) (q (w 0x54a052c1bb0671 0x1ac26983230986 0x3f400480370102 0x116c46586728013) (w 0xd1c3e4811e806f 0x354177838504a6 0x24f410e406b804e 0x6400280368103))) (q (q (w 0xad2067c02700ae 0x9c00280d500ba 0x19ca02ec123019e 0x1407d808100a2) (w 0x2402e80270032 0x1460048027023a 0x1bbc10a84430bfd 0x1f6c0a582cd0dce)) (q (w 0xe2442f85770ace 0x71a040c0270032 0x19d444e87b5081a 0x6400282530102) (w 0x3545a5802700ae 0x1b9411280628103 0x20433986cb0b36 0x9c02b8b4b01aa))))) (q (q (q (q (w 0x33e06c86e68103 0x38e33a8acf0f69 0x15c00c80050512 0x240288081004e) (w 0x1ee411280d881d7 0x1b2c514859b00c6 0x3ac33987150e92 0x6409180050102)) (q (w 0x24013805700a2 0x106400985748103 0xb40238045017e 0xec46883e10232) (w 0x76c06a82ef0646 0x4e09180271696 0x3fa01dca290245 0x3660ca824f1756))) (q (q (w 0x4640168419001d 0xb5c06c88d10196 0x13a442c830b059e 0xec03e80bf0f3a) (w 0x15c00c8123000a 0x2243ae400f804e 0x2261018a3105ea 0x4640168419029d)) (q (w 0x14044832d11a2 0xc8a016c0270246 0x24016803b001e 0x372007c08100a2) (w 0x3c01d81450b36 0x1d32007c0510102 0x38a016c75b014e 0x5840d381b30296)))) (q (q (q (w 0x108c03181bf0b7a 0x48c0028b4b005a 0x9c02b81ef0032 0x1e3c0db8338805b) (w 0x9c0168081852e 0xb600780510012 0x16f40bc842d0891 0xa32044c1c3004e)) (q (w 0x1d6c368874d08fe 0x18c0a98423051e 0x9c0028b4b0112 0x48c0048051001e) (w 0x9c040402d805a 0x3c0288009005a 0x3c0418008801f 0x18fc524861a8013))) (q (q (w 0x45c1a3834d069e 0xec31c84190c6e 0x18cc002862f0066 0x18b405186310c3e) (w 0x1892007c3970012 0xb64b380bf156a 0x27c028c14901b5 0x20e1e9863e8103)) (q (w 0x28c3188123127a 0x29e00480050c5e 0x18dc016834d0105 0x29c211841f00c6) (w 0xb5430e86310246 0x7bc002862d0c5e 0x24051800f0c6a 0x27c05e80da805b)))))) (q (q (q (q (q (w 0x21c04687db058e 0xdc29f87c90f96 0x18bc01686390836 0x18c430f8633000a) (w 0x18d430e862d0146 0x1892007c009001e 0xe141a3815f0a4a 0x28c318862d03b6)) (q (w 0x48c00780090c5e 0xb449e863e805b 0x18bc0518631000a 0x93c31b402d8012) (w 0xb420e841900c6 0xec31c800f0c3a 0x130c31b400f8012 0x106c20f80630c72))) (q (q (w 0x18d430e802d0846 0x18fa007c009001e 0x52c1a6862501aa 0x15c317862d0f6a) (w 0x18c4002861d02c6 0xb600780270012 0x1449e806b0c7d 0x24317800f0c62)) (q (w 0x59a01dc123005a 0x1430e80570026 0xb400780270c62 0x4e01d80090c5e) (w 0x1449e805d0c7d 0x24317800f0c62 0x18c0448638800b 0x18d400284230836)))) (q (q (q (w 0x48c00780090026 0x52002c009005e 0x3b403c802b116e 0x1c4433880410286) (w 0x2e52004c019006a 0xb540768079075e 0x21d2007c0050006 0x1334007801394ea)) (q (w 0x21cc42385bb0fca 0x1f94266800906a2 0x22007c0050006 0x1b32004c7e5099a) (w 0x4e4425402b91be 0x6c4d681a5172a 0xaa016c0050006 0xbe04786cb0066))) (q (q (w 0xee42385bb071e 0xec33a80330ce5 0x241c78037005a 0x1400188470b76) (w 0x29d2004c00f072e 0x81c002400f8326 0x15e3d787488077 0x2b41f5819d04ed)) (q (w 0x23c3f284cd05b2 0x27c154833e80bb 0x52402680db00ea 0x1b3418c805d0da6) (w 0x21c04688430d0e 0xe3c4658303011e 0x1f942b780050006 0xb400c88470b76))))) (q (q (q (q (w 0xe3c017803680bb 0x6442385bb00ba 0x14aa016c397005a 0x2b4125824d0912) (w 0x61c3f885630452 0xeca017c6690ce2 0x74c01781b5124a 0x14fc28e896f0392)) (q (w 0x12c22a402f8ce6 0x2bc1c0858b018a 0x19a2025c8470b76 0xe5c1eb804b08ae) (w 0x14bc33886630cee 0x10c13a404b8f7e 0x19a44fc84671316 0x19cc42385bb0ce2))) (q (q (w 0xf1c0dd844c80bb 0xcac493868280c7 0x58419284030462 0x19ec02e80630cfa) (w 0x199c01780910096 0xc4418983190076 0x1efc2ec86730066 0x19dc33586750ce2)) (q (w 0xe5c0028003005a 0x1e5400240098012 0x2605a8008805b 0xa0a017c79308ad) (w 0x574379404b8a5e 0xee44ce405d8852 0x174023816d003e 0x6c02284c302e2)))) (q (q (q (w 0x140018143115a 0x6e00280030362 0x5dc047806d0de9 0x1bcc36e86890d82) (w 0x7e00c86e50852 0xc92007c08f001d 0x1b2c34381170a26 0x19418d800f00bb)) (q (w 0xc1eb801f02da 0x6c00c8397000a 0x23c03680ce801f 0x10a437986dd0d82) (w 0x4d200fc0190dca 0x6400280030636 0x1b658a819e80d7 0xb54036844f0db5))) (q (q (w 0x1ac00c86cb0da6 0x14001800f003e 0x414011400f8036 0x13a453a402390b2) (w 0x1ac007808f0046 0x3e00d801f0032 0xe8c18d84190ef9 0x6c45c381888037)) (q (w 0x28d200fc0050006 0xb5405f876b013e 0xd4418d8319011e 0x1d5a035c17d10ea) (w 0x1bf429983310506 0x5f4047814b0046 0xd1c1d086da8047 0xdd408b81770c8e))))))) (q (q (q (q (q (q (w 0x1b2c36c868705aa 0xf5c212806b0046 0xe5c0028003030e 0x24007801f02fa) (w 0x39c3f54023884e 0xd44047806b83a6 0x1b6a041c17d10ea 0xb540dd806d15f2)) (q (w 0x1b60be86cb0da6 0x23c0a585cf0ea9 0x8c0da808300da 0x7c0be80050006) (w 0xdf41564023801e 0xd4404181d305aa 0x14001818710ea 0x57436a406d82fa))) (q (q (w 0x1d42044c6d90d86 0x52c3aa86fd0322 0xf5c0368089011e 0x8c007801f02fa) (w 0x7ac0a581448113 0x7c01180890036 0x3e004800f02fa 0x52a011c02f14e9)) (q (w 0xf5c01186e700da 0x23c3a480050006 0x1ae2011c7390d9a 0x1ce400280030bba) (w 0x52a017c6cd0e32 0x1d7c01786e70106 0x8c0da875d0832 0x1bfc00f86cd011e)))) (q (q (q (w 0x2400787390e92 0x4bc1d588e4801f 0x594050401f86fa 0x8c00f83f88047) (w 0x1b0416a808f02ca 0x7e18880190dca 0xbe0b688d90649 0x170c2c1401f803e)) (q (w 0x16ec04f80730a76 0xd341308561058e 0x23c539834b0692 0x1b0437782d5022e) (w 0x1b7437286e90d12 0xf5c02e801880e7 0x23c04c405d82da 0xe5c00f807300ba))) (q (q (w 0xf5c01d8019091e 0xbc373401f80c6 0xc007803b003e 0x15042b8401f800a) (w 0xd3411b85110466 0x1b5416a83a70db6 0xec00c86cb0d86 0xdf4332402f80c6)) (q (w 0xb543f582ad09d2 0xba02ec1d3011e 0xbe01d801903ca 0xbc3a4805d0d99) (w 0x640c383d7003e 0xc004800f0076 0x18c065401f800a 0x92c0f08a34805f))))) (q (q (q (q (w 0x584201832500a6 0x28d2039c01905aa 0x20e05680c70fc6 0x92c0338061097d) (w 0x10c59f8a9d0052 0x1064041822f0ba2 0x28f403183e100e6 0xbc04781b51726)) (q (w 0xec00c82d5003e 0x140018009001e 0x184188857c80c3 0x7c017808f05aa) (w 0x24007803b0032 0x512017c0050006 0x7c0da802f14ca 0x1d7a017c009001e))) (q (q (w 0xbc3ae841914ca 0x3c00f81b50012 0x7ac0358144805f 0x1860da80190196) (w 0x7c0da802f14ca 0x3e004800f0076 0xcac1a78a490c81 0xe5c1eb8117068e)) (q (w 0x19c418d86730cc6 0x15ea00fc00f0cea 0xd3c57183ad0bea 0x190412586b8805f) (w 0x19c43378669005e 0xbe0da889d0ce6 0xed424b87c11419 0x4bc0ea83ad0cce)))) (q (q (q (w 0x7c0da802f0766 0x1400186810636 0x3c33886750012 0x19a4103816e803f) (w 0x10c139402f800a 0xc0318675074e 0x7c0178213000a 0x299444e402f801e)) (q (w 0x3c00f802f036a 0x1a2a004c0b50012 0x11a40bb8295046e 0x23c03d400f8636) (w 0x21d418d81c50d02 0x106c04785c6803f 0xc6c1d186810eea 0x57433e402f90ea))) (q (q (w 0x1d42031c66b0d02 0x19e1a8875502ba 0x1ae33484170e49 0xc00481ef0479) (w 0x23406d4073800a 0x234026407b810e 0x232c22a8075010e 0xd34027404d8066)) (q (w 0xefc029804e80eb 0x15bc0a4404f87da 0x1dda026c7e5009a 0x22843758075122e) (w 0xc33c87030e9a 0x14e01a8009000a 0x117c3a7800f0ef9 0x11341da87fd048e)))))) (q (q (q (q (q (w 0x25ac55d812f0336 0xc0dd8035122e 0x243f284cd000a 0x14c002820700e6) (w 0xb5448b804e801f 0x7040d984a909a6 0xc029800f083e 0x1cc00481ef000a)) (q (w 0x8dc049400f806a 0x270c23383470462 0x15c2dd84530a56 0x1d2433a884705aa) (w 0x1bfc37381a902ae 0x1cc0048035001e 0x13e57886b8801f 0x42438a40538e22))) (q (q (w 0x1ae459f8a91107a 0x1fd40c08413015a 0x14c0dd80450896 0x14e0028003008e) (w 0x15e03c80ed0ce9 0x291c09988b71081 0x1d6002800300ae 0x7b400380550171)) (q (w 0xb5416d8149148a 0x1f4c14987490cea 0x15bc2dd8075025e 0x55c3f28847099a) (w 0x1a543ae875b0352 0x3c10980530e72 0x1e039800903e2 0xf34047841f0da5)))) (q (q (q (w 0x2c0423a400f89a6 0x14e00280030376 0x1d22003c0070012 0xf344654055815e) (w 0x4c00c40758cf2 0x1b4a009c7e5099a 0x210c04386870102 0x15bc2b2801914e6)) (q (w 0x20e01586748103 0x1dbc37580bf0099 0x19e434b874d1142 0x21c0468050809b) (w 0x1a7c16a8525013e 0xd440ff86810efa 0xd418c831b0852 0x15bc2668005040e))) (q (q (w 0x211c2dd838f0fca 0x240398007052e 0xdfc2338a4480a3 0x1d543be89a305aa) (w 0x1d42043c347082a 0x606b869b0002 0xe3c00080d70cf9 0x21a000c8470b76)) (q (w 0x1443e48001040e 0xe3c0028035009a 0x1c14b88470b76 0x1bea026c00900e6) (w 0x1efc29787110456 0x21e103806480a3 0x2260b080050636 0x21a019c0330e99))))) (q (q (q (q (w 0x58404480330002 0xc1c7804d00a2 0xa5c42385bb000a 0x60398009000e) (w 0x1e62019c0570401 0xcc09782d1040e 0x1d7c3a482db0392 0x439c875d0eb6)) (q (w 0x16ec3f284cd000a 0x240038297108e 0x4941f7400180e6 0xce14b88470b76) (w 0x1b4c38287ed0dd9 0x1a1c03d404d8e9e 0x14942e3809f0292 0xe3c16a806b015e))) (q (q (w 0xd7400c807506fe 0x1f942b784cd009a 0xa5c00c88470b76 0x2403980070002) (w 0x22ec0578668809b 0x14600c86730cce 0x13418c82c70f95 0x16ec03a803300a2)) (q (w 0x240038297108e 0xce000801900e6 0x1b340ab80550dcd 0xa5c42385bb0066) (w 0x640398009000e 0xc1446540338002 0x2114495849f076a 0x119c585404d8622)))) (q (q (q (w 0x237c230804d0d96 0x6442385bb0026 0x19bc115866a8027 0x14bc00280030026) (w 0x6403a80330f7e 0x40398007052e 0x38413140138012 0x19f42658349039a)) (q (w 0x19cc331866b0cce 0xa4414983070102 0xdc3e487cb03b2 0x14bc1c780750026) (w 0x16ec3f285650f7e 0x240038297108e 0x20c000801900e6 0x1c14b80010032))) (q (q (w 0x605a800900e6 0x1d5c36d87eb0de9 0x265528a34800f 0x1b2009c9c50031) (w 0xb5400283750412 0x401386cd0032 0xcc5df86468067 0x401380050d82)) (q (w 0x2efc13480088067 0x14019808f00ba 0x9c00c82d5030e 0x11143dc40098002) (w 0x9a44e940338002 0x9c36586e51086 0xcc0048bbf0002 0x261eb8001000a)))))))) (q (q (q (q (q (q (w 0xce0028bbf0219 0x260008009005a 0xb544b3801f0851 0xd0c25e401f8032) (w 0x7c36588430dca 0x9a45148b4b11ae 0x2efc03480270032 0x7e0048001000a)) (q (w 0xde12281610649 0x7e0008027003e 0x4013806107c1 0x13400982a4809b) (w 0x7c0008009004e 0x401380368027 0xa2a009c013003f 0x14034801300de))) (q (q (w 0x1400180090002 0x9c57784748013 0x240028003037e 0x54436640138002) (w 0x644df808f1086 0xde1348001004e 0x13636a841b0da1 0x20cc1118155090d)) (q (w 0x13425e81d309ce 0x641348037082e 0x240f78001004e 0xc0008bbf0026) (w 0x5d423a4013800a 0x3c401981bd0f1a 0xde0028003004e 0x2401b801f0025)))) (q (q (q (w 0x2600280030002 0x13e42b781b703e5 0x19a432082d5086e 0x19d43398667177e) (w 0x2400080270032 0x632009c0050006 0x84c00280030012 0x191a000c0010026)) (q (w 0x23c36686c101f2 0x261348035137e 0xd4323840701dd 0x197c18d803c8027) (w 0x400980f7011e 0x3dc3284013806a 0x3dc329401f8d96 0xd400f80130d9a))) (q (q (w 0xd413386f28027 0x90c32482070dce 0x22c200fc0050dca 0x64432f40378376) (w 0x40a680350cb6 0xb0c3b5854e807b 0xc641d1803107ce 0x251c50f831b0626)) (q (w 0x164c03c811504de 0xf411a834f1386 0x7c134814d006a 0x140018001006e) (w 0x164c01f852e8063 0xf6329823504be 0xf401a803100cd 0x534134801f006e))))) (q (q (q (q (w 0x81c00280030002 0x42c379401f800a 0x53400980318d82 0x1f2009c01f0002) (w 0x196a01bc0011452 0x32c07b803d841a 0x4c12780371452 0x14001801f0012)) (q (w 0x4e000814d006a 0x1400181c1044d 0x9640ef8014803f 0x14b40238287008a) (w 0xde00084c3122e 0x197a01fc31b1311 0x14632b865b01ae 0x5a4266831b0811))) (q (q (w 0x7a411a803509d6 0xd402882351386 0x1d7c11a815880ab 0xdc02a875b0ca6) (w 0x81c0028003003e 0x2941ec401f800a 0x8d41364055882e 0xce40aa800f07be)) (q (w 0x3e002800308ea 0x5cc0bf83f7052d 0x2402a800f0376 0x140018013003e) (w 0x3e000814d006a 0x540ef80950305 0x22b40008047008a 0x81c00280030286)))) (q (q (q (w 0x26240b84013800a 0x1bac3798429082e 0x1f9c00ac0050006 0x7e0028003006e) (w 0x1d541a889890ea1 0xdc01a801f0e9a 0x7e00280030026 0x10c00583cf02d5)) (q (w 0x504000804508e2 0x1400182970046 0x7f405f81e28017 0xdc00a801f0016) (w 0x2e00980050006 0x1c2c1db803f0e0d 0xdc00586ff0e06 0x4c01a80050006))) (q (q (w 0x2da005c005040e 0x1b043798429011e 0x4e3f380350002 0x1b2c42180390dc9) (w 0x1bd2009c0130dfa 0x644059800d0262 0x1b743798429011e 0x2c01a86e70d82)) (q (w 0x342006c001001e 0xbfc3c54015846e 0x54003401f8002 0x42c085790fb6) (w 0x1db402f4007806a 0x1faa00ac28d0db6 0x1b0c385834d057e 0x34427340238e1a)))))) (q (q (w 0x21d40e287ed046e 0x5400f40378002 0xd40008007006e 0x1e01a8023017e) (w 0x56000824f0195 0x1c1200fc001049d 0x9420c877d0322 0x1c48b801f0036)) (w 0x401a80050006 0x11c0bf0026 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,1425561),(2,152),(3,41875712380231752461984909160907800607),(4,6863008536321423835167),(5,864793395317702687),(6,74960485203550875662155807),(7,864793393505763359),(8,107214933999726),(9,74960485203600906930880543),(10,8855477586961810448438),(11,7859263322892843270280),(12,1491030),(13,74962256307165731626885207),(15,15772475567),(16,307039356319764441765715181596),(17,41210753581376032447135798527495766047),(18,2765619107595204950145381918234197714673066010),(19,1581239),(21,6715110291571684409375),(22,145),(23,41210936217144696236065385089895718944),(24,1116994974384357434),(25,106114617311265),(26,1523798),(29,2039991),(30,1080992563899260956),(32,12550856839),(36,7158178969948032909426),(37,15201256659949317529632),(38,1080990366620835894),(39,132504171798703),(40,74962256289176072129011740),(41,16175120566),(42,8486340043504387743802),(44,940929339204261472491953954842),(45,2028471242300489109506482273075206),(47,164715609117155299606560010448833272340506),(49,74962256118006850091483166),(50,1116995523670524024),(52,128655813894240),(56,76171182108810498486173792),(59,534854175943384603354314457224),(62,8855477589156740063290),(63,7158183480145334214770),(66,309519166034469777960820236320),(69,12550643851),(75,623979815212844147117736738848),(78,37782510941183410327478304),(84,12886155297),(85,124257364795506),(88,508965586127519776),(96,12886179873),(97,9335174024612338540658),(99,8855279414832968810608),(101,1080992565644091446),(104,1032479775902164654429017956383),(105,16980222109),(106,16980123835),(111,58639839069350577887559794),(114,842269348123074656),(116,36272091640008665385730100),(128,139104932552818),(129,1053948425945301089),(135,495449289687261213),(136,102816082534554),(141,136355549569126),(147,9003065076739386818674),(149,842266599142613106),(150,6899906522572792053874),(155,2398346963154150572054),(157,8855491103256169676830),(159,37782289463144990367801366),(162,131957099716698),(166,105563586183232),(173,139104931954781),(194,563012083009683516),(197,309518258860462696725544697887),(200,4464621025927757307936),(204,29319808829440772280672285),(212,128658296397920),(215,103366643761308),(231,842269899086864414),(232,1925297),(235,134705409581170),(237,139104933027954),(243,106390084357094681826557981),(252,842273746773524594),(258,103670001262959567227592736),(264,12550807706),(267,134155586969714),(268,623996740063539188497021026335),(269,36573585126071831024336928),(272,940939013525403961419945697309),(277,11806790008317904691232),(287,563013732679901276),(296,170160459558560586400756081001121018282015),(308,102265050619931),(323,138555109695602),(326,12987070831177367224352),(331,131957100691567),(336,846779546565165170),(339,1035927981598302298),(349,74959156695707297375715360),(350,1085493966584332463),(367,1139547610694262898),(401,131949046652958),(405,16912195614),(407,1121515617918664857),(408,1441220604597854240),(412,1058472368484516015),(424,136345482371159),(438,12987016787981636993041),(440,702640713217318928),(450,139104932823154),(451,124255217016946),(454,107214867447922),(461,16376160370),(475,1080990367291924544),(484,138546787590233),(512,1032495794575179479080858001434),(514,1121520566325100658),(532,136351924822074),(536,7084207325725359611937),(539,10469466139),(569,1058472918575865970),(606,10551929453568162258970),(609,16175161519),(615,3547451),(617,128658296397854),(658,272376128488520100196657659935),(662,15705358563),(668,3547457),(671,3539054),(680,103366643802266),(692,3383643),(707,96721223748140282277273632),(725,80273610948709),(734,1035927981665935530),(739,4058693556219932827670),(747,1053922586415644778),(759,238046415151126),(784,13020553362),(968,3383583),(970,1253521),(988,106665581437103),(989,2892063),(991,3383406),(996,495449291499438112),(1005,3547423),(1009,1080949679992873053),(1013,86441553801713007995387935),(1041,3514721),(1052,80273610948698),(1053,707150362641645626),(1054,1134987379708313724),(1057,100061598179351),(1064,3383607),(1075,819735405792378934),(1082,136351656386614),(1084,3416445),(1094,3416411),(1125,60475287265302),(1131,16912711773),(1132,1925309),(1163,16980517039),(1199,29319698112917294823981078),(1202,12765709902292852490266),(1220,544997684701618264),(1231,86441553801710807428620317),(1277,1139532215182966941),(1300,16712081639),(1310,136904701657289),(1337,12617969311018801094687),(1358,12550815898),(1363,41210936098294595000270728518506381343),(1370,129207784399023),(1393,12987052816778924843040),(1411,139104396075184),(1437,127001244287006),(1439,103366643802259),(1445,16980517057),(1503,106114617417881),(1507,309514329630138465305336471574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076535 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1d7c00f84190eb9 0x23c09f8765122e 0x3401186ff0d9a 0x4c01a80050006) (w 0x7402d400d8016 0x29cc0fb837b0532 0x2ec4288823061a 0x14bc29b820506ae)) (q (w 0x8dc198821b026e 0x4c48b87568027 0x1d541a881910ea2 0x1d2436588430dca) (w 0x3437e86930e96 0x2c01a80050006 0x29cc19d8ae2801b 0x17c2f785670b02))) (q (q (w 0x1ba43798429011e 0xd400086e70d82 0x1b640268988803b 0x6443ba40238da2) (w 0x23c2e383b70836 0x245c01780250046 0x40028003000e 0x7405f800d006a)) (q (w 0x12c3af40078016 0x4fc20d87910eca 0xac0d4808f0fd6 0x1c37f86cd0eb6) (w 0x340058035003a 0xa641728020800f 0xc34539837b15c6 0x4c2f785670b02)))) (q (q (q (w 0x210c372875506a2 0x1a4c3a587490d96 0x33401a80070dfa 0x232a003c00b001e) (w 0x23c0008a2900fa 0x154465400d806a 0x3401a86c1011e 0x3600280030d82)) (q (w 0x62c292815b0db5 0xcbc06140138196 0x141c280d313f6 0x10643bf401d8002) (w 0x94438340218f0a 0xac411b823901d2 0x2594068829d0626 0x841a68bc7051a))) (q (q (w 0x139c3c8888d0aee 0x4c04787eb0b8e 0x4e05f848f0002 0x1d74010c2370161) (w 0x9637f875f0eca 0x1d443ab80210e9d 0x7401280130dfa 0x140018a29003e)) (q (w 0x1c006838d006a 0x86000800f0016 0x40ed82df024d 0x4c0e883388057) (w 0x1c40dc83388027 0x960028003004a 0x4c42182a71195 0x84029802b004a))))) (q (q (q (q (w 0x3c0058007001a 0x1e01a80050006 0x1a005c2370309 0x1a0a003c0050152) (w 0xc031809d122e 0x19a4339866b000a 0x19d401a86810636 0xcac005400d800e)) (q (w 0x14054800c8017 0x740058682801b 0x19f4191810f0c82 0x19d43358a291676) (w 0x3400386690cde 0xcac042400b8002 0x43c320802b0d06 0xec029867d0646))) (q (q (w 0x19a433a866b0016 0x2a4000800d000e 0xf240cc4007800a 0x2e36d86610f16) (w 0x139c11d81c90801 0xc6c3f5865f0432 0xd4005800110ea 0x12f41108646801b)) (q (w 0x1f6c267856910f2 0xa342c085770af2 0x2e01a800b001a 0x1d5c25e87bb03cd) (w 0x2c36586510eaa 0x9c01a80050206 0x130c018806904d2 0x140018bbf1696)))) (q (q (q (w 0x36003800b804e 0xf400d81990289 0xd4004800f802a 0x3400f8069004e) (w 0x2efc00380050006 0x3600380050006 0x1400187950065 0x2e003800b0027)) (q (w 0x2a9c02881990045 0xb43044015805e 0xd443a8895f0596 0x3401a80151086) (w 0xc4134800b0026 0x2200ac007004e 0x543ad875f0836 0x1c009800d004e))) (q (q (w 0x140018bbf0016 0x2d2c3414009800e 0x19cc0008b3b0442 0x145df86410cd2) (w 0x2c1c02c86828017 0x21e40df800b09a6 0x15e419184cf0ad2 0xddc3e485810aee)) (q (w 0x190421b831b069e 0x19cc3348bbf0d02 0x1400180090cea 0x1c0098001006a) (w 0x1e00280070412 0x7e404a80450259 0x400281430082 0x58412681ae8013)))))) (q (q (q (q (q (w 0x1a044cf865e8017 0xd4443a831b0fb6 0x3600c87c90a7e 0xc0058287009d) (w 0x2e0008007000a 0x24239800f0031 0x140018001000e 0xdbc1b68370801f)) (q (w 0xaec00685770fc6 0x6409d800f0f7e 0xc003800908e6 0x4060800b000a) (w 0x2b402f400b805a 0x16ac41c88670636 0x154459f81cf0862 0x92c0dd804700ca))) (q (q (w 0x2400c808b02c2 0x1400180070002 0x92c03f400d8016 0x341cb80010236) (w 0x1c00280030016 0x3600081008017 0x75c54e80970451 0x58400080c1093e)) (q (w 0x160429c8586801f 0xeac007831106ee 0x53406082790092 0x235c0008161008e) (w 0x2c0028003001a 0x5c202400f800e 0x4002809b00ee 0x41c3812a8027)))) (q (q (q (w 0x4c24e8216802b 0x58400a81210052 0x1c00280030002 0x11c0078a3d0f2a) (w 0x2c0028003040e 0xd34233823e801f 0x20ec41e85d70736 0x11cc02380df018e)) (q (w 0x3404582131452 0xc1258b3f0aa2 0x2c003800f000a 0x2364296400b8002) (w 0x58400080ab0542 0x5ec59f80c8801b 0x3402285bd0422 0x1c002800302c2))) (q (q (w 0x1882009c00b001f 0x4c1258b3f04f2 0x560028003000e 0x2ad414b80110c41) (w 0x92c59f82bd002a 0x1c0058013001a 0x2e00080050006 0x1c38c822b0dfd)) (q (w 0x14bc00580050006 0x194c060899f0f22 0x1b3433a87490e72 0x1400180070012) (w 0x39408840098016 0x3600380050006 0x3400780090016 0x82414340098016))))) (w 0x35400080050f72 0x1c00480050006 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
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
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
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
  have good : Claims4 f s2076535 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1393 u95 95) u123 123),(R Z2778 u22 22),Z3903⟩,⟨Z519,(R u34 (R Z1729 u2 2) 34),Z2997,(R Z3979 u79 79)⟩,⟨Z785,Z2172,Z3525,Z4071⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2511,Z3764,Z4162⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1471 u31 31) u61 61),(R u63 Z2821 63),Z3922⟩,⟨(R Z590 u28 28),(R u34 Z1813 34),Z3177,Z4015⟩,⟨(R (R Z827 u79 79) u112 112),Z2232,Z3591,Z4092⟩,⟨(R u71 Z1167 71),Z2613,Z3808,(R u71 Z1167 71)⟩⟩,⟨⟨(R u103 (R u71 Z333 71) 103),Z1516,(R Z2883 u64 64),(R Z3940 u79 79)⟩,⟨Z637,(R u98 Z1950 98),Z3324,Z4034⟩,⟨Z960,(R (R Z2299 u47 47) u61 61),Z3635,(R Z4120 u107 107)⟩,⟨(R u86 Z1222 86),Z2670,Z3841,(R u86 Z1222 86)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1630 u31 31) u64 64),(R (R Z2960 u123 123) u125 125),Z3960⟩,⟨Z721,(R (R Z2112 u107 107) u109 109),Z3439,Z4052⟩,⟨(R u86 Z1051 86),Z2355,Z3718,(R Z4138 u112 112)⟩,⟨Z1280,Z2707,Z3878,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u92 Z1439 92),(R u86 Z2783 86),(R Z3908 u109 109)⟩,⟨Z528,(R u98 Z1735 98),(R (R Z3015 u90 90) u114 114),Z3985⟩,⟨Z790,(R (R Z2191 u47 47) u59 59),Z3540,Z4076⟩,⟨Z1130,(R (R Z2537 u81 81) u114 114),Z3771,Z4166⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1495 u95 95) u125 125),Z2860,Z3926⟩,⟨(R u92 Z610 92),Z1860,(R (R Z3200 u61 61) u64 64),Z4020⟩,⟨(R u18 (R u1 Z840 1) 18),Z2240,Z3596,Z4096⟩,⟨Z1189,(R Z2620 u59 59),Z3817,Z1189⟩⟩,⟨⟨(R (R u71 Z347 71) u79 79),Z1530,(R (R Z2907 u119 119) u128 128),Z3945⟩,⟨(R (R Z666 u79 79) u109 109),Z2029,Z3333,(R Z4039 u107 107)⟩,⟨(R (R Z964 u81 81) u84 84),Z2330,Z3642,(R (R Z4124 u109 109) u112 112)⟩,⟨Z1235,Z2679,Z3854,Z1235⟩⟩,⟨⟨(R u65 Z447 65),(R u92 Z1649 92),Z2966,(R Z3965 u79 79)⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z2128 34),Z3463,Z4057⟩,⟨(R u86 Z1058 86),(R (R Z2377 u109 109) u112 112),Z3733,Z4147⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2721 u61 61),Z3882,(R (R Z1286 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u92 (R (R Z1446 u84 84) u90 90) 92),Z2793,Z3913⟩,⟨Z532,Z1754,(R (R Z3092 u59 59) u64 64),(R Z3995 u107 107)⟩,⟨Z795,Z2223,Z3561,(R Z4082 u107 107)⟩,⟨(R (R Z1150 u7 7) u31 31),(R u34 (R u18 Z2557 18) 34),Z3787,(R (R Z1150 u7 7) u31 31)⟩⟩,⟨⟨(R u1 Z213 1),Z1500,Z2866,(R Z3931 u112 112)⟩,⟨Z621,(R u34 Z1906 34),(R (R Z3224 u125 125) u128 128),(R Z4025 u112 112)⟩,⟨Z922,Z2269,Z3615,Z4100⟩,⟨Z1199,(R (R (R Z2645 u99 99) u119 119) u123 123),Z3826,Z1199⟩⟩,⟨⟨(R u1 Z408 1),(R u86 Z1540 86),Z2922,(R Z3951 u109 109)⟩,⟨Z695,Z2065,Z3341,Z4044⟩,⟨(R u18 Z974 18),Z2339,Z3663,(R Z4129 u109 109)⟩,⟨Z1247,(R (R Z2696 u84 84) u114 114),Z3861,Z1247⟩⟩,⟨⟨(R Z484 u2 2),(R u34 (R u1 Z1666 1) 34),Z2972,(R (R Z3970 u79 79) u107 107)⟩,⟨Z777,(R u98 Z2145 98),Z3488,Z4062⟩,⟨Z1069,Z2448,Z3741,Z4154⟩,⟨Z1341,Z2733,Z3886,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1455,(R u63 Z2808 63),Z3917⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 Z1800 34),Z3111,Z4007⟩,⟨Z815,Z2228,Z3577,(R Z4086 u112 112)⟩,⟨(R (R Z1155 u7 7) u31 31),Z2595,Z3799,(R (R Z1155 u7 7) u31 31)⟩⟩,⟨⟨Z262,Z1507,Z2875,Z3936⟩,⟨Z631,(R u34 Z1917 34),(R (R u63 (R (R (R (R Z3247 u31 31) u47 47) u59 59) u61 61) 63) u64 64),Z4030⟩,⟨Z935,(R (R Z2274 u107 107) u112 112),Z3619,(R (R Z4115 u107 107) u112 112)⟩,⟨(R u86 Z1211 86),Z2655,Z3833,(R u86 Z1211 86)⟩⟩,⟨⟨(R u1 Z423 1),Z1606,(R (R Z2938 u59 59) u61 61),Z3956⟩,⟨Z713,Z2083,Z3420,Z4048⟩,⟨Z1038,Z2344,Z3697,(R Z4133 u112 112)⟩,⟨Z1260,Z2701,Z3873,Z1260⟩⟩,⟨⟨Z512,(R u98 (R u65 Z1695 65) 98),Z2990,(R Z3975 u79 79)⟩,⟨Z781,(R u98 Z2154 98),Z3495,Z4066⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R Z2459 u47 47) u64 64),Z3759,Z4158⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R (R Z2752 u101 101) u119 119) u125 125),Z3898,(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u92 Z1426 92),(R Z2779 u22 22),Z3904⟩,⟨Z522,(R u98 Z1730 98),Z3003,(R Z3980 u79 79)⟩,⟨Z786,Z2174,Z3536,Z4073⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2512,Z3765,Z4163⟩⟩,⟨⟨Z158,(R (R Z1473 u31 31) u61 61),(R u63 Z2824 63),Z3923⟩,⟨(R Z591 u28 28),(R u34 Z1815 34),Z3196,Z4017⟩,⟨(R u18 (R u1 Z833 1) 18),Z2233,Z3593,Z4093⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2615 u59 59),Z3809,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u103 (R u71 Z336 71) 103),(R Z1525 u22 22),(R Z2884 u64 64),Z3941⟩,⟨Z638,Z2025,Z3325,Z4035⟩,⟨Z961,(R (R Z2300 u47 47) u61 61),Z3637,(R Z4121 u107 107)⟩,⟨(R u86 Z1223 86),Z2671,Z3847,(R u86 Z1223 86)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z2961 u123 123) u125 125),(R Z3961 u79 79)⟩,⟨Z722,(R u34 Z2119 34),Z3452,(R Z4054 u107 107)⟩,⟨(R u86 Z1052 86),Z2374,Z3719,(R Z4139 u112 112)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2710,Z3879,(R (R Z1282 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u92 (R (R Z1441 u84 84) u90 90) 92),Z2787,(R Z3909 u112 112)⟩,⟨Z529,(R u98 Z1736 98),(R (R Z3016 u90 90) u114 114),Z3987⟩,⟨Z791,(R (R Z2193 u47 47) u59 59),Z3543,Z4077⟩,⟨Z1133,(R (R Z2538 u81 81) u114 114),Z3773,Z4167⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1496 u95 95) u125 125),Z2862,Z3927⟩,⟨Z613,Z1872,(R (R Z3201 u61 61) u64 64),Z4021⟩,⟨(R u18 Z891 18),Z2241,Z3602,Z4097⟩,⟨Z1190,Z2624,Z3818,Z1190⟩⟩,⟨⟨Z353,(R u86 Z1534 86),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3946⟩,⟨(R (R Z670 u79 79) u109 109),Z2031,Z3335,(R Z4040 u109 109)⟩,⟨(R (R Z966 u81 81) u84 84),Z2331,Z3644,(R Z4125 u109 109)⟩,⟨Z1236,Z2681,Z3858,Z1236⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1656 u95 95) u128 128),Z2968,(R Z3966 u79 79)⟩,⟨(R (R (R Z748 u7 7) u31 31) u47 47),(R u34 Z2131 34),Z3464,Z4059⟩,⟨Z1063,(R (R Z2378 u109 109) u112 112),Z3735,Z4149⟩,⟨(R u18 Z1293 18),(R Z2722 u61 61),Z3883,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1447,(R u86 Z2794 86),Z3914⟩,⟨Z534,Z1766,(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z3997 u109 109)⟩,⟨Z796,Z2224,Z3572,(R Z4083 u109 109)⟩,⟨(R Z1151 u31 31),(R u34 (R u18 Z2560 18) 34),Z3789,(R Z1151 u31 31)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1501,Z2869,Z3932⟩,⟨Z622,(R u34 Z1910 34),(R (R Z3225 u125 125) u128 128),Z4026⟩,⟨Z924,(R (R Z2270 u107 107) u112 112),Z3616,Z4101⟩,⟨Z1200,(R (R (R Z2646 u99 99) u119 119) u123 123),Z3829,Z1200⟩⟩,⟨⟨(R u1 Z417 1),(R u86 Z1541 86),(R (R Z2933 u59 59) u61 61),(R Z3952 u112 112)⟩,⟨Z700,Z2070,Z3375,Z4045⟩,⟨(R u18 Z983 18),Z2341,Z3665,(R Z4130 u109 109)⟩,⟨Z1248,(R (R Z2697 u84 84) u114 114),Z3864,Z1248⟩⟩,⟨⟨Z486,(R u34 (R u1 Z1668 1) 34),Z2977,(R (R Z3971 u79 79) u109 109)⟩,⟨Z778,(R u98 Z2148 98),Z3489,Z4063⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2453,Z3745,Z4155⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R (R Z2747 u101 101) u119 119) u125 125),Z3895,(R (R (R Z1363 u28 28) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1464,(R u63 Z2811 63),Z3918⟩,⟨(R (R Z564 u79 79) u107 107),(R u34 Z1802 34),(R u92 Z3112 92),Z4009⟩,⟨Z817,Z2229,Z3578,Z4087⟩,⟨Z1156,Z2598,Z3800,Z1156⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),Z1510,Z2878,Z3937⟩,⟨Z632,(R u34 Z1918 34),Z3317,Z4031⟩,⟨Z937,Z2283,Z3620,(R Z4116 u107 107)⟩,⟨(R u86 Z1212 86),Z2656,Z3835,(R u86 Z1212 86)⟩⟩,⟨⟨(R u1 Z424 1),Z1620,Z2947,Z3957⟩,⟨Z718,Z2086,Z3427,Z4049⟩,⟨Z1039,Z2345,Z3704,(R Z4135 u112 112)⟩,⟨Z1273,Z2703,Z3874,Z1273⟩⟩,⟨⟨Z513,(R u34 Z1714 34),Z2991,(R Z3976 u79 79)⟩,⟨Z782,(R u98 Z2157 98),Z3496,(R Z4068 u107 107)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R (R Z2460 u47 47) u64 64),Z3760,Z4159⟩,⟨(R u92 Z1369 92),Z2753,Z3900,(R u92 Z1369 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u92 Z1427 92),Z2781,Z3905⟩,⟨Z524,(R u98 Z1731 98),(R Z3012 u114 114),Z3981⟩,⟨Z787,Z2179,Z3538,Z4074⟩,⟨(R u86 Z1126 86),Z2513,Z3767,Z4164⟩⟩,⟨⟨Z185,Z1478,(R Z2829 u39 39),Z3924⟩,⟨(R u92 Z597 92),(R u98 Z1839 98),(R (R Z3198 u61 61) u64 64),Z4018⟩,⟨(R u18 (R u1 Z836 1) 18),Z2235,Z3594,Z4094⟩,⟨Z1182,(R Z2616 u59 59),Z3813,Z1182⟩⟩,⟨⟨(R u103 (R u71 Z342 71) 103),(R u86 Z1528 86),Z2898,Z3943⟩,⟨Z650,Z2026,Z3327,Z4036⟩,⟨Z962,(R (R Z2302 u47 47) u61 61),Z3639,(R Z4122 u107 107)⟩,⟨(R u86 Z1224 86),Z2673,Z3848,(R u86 Z1224 86)⟩⟩,⟨⟨(R u65 Z443 65),(R u92 Z1643 92),(R (R Z2964 u123 123) u125 125),(R Z3963 u79 79)⟩,⟨Z723,(R u34 Z2122 34),Z3460,(R Z4055 u109 109)⟩,⟨(R u86 Z1053 86),Z2375,Z3722,(R Z4140 u112 112)⟩,⟨(R (R Z1283 u81 81) u90 90),Z2712,Z3880,(R (R Z1283 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u92 (R (R Z1442 u84 84) u90 90) 92),(R u86 Z2788 86),Z3910⟩,⟨Z530,(R u98 Z1739 98),(R (R Z3017 u90 90) u114 114),Z3989⟩,⟨Z792,(R (R Z2195 u47 47) u59 59),Z3553,Z4078⟩,⟨Z1136,(R (R Z2539 u81 81) u114 114),Z3774,Z1136⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z1497 u95 95) u125 125),Z2863,(R Z3929 u107 107)⟩,⟨Z618,(R Z1875 u39 39),Z3220,(R Z4023 u107 107)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2242,Z3613,Z4098⟩,⟨Z1191,(R (R (R Z2641 u99 99) u119 119) u123 123),Z3820,Z1191⟩⟩,⟨⟨(R Z405 u104 104),(R u86 Z1535 86),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3947⟩,⟨Z671,(R Z2034 u39 39),Z3337,(R Z4041 u112 112)⟩,⟨(R (R Z967 u81 81) u84 84),Z2332,Z3651,(R Z4127 u109 109)⟩,⟨Z1239,Z2690,Z3859,Z1239⟩⟩,⟨⟨(R u65 Z450 65),Z1659,Z2969,(R Z3967 u79 79)⟩,⟨(R (R (R Z749 u7 7) u31 31) u47 47),(R u34 Z2134 34),Z3465,Z4060⟩,⟨Z1064,(R (R Z2379 u109 109) u112 112),Z3737,Z4151⟩,⟨(R u18 Z1297 18),(R Z2724 u61 61),Z3884,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1452,(R u86 Z2795 86),Z3915⟩,⟨Z541,(R Z1769 u39 39),(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z3999 u112 112)⟩,⟨Z797,Z2226,Z3574,(R Z4084 u109 109)⟩,⟨(R (R Z1153 u7 7) u31 31),(R u34 (R u18 Z2561 18) 34),Z3792,(R (R Z1153 u7 7) u31 31)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1503,Z2871,Z3934⟩,⟨Z628,(R u34 Z1911 34),(R (R Z3226 u125 125) u128 128),Z4028⟩,⟨Z926,(R (R Z2271 u107 107) u112 112),Z3617,Z4102⟩,⟨Z1202,Z2647,Z3830,Z1202⟩⟩,⟨⟨(R u1 Z420 1),Z1542,(R (R Z2934 u59 59) u61 61),Z3953⟩,⟨Z701,Z2076,Z3417,Z4046⟩,⟨Z1023,Z2342,Z3670,(R Z4131 u109 109)⟩,⟨Z1256,(R (R Z2699 u84 84) u114 114),Z3866,Z1256⟩⟩,⟨⟨Z498,(R u34 (R u1 Z1669 1) 34),Z2978,(R (R Z3972 u79 79) u112 112)⟩,⟨Z779,(R u98 Z2151 98),Z3491,Z4064⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z2456 u47 47) u64 64),Z3756,Z4156⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2748 u119 119) u125 125),Z3896,(R (R (R Z1364 u28 28) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1469 u31 31) u61 61),(R u63 Z2815 63),(R Z3919 u79 79)⟩,⟨Z565,(R u34 Z1810 34),(R u92 Z3113 92),Z4011⟩,⟨Z820,Z2230,Z3579,Z4089⟩,⟨(R u71 Z1158 71),Z2600,Z3803,(R u71 Z1158 71)⟩⟩,⟨⟨(R u86 Z287 86),Z1512,(R Z2880 u64 64),Z3938⟩,⟨Z633,(R u34 Z1922 34),Z3318,Z4032⟩,⟨Z938,Z2294,Z3632,(R Z4118 u107 107)⟩,⟨Z1216,Z2664,Z3837,Z1216⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z1628 u28 28) u31 31) u64 64),Z2948,Z3958⟩,⟨Z719,Z2088,Z3428,Z4050⟩,⟨Z1043,Z2349,Z3706,(R Z4136 u112 112)⟩,⟨Z1274,Z2704,Z3875,Z1274⟩⟩,⟨⟨Z517,(R u34 Z1715 34),Z2992,(R Z3977 u79 79)⟩,⟨Z783,(R u98 Z2160 98),Z3498,(R Z4069 u109 109)⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2488,Z3762,Z4160⟩,⟨(R u92 Z1370 92),Z2755,Z3901,(R u92 Z1370 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u92 Z1430 92),Z2782,(R Z3907 u107 107)⟩,⟨Z525,(R u98 Z1732 98),(R (R Z3013 u90 90) u114 114),Z3983⟩,⟨Z789,Z2185,Z3539,Z4075⟩,⟨Z1129,Z2525,Z3769,Z4165⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),Z1490,Z2859,Z3925⟩,⟨(R u92 Z603 92),(R (R Z1850 u99 99) u104 104),(R (R Z3199 u61 61) u64 64),Z4019⟩,⟨(R u18 (R u1 Z838 1) 18),Z2236,Z3595,Z4095⟩,⟨Z1187,(R Z2619 u59 59),Z3816,Z1187⟩⟩,⟨⟨(R u103 (R u71 Z345 71) 103),Z1529,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3944⟩,⟨Z652,Z2028,Z3328,Z4037⟩,⟨Z963,Z2329,Z3641,(R Z4123 u107 107)⟩,⟨Z1228,Z2678,Z3849,Z1228⟩⟩,⟨⟨(R u65 Z446 65),(R u92 Z1644 92),Z2965,(R Z3964 u79 79)⟩,⟨(R (R Z746 u7 7) u47 47),(R u34 Z2125 34),Z3462,(R Z4056 u112 112)⟩,⟨(R u86 Z1057 86),(R (R Z2376 u109 109) u112 112),Z3724,Z4145⟩,⟨(R (R Z1285 u81 81) u90 90),Z2716,Z3881,(R (R Z1285 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u92 (R (R Z1444 u84 84) u90 90) 92),(R u86 Z2789 86),Z3912⟩,⟨Z531,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3071,Z3990⟩,⟨Z793,(R (R Z2196 u47 47) u59 59),Z3559,(R Z4081 u107 107)⟩,⟨Z1142,(R u34 (R u18 Z2551 18) 34),Z3784,Z1142⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1499 u95 95) u125 125),Z2865,(R Z3930 u109 109)⟩,⟨Z620,Z1905,Z3222,(R Z4024 u109 109)⟩,⟨Z917,Z2265,Z3614,Z4099⟩,⟨Z1192,(R (R Z2642 u119 119) u123 123),Z3823,Z1192⟩⟩,⟨⟨Z406,Z1536,Z2912,(R Z3950 u107 107)⟩,⟨Z681,Z2064,Z3339,Z4042⟩,⟨(R u18 Z971 18),Z2333,Z3661,(R Z4128 u109 109)⟩,⟨Z1242,(R (R Z2695 u84 84) u114 114),Z3860,Z1242⟩⟩,⟨⟨(R u65 Z452 65),(R u34 (R u1 Z1663 1) 34),Z2971,(R Z3968 u79 79)⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R u34 Z2135 34),Z3467,Z4061⟩,⟨Z1065,Z2446,Z3739,Z4153⟩,⟨(R u18 Z1306 18),(R Z2726 u61 61),Z3885,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨Z88,Z1453,(R u86 Z2799 86),Z3916⟩,⟨Z546,Z1799,(R (R (R Z3096 u28 28) u59 59) u64 64),Z4005⟩,⟨Z814,Z2227,Z3575,(R Z4085 u112 112)⟩,⟨(R (R Z1154 u7 7) u31 31),Z2594,Z3794,(R (R Z1154 u7 7) u31 31)⟩⟩,⟨⟨(R u65 Z237 65),Z1504,Z2872,Z3935⟩,⟨Z630,(R u34 Z1916 34),(R (R Z3227 u125 125) u128 128),Z4029⟩,⟨Z934,(R (R Z2272 u107 107) u112 112),Z3618,(R (R Z4114 u107 107) u109 109)⟩,⟨(R u86 Z1210 86),Z2652,Z3832,(R u86 Z1210 86)⟩⟩,⟨⟨(R u1 Z421 1),(R u86 Z1546 86),(R (R Z2935 u59 59) u61 61),Z3955⟩,⟨Z706,Z2077,Z3418,Z4047⟩,⟨Z1037,Z2343,Z3690,(R Z4132 u109 109)⟩,⟨Z1259,Z2700,Z3868,Z1259⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u98 (R u65 Z1694 65) 98),Z2989,(R Z3973 u79 79)⟩,⟨Z780,(R u98 Z2152 98),Z3493,Z4065⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z2458 u47 47) u64 64),Z3758,Z4157⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R Z2750 u101 101) u119 119) u125 125),(R Z3897 u79 79),(R (R (R Z1366 u28 28) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1470 u31 31) u61 61),(R u63 Z2817 63),Z3920⟩,⟨(R Z588 u28 28),(R u34 Z1811 34),(R (R Z3118 u123 123) u128 128),Z4013⟩,⟨(R (R Z825 u79 79) u112 112),Z2231,Z3589,Z4091⟩,⟨(R u71 Z1161 71),Z2606,Z3806,(R u71 Z1161 71)⟩⟩,⟨⟨(R u103 (R u71 Z330 71) 103),Z1513,(R Z2881 u64 64),Z3939⟩,⟨Z634,(R u98 Z1948 98),Z3323,Z4033⟩,⟨Z940,(R (R Z2297 u47 47) u61 61),Z3633,(R Z4119 u107 107)⟩,⟨Z1217,Z2665,Z3840,Z1217⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z2959 u123 123) u125 125),Z3959⟩,⟨Z720,Z2089,Z3434,Z4051⟩,⟨(R Z1046 u22 22),Z2354,Z3716,(R Z4137 u112 112)⟩,⟨Z1277,Z2706,Z3876,Z1277⟩⟩,⟨⟨Z518,(R u34 Z1719 34),Z2994,(R Z3978 u79 79)⟩,⟨Z784,(R u98 Z2163 98),Z3505,(R Z4070 u112 112)⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2499,Z3763,Z4161⟩,⟨(R u92 Z1375 92),(R Z2776 u22 22),Z3902,(R u92 Z1375 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
