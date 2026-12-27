import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2568132 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 105565599039546) (lf 141838208024582) (lf 141838208024582)) (lf 12416524425) (lf 126457260597382) (lf 133605898215603)) (node (lf 122887) (lf 132503030849709) (lf 63228026216531) (lf 8658034801)) (node (lf 819738705199775878) (lf 1396146674501828630) (lf 1117012018828214424) (lf 3350935)) (node (lf 2214813711) (lf 68723570860085) (lf 132506789404873) (lf 3309941))) (node (node (node (lf 13355901063) (lf 1785946) (lf 13355901063) (lf 13355901063)) (lf 837765199746654346) (lf 15638012041) (lf 136905641320629)) (node (lf 7674638256168252850316) (lf 8855234388183685070992) (lf 981902380739747986) (lf 3383707)) (node (lf 119309428007061) (lf 66524816023607) (lf 120960977551514) (lf 3457359)) (node (lf 10625612834976674545680) (lf 139100906021021) (lf 15235375275) (lf 3441023))) (node (node (lf 2885902347) (lf 15906349229) (lf 7315628109) (lf 13872528070710125068344)) (node (lf 14161240211) (lf 133602945163411) (lf 16443416725) (lf 3260709)) (node (lf 6107389979) (lf 136901614280857) (lf 1135028616763703452) (lf 3359067)) (node (lf 56628540153895) (lf 1499311) (lf 16980484269) (lf 100065759117336))) (node (node (lf 95118293049483) (lf 1450033) (lf 183623811121166) (lf 14020102025498824900668)) (node (lf 47832447000599) (lf 12685058227) (lf 118211594469526) (lf 3277107)) (node (lf 86322065875085) (lf 1414163272302936090) (lf 128108608413863) (lf 3539303)) (node (lf 1035927981128999046) (lf 869298094524989600) (lf 132506990739664) (lf 131951865233436)))) (node (node (node (node (lf 9799024774) (lf 131953878499386) (lf 9799024774) (lf 9799024774)) (lf 1400875) (lf 7047094345) (lf 133605831098546)) (node (lf 96216999387271) (lf 106114751783057) (lf 12470512453668838203410) (lf 3187075)) (node (lf 31338296188951) (lf 101717107957911) (lf 50033349713947) (lf 3473729)) (node (lf 157232310468622) (lf 68723839311925) (lf 128108608430249) (lf 3408249))) (node (node (node (lf 110510650499207) (lf 138553095848026) (lf 110510650499207) (lf 110510650499207)) (lf 7315234859) (lf 6107521035) (lf 139104933028053)) (node (lf 3422740499) (lf 63225878454323) (lf 7852433491) (lf 3391773)) (node (lf 7969822190145161576596) (lf 66524816023605) (lf 68725718605901) (lf 3162451)) (node (lf 106113677861009) (lf 139101174472877) (lf 15839346858) (lf 85771570872336))) (node (node (lf 10403029131) (lf 26941189349415) (lf 13758980237) (lf 136905641107641)) (node (lf 29139004497941) (lf 1089973376486105234) (lf 1540279456911474758) (lf 3211559)) (node (lf 102814874558603) (lf 136901614182553) (lf 23757373539) (lf 3539291)) (node (lf 56628540137479) (lf 35738222010401) (lf 132507057627309) (lf 119856968712216))) (node (node (lf 112711552868493) (lf 35737416622121) (lf 7583965257) (lf 139104664527037)) (node (lf 3691175943) (lf 12416622741) (lf 66526426882073) (lf 3408183)) (node (lf 121508719730843) (lf 103916399648939) (lf 127558852591782) (lf 3342697)) (node (lf 3825541159) (lf 1745101) (lf 132506722107568) (lf 1425454)))) (node (node (node (node (lf 2617434119) (lf 119859653066816) (lf 2617434119) (lf 2617434119)) (lf 1342104577746755594) (lf 14564270279) (lf 66528306159669)) (node (lf 1187857) (lf 132504104607917) (lf 133605361361107) (lf 3285391)) (node (lf 119307280507029) (lf 100617327796375) (lf 1558295504352788506) (lf 3178821)) (node (lf 2214830105) (lf 95509714830349899516968988) (lf 136904835670185) (lf 3219847))) (node (node (node (lf 110511187435657) (lf 2031736) (lf 110511187435657) (lf 110511187435657)) (lf 11879686315) (lf 13758980235) (lf 1135043461982863540)) (node (lf 5570453523) (lf 11289668611578937106450) (lf 14832804051) (lf 3473695)) (node (lf 1269787) (lf 101717107974297) (lf 121510733455517) (lf 3424599)) (node (lf 160532187676712) (lf 7084401006900703232156) (lf 68727060930637) (lf 105562780467216))) (node (node (lf 11476787339) (lf 1360113478899417126) (lf 15906611405) (lf 136905573990584)) (node (lf 117108257235091) (lf 4094074931) (lf 119311441748167) (lf 3309867)) (node (lf 120409073868939) (lf 1531963) (lf 1892455) (lf 3162467)) (node (lf 100616656707719) (lf 11806492703664571285536) (lf 62129722695729) (lf 136349643374616))) (node (node (lf 1171471) (lf 62126769446959) (lf 132505178546321) (lf 139104597409980)) (node (lf 84023517546404981246148614) (lf 16443154581) (lf 119311441764505) (lf 3522871)) (node (lf 121508719730837) (lf 12550758555) (lf 62129454243913) (lf 3457393)) (node (lf 7046897705) (lf 6912811079) (lf 64329148424243) (lf 105565330604086)))) (node (node (node (node (lf 10134610055) (lf 136352327729216) (lf 10134610055) (lf 10134610055)) (lf 11611234443) (lf 15638077641) (lf 13724936101522781667380)) (node (lf 114910844559497) (lf 132503030800529) (lf 120410953375891) (lf 3449251)) (node (lf 119309428007063) (lf 35737953558581) (lf 120410684874907) (lf 3342661)) (node (lf 4362346521) (lf 103916399665309) (lf 1117020816129196200) (lf 3441021))) (node (node (node (lf 900812294652502150) (lf 138553901154406) (lf 900812294652502150) (lf 900812294652502150)) (lf 12685025453) (lf 5436448843) (lf 2039929)) (node (lf 10403111059) (lf 133602945179827) (lf 16443449557) (lf 3277089)) (node (lf 3959644179) (lf 136901614297257) (lf 139103053717661) (lf 3178841)) (node (lf 12081004712) (lf 1581239) (lf 16980517101) (lf 126453501706256))) (node (node (lf 13624500363) (lf 11879702699) (lf 5436432399) (lf 2072701)) (node (lf 954862087519248530) (lf 7852204085) (lf 972895731106496662) (lf 3506479)) (node (lf 981886983751221386) (lf 32439015923739) (lf 1612345848116068390) (lf 3342691)) (node (lf 127005875298439) (lf 12953559201) (lf 13577380161131920359472) (lf 105563585773596))) (node (node (lf 3154239499) (lf 62126769446929) (lf 131955422724240) (lf 3129472)) (node (lf 118207768879239) (lf 31339772796951) (lf 136903762026649) (lf 3506491)) (node (lf 8117414157133615939724) (lf 35738222026797) (lf 13282160193960348811304) (lf 3473779)) (node (lf 15637749927) (lf 118210990497927) (lf 1666395641519685682) (lf 126456051843126))))) (node (node (node (node (node (lf 1138823) (lf 119859250413626) (lf 1138823) (lf 1138823)) (lf 15637881001) (lf 1646665) (lf 134156727894226)) (node (lf 3154239495) (lf 106114751783081) (lf 50033618214931) (lf 8658034753)) (node (lf 963853893275631750) (lf 1396146674501730326) (lf 1794139) (lf 3375425)) (node (lf 2214780943) (lf 33539064438813) (lf 132506789404841) (lf 3342709))) (node (node (node (lf 13356032135) (lf 126458467762266) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 8560262142083443769480) (lf 139104664576213)) (node (lf 7674638256168252850312) (lf 1466419) (lf 1089988771796639890) (lf 3211543)) (node (lf 119309428007049) (lf 31339772715033) (lf 120410617757850) (lf 3490127)) (node (lf 88521223381137) (lf 106115557138589) (lf 15839543498) (lf 3473791))) (node (node (lf 5033385995) (lf 15906218125) (lf 14027432139) (lf 13872528070709319761976)) (node (lf 14161436819) (lf 133603213598867) (lf 9003002018649834406036) (lf 3309861)) (node (lf 85232590957988797898440714) (lf 106115288604825) (lf 1135028616763637916) (lf 3391835)) (node (lf 30239724199943) (lf 105565600006318) (lf 15906480301) (lf 102264782405656))) (node (node (lf 112710479093899) (lf 35737416622125) (lf 183623408467982) (lf 14020102025498824769596)) (node (lf 3691175955) (lf 12148170901) (lf 1777753) (lf 3309875)) (node (lf 103914386186389) (lf 1414162721943142426) (lf 127558852821190) (lf 3178857)) (node (lf 1035927981531652230) (lf 178126521466952) (lf 132506990739632) (lf 136349911810076)))) (node (node (node (node (lf 1105927) (lf 136351925076026) (lf 1105927) (lf 1105927)) (lf 32438747504683) (lf 7047159881) (lf 2007157)) (node (lf 95667176464522) (lf 132504104607919) (lf 120410953392339) (lf 3195139)) (node (lf 31337759285257) (lf 12416639143) (lf 1558296054712647754) (lf 3506497)) (node (lf 157232310435854) (lf 68723839311917) (lf 136905372803273) (lf 3424633))) (node (node (node (lf 92919001325703) (lf 1884262) (lf 92919001325703) (lf 92919001325703)) (lf 4094042157) (lf 1486237360156401674) (lf 139104933028021)) (node (lf 5570224147) (lf 32439284424723) (lf 6241853525) (lf 3359007)) (node (lf 7969822186296669536392) (lf 66524816023593) (lf 68725718605853) (lf 3293523)) (node (lf 105563922071704) (lf 139101174472861) (lf 129757540335786) (lf 95667175669776))) (node (node (lf 11476770955) (lf 26941189349391) (lf 14832771277) (lf 136904835801273)) (node (lf 46731190542357) (lf 1089973376620322962) (lf 1540279456911474710) (lf 3309863)) (node (lf 120407060603019) (lf 7084382990303170461848) (lf 23757471843) (lf 3244381)) (node (lf 10847144907794660253702) (lf 35737953509409) (lf 139104127393965) (lf 1245208))) (node (node (lf 112711552966797) (lf 26941189333009) (lf 7583965201) (lf 139104664395965)) (node (lf 5838659591) (lf 16443187381) (lf 12691760790363645214744) (lf 3424567)) (node (lf 121506840682637) (lf 103916399648923) (lf 127008761233574) (lf 3244397)) (node (lf 7046766631) (lf 14228750536) (lf 1085497268139327664) (lf 131953073193006)))) (node (node (node (node (lf 9597689991) (lf 1572928) (lf 9597689991) (lf 9597689991)) (lf 11745468587) (lf 15638012103) (lf 68727329415221)) (node (lf 114908697059465) (lf 132503030833297) (lf 120410819158163) (lf 3293443)) (node (lf 101715631349911) (lf 12282290327) (lf 121510733439179) (lf 3195205)) (node (lf 2214830097) (lf 106115557187757) (lf 1117024664621465800) (lf 3375485))) (node (node (node (lf 110512261177481) (lf 2064508) (lf 110512261177481) (lf 110512261177481)) (lf 12684992683) (lf 14698504331) (lf 1117027414004367540)) (node (lf 10134659219) (lf 11289920813158069854226) (lf 16443416787) (lf 3490079)) (node (lf 3959660571) (lf 136901614297269) (lf 139103053766861) (lf 3473751)) (node (lf 1417385) (lf 9298023808194401697964) (lf 68727060930605) (lf 117657408552976))) (node (node (lf 13624270987) (lf 1360113478899417102) (lf 14832738445) (lf 1121530463204868280)) (node (lf 99516339658901) (lf 7852171315) (lf 119311441649815) (lf 3359023)) (node (lf 837755303000948874) (lf 33539064487979) (lf 56631493189671) (lf 3228003)) (node (lf 127005875314855) (lf 11806492703664302850080) (lf 13577380161132188991568) (lf 138548666662936))) (node (node (lf 3154255887) (lf 62125695688721) (lf 131955422757064) (lf 139104597278908)) (node (lf 100615582834835) (lf 9002857885867424759956) (lf 136903762043081) (lf 3211577)) (node (lf 6936696433977169445004) (lf 846779546229620890) (lf 66527500754985) (lf 3482023)) (node (lf 11879653543) (lf 6912925767) (lf 63228563054643) (lf 117659958689846)))) (node (node (node (node (lf 11208351879) (lf 138551351017536) (lf 11208351879) (lf 11208351879)) (lf 12550791339) (lf 14027399305) (lf 13724936103172250435636)) (node (lf 6493974569610265067656) (lf 132504104607889) (lf 133605092909203) (lf 3482023)) (node (lf 119307817394325) (lf 66524279136309) (lf 120960977617098) (lf 3375433)) (node (lf 4362346513) (lf 139100906021045) (lf 1117024664621220008) (lf 3359103))) (node (node (node (lf 1138699) (lf 136355548954736) (lf 1138699) (lf 1138699)) (lf 11879686285) (lf 6241755211) (lf 66528305946681)) (node (lf 12013723795) (lf 102816485367955) (lf 14564368533) (lf 3178789)) (node (lf 6107127827) (lf 136901614297241) (lf 139103053652125) (lf 3211609)) (node (lf 1368103) (lf 1581231) (lf 16175177933) (lf 131951059927056))) (node (node (lf 7453250302387237781643) (lf 11879702695) (lf 5033746447) (lf 68727329366109)) (node (lf 1237015) (lf 7852236853) (lf 118761685926038) (lf 3522863)) (node (lf 1286173) (lf 11584825526706189451290) (lf 1612345298024710182) (lf 3424615)) (node (lf 819750800968704134) (lf 12953526449) (lf 132507057856721) (lf 119857237147676))) (node (node (lf 122891) (lf 91882494649641645356941328) (lf 1728595) (lf 8658067577)) (node (lf 118209782161559) (lf 31339772698647) (lf 136903761928345) (lf 3522875)) (node (lf 8117414155484147122316) (lf 35738222026781) (lf 13282196222757367775272) (lf 3506547)) (node (lf 12416589993) (lf 127007083520135) (lf 1666395090623021106) (lf 131953610063926))))) (node (node (node (node (node (lf 1204359) (lf 1523770) (lf 1204359) (lf 1204359)) (lf 15637749897) (lf 7047028807) (lf 134156727894194)) (node (lf 385039) (lf 97318524493969) (lf 63227757748243) (lf 8657969217)) (node (lf 963870385950048390) (lf 1396146124410372118) (lf 51133398278219) (lf 3408193)) (node (lf 1812127759) (lf 68723570860077) (lf 136904835915977) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 131956025983066) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288703019) (lf 1663051) (lf 139104664576181)) (node (lf 7674638256168252833928) (lf 32439284441139) (lf 1089990970819895442) (lf 3244315)) (node (lf 6789122479188201341064) (lf 66524279136297) (lf 1810525) (lf 3539279)) (node (lf 106113677893785) (lf 139101174472885) (lf 15839543466) (lf 3506559))) (node (node (lf 5033517067) (lf 8707709976289488486540) (lf 14832738507) (lf 136905641238745)) (node (lf 7748434236364146507923) (lf 837769598330101906) (lf 1761367) (lf 3326245)) (node (lf 102814874558611) (lf 136902151184553) (lf 1135028616360984732) (lf 3440987)) (node (lf 56628540203047) (lf 1581121) (lf 139104396091597) (lf 105563317338136))) (node (node (lf 95118293082253) (lf 26941189365777) (lf 1712209) (lf 14020102025498287898684)) (node (lf 5838659603) (lf 16443154611) (lf 66526426882133) (lf 3424565)) (node (lf 103914386186381) (lf 12685107379) (lf 127558852821158) (lf 3211625)) (node (lf 1384489) (lf 1679561) (lf 1085497268139327664) (lf 138548935098396)))) (node (node (node (node (lf 1543626759) (lf 138550948364346) (lf 1543626759) (lf 1543626759)) (lf 32438747488267) (lf 99135754527527676485877768) (lf 68727597867123)) (node (lf 95667176464518) (lf 132503030849681) (lf 133605092925651) (lf 3227907)) (node (lf 84122774184073) (lf 12416639127) (lf 1558296054712647706) (lf 3522881)) (node (lf 157231907782670) (lf 68723839311901) (lf 136905372803241) (lf 3449251))) (node (node (node (lf 110511187370119) (lf 1966192) (lf 110511187370119) (lf 110511187370119)) (lf 7315267629) (lf 14698520779) (lf 136905641074869)) (node (lf 3422773267) (lf 63225878470707) (lf 7852466261) (lf 3408159)) (node (lf 7969822190145161576584) (lf 66524816023577) (lf 12839352759550854397980) (lf 3342675)) (node (lf 105563922071696) (lf 139100905971869) (lf 15168258218) (lf 100065222246416))) (node (node (lf 13624254603) (lf 26941189316623) (lf 15906513101) (lf 136905574121688)) (node (lf 86321931657363) (lf 1482805) (lf 1540279456911376406) (lf 3162411)) (node (lf 120409073885339) (lf 9150449853405433594024) (lf 16309346531) (lf 3318163)) (node (lf 10847144912192706764806) (lf 11806492703664571351088) (lf 1135039063399170220) (lf 126454038577176))) (node (node (lf 918828891648401546) (lf 62125695688745) (lf 12396716465226405969936) (lf 139104127525053)) (node (lf 5838921751) (lf 12685058197) (lf 12691900403601361141784) (lf 3473719)) (node (lf 103914386137229) (lf 12550824107) (lf 1908841) (lf 3285391)) (node (lf 3825606697) (lf 1630279) (lf 1990771) (lf 136351119769646)))) (node (node (node (node (lf 11208302727) (lf 126456722931776) (lf 11208302727) (lf 11208302727)) (lf 102815948431499) (lf 13490512009) (lf 68727597867093)) (node (lf 97316510998665) (lf 106114751733905) (lf 133604958691475) (lf 3326211)) (node (lf 101715094462601) (lf 828762948696850582) (lf 121510733439131) (lf 3227973)) (node (lf 4362346525) (lf 106115557187741) (lf 1117024664621465768) (lf 3391869))) (node (node (node (lf 110512261243017) (lf 131956831289446) (lf 110512261243017) (lf 110512261243017)) (lf 11611234445) (lf 119860459298954) (lf 1135041812513849524)) (node (lf 10403094675) (lf 11289920815357093109778) (lf 14295916693) (lf 3522847)) (node (lf 6107144219) (lf 136902151184567) (lf 121510733389981) (lf 3490135)) (node (lf 1482921) (lf 9298010295745849426076) (lf 1639371844329504812) (lf 119856431841296))) (node (node (lf 11476885643) (lf 1360113478899384334) (lf 15906480269) (lf 136904768684216)) (node (lf 117108525703317) (lf 4094107701) (lf 118211661586583) (lf 3440943)) (node (lf 981886983818403986) (lf 33539064487963) (lf 1612345848116297798) (lf 3260771)) (node (lf 127004935774343) (lf 12953559225) (lf 13577380161132188991536) (lf 100066027552796))) (node (node (lf 139279) (lf 62126769446957) (lf 114912656949392) (lf 139104060407996)) (node (lf 118207768879251) (lf 1499191) (lf 119311441666201) (lf 3359035)) (node (lf 8117288054694580748428) (lf 1548349) (lf 66528037642313) (lf 3391859)) (node (lf 12416524455) (lf 5839052807) (lf 1666395641519816786) (lf 119858981978166)))) (node (node (node (node (lf 13355835527) (lf 119861129461846) (lf 13355835527) (lf 13355835527)) (lf 11745452171) (lf 15638143177) (lf 139104933028083)) (node (lf 7674566190327676371080) (lf 7084346957107568115856) (lf 133605361344659) (lf 3514795)) (node (lf 101715094446217) (lf 35737953558569) (lf 990912328639266970) (lf 3244363)) (node (lf 35736342732825) (lf 103916399599773) (lf 15906660555) (lf 3383707))) (node (node (node (lf 1812062219) (lf 138554572243056) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 6241787981) (lf 13872528070710125199448)) (node (lf 14161207443) (lf 133603213615283) (lf 16443482325) (lf 3195173)) (node (lf 3959644171) (lf 106115288703129) (lf 1135028616763703500) (lf 3293529)) (node (lf 30239724216359) (lf 1532087) (lf 16175177901) (lf 136349106503696))) (node (node (lf 86321394720907) (lf 11745452199) (lf 183623811153990) (lf 68727329235005)) (node (lf 3691192343) (lf 93091568025198314593337364) (lf 972895731106496662) (lf 3244337)) (node (lf 85837127663781805736280084) (lf 1414163272303001642) (lf 128108608643271) (lf 3457383)) (node (lf 1035927981531660455) (lf 12953526433) (lf 132507057856689) (lf 1277980))) (node (node (lf 3154239499) (lf 106114751783085) (lf 50033618231379) (lf 8658067569)) (node (lf 118209782145171) (lf 30239992635415) (lf 1117012018962530504) (lf 3277117)) (node (lf 8117414157133615890572) (lf 68723839311931) (lf 13282196226605859799080) (lf 3539315)) (node (lf 11879653513) (lf 127008023044231) (lf 134706483716307) (lf 136351656640566))))) (node (node (node (node (node (lf 1204363) (lf 126456320278586) (lf 1204363) (lf 1204363)) (lf 8560118009301034123400) (lf 5973352521) (lf 134156727763122)) (node (lf 96216999387275) (lf 132503030849705) (lf 12470404365078758055954) (lf 3162371)) (node (lf 1253401) (lf 12416639155) (lf 51133398278171) (lf 3440961)) (node (lf 157232310468630) (lf 68723570860061) (lf 136904835915945) (lf 3375481))) (node (node (node (lf 84122371432583) (lf 136354072559706) (lf 84122371432583) (lf 84122371432583)) (lf 4094009387) (lf 6107537483) (lf 134706483601589)) (node (lf 1812127763) (lf 63225610018867) (lf 5973385299) (lf 3375389)) (node (lf 7969714099905612644488) (lf 66524279136281) (lf 68725718605909) (lf 3211601)) (node (lf 106113677893777) (lf 106115557073053) (lf 129757540335786) (lf 3539327))) (node (node (lf 9597722763) (lf 1433647) (lf 15906480331) (lf 136905641238713)) (node (lf 1220629) (lf 1089971177462849682) (lf 48934106587159) (lf 3162407)) (node (lf 120407060603027) (lf 136902151184537) (lf 1859683) (lf 3490139)) (node (lf 56628003266567) (lf 35738222010417) (lf 139104396091565) (lf 117657945423896))) (node (node (lf 112710479126669) (lf 62125695688749) (lf 7583965261) (lf 139104664527069)) (node (lf 47832446984211) (lf 12685090997) (lf 66526426882121) (lf 3359031)) (node (lf 121506572230797) (lf 12685107371) (lf 1044962122311188646) (lf 3309929)) (node (lf 3288670247) (lf 1745097) (lf 132506990543024) (lf 105564793733166)))) (node (node (node (node (lf 2617368583) (lf 117660629778496) (lf 2617368583) (lf 2617368583)) (lf 1342097980676988938) (lf 14027399367) (lf 66528306159701)) (node (lf 95667109314694) (lf 106114751766673) (lf 118211795902611) (lf 3260675)) (node (lf 101715094462613) (lf 12282388631) (lf 1558296054712582170) (lf 3547567)) (node (lf 1318945) (lf 95509714816837451367415836) (lf 132506789159081) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 1982578) (lf 92919001391241) (lf 92919001391241)) (lf 7315365933) (lf 120410282221707) (lf 1135043461982863572)) (node (lf 5570256915) (lf 63225610002451) (lf 14564368595) (lf 3440927)) (node (lf 7969822190145161560200) (lf 94298575369917379513745432) (lf 139103053766869) (lf 3408215)) (node (lf 105563922038928) (lf 139100905906333) (lf 1941613) (lf 102264245534736))) (node (node (lf 10403045515) (lf 25841409253391) (lf 14027432077) (lf 136905574121656)) (node (lf 99516071190675) (lf 3825639475) (lf 1540278906820018198) (lf 3244331)) (node (lf 120409073868947) (lf 9150418326558640242840) (lf 16242229475) (lf 3514795)) (node (lf 127005338443943) (lf 11806492703664571351072) (lf 1974385) (lf 131951596797976))) (node (node (lf 918828892453707914) (lf 35737416622097) (lf 132505178579089) (lf 139104597410012)) (node (lf 47832446984199) (lf 16443220149) (lf 136903762043093) (lf 3506487)) (node (lf 121506572181645) (lf 12550824091) (lf 66528037642343) (lf 3375473)) (node (lf 7046832169) (lf 5839069255) (lf 64329148555347) (lf 102266795671606)))) (node (node (node (node (lf 13355786375) (lf 131954281152576) (lf 13355786375) (lf 13355786375)) (lf 12550774955) (lf 14564335817) (lf 68727597867061)) (node (lf 114909770817677) (lf 132504104607913) (lf 133605361377491) (lf 3350935)) (node (lf 119307280507017) (lf 1515577) (lf 121510733373595) (lf 3293509)) (node (lf 2214797329) (lf 139101174472891) (lf 1080992019110232232) (lf 3416479))) (node (node (node (lf 900812294115631238) (lf 136354877866086) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906218155) (lf 1679437) (lf 1135043461982617780)) (node (lf 12013707411) (lf 100617462112403) (lf 14832836821) (lf 3178785)) (node (lf 50031738724379) (lf 101717107875993) (lf 139103053766813) (lf 3539287)) (node (lf 1482925) (lf 1581243) (lf 1639378441399271468) (lf 1179664))) (node (node (lf 13624369291) (lf 1360112928808026126) (lf 8707854109071898132620) (lf 1121530463204868280)) (node (lf 954862087250813074) (lf 3825639445) (lf 118761685926086) (lf 3457327)) (node (lf 981886983818403978) (lf 33539064422427) (lf 1612345848116297766) (lf 3309923)) (node (lf 127005338427527) (lf 12953559217) (lf 13577380161132188794928) (lf 102265050841116))) (node (node (lf 3154255887) (lf 62126769446953) (lf 131955422757008) (lf 1139544861982818492)) (node (lf 100615582834823) (lf 31339772796967) (lf 136903762043033) (lf 3391803)) (node (lf 8117414157133615939732) (lf 35738222026805) (lf 66528037642281) (lf 3424627)) (node (lf 11342766217) (lf 127008023060679) (lf 1666395641519816754) (lf 1490998)))) (node (node (node (node (lf 11208417415) (lf 1753174) (lf 11208417415) (lf 11208417415)) (lf 12550758539) (lf 14564270217) (lf 136905641320661)) (node (lf 7674638247921714299016) (lf 8855301943827497320616) (lf 1089990970954121427) (lf 3547567)) (node (lf 119307280490633) (lf 35737953558553) (lf 120960977617050) (lf 3440975)) (node (lf 35736342700049) (lf 139100906021037) (lf 15906660523) (lf 3408255))) (node (node (node (lf 2885804043) (lf 138555109113976) (lf 2885804043) (lf 2885804043)) (lf 12684992653) (lf 7315529805) (lf 13872528070710125199416)) (node (lf 12013756563) (lf 133602810945683) (lf 14832803989) (lf 3227941)) (node (lf 6107127819) (lf 136902151184565) (lf 995415378645057692) (lf 3342681)) (node (lf 56628003282983) (lf 1532079) (lf 16980484301) (lf 85772107743256))) (node (node (lf 95117487743115) (lf 792729753094504590) (lf 183623811153934) (lf 14020102025498824900700)) (node (lf 5838675991) (lf 12416622771) (lf 118761685827734) (lf 3162419)) (node (lf 121506840682651) (lf 1414163272303001626) (lf 128108608643239) (lf 3506535)) (node (lf 1035923583082487942) (lf 12953460897) (lf 132507057660081) (lf 126454307012636))) (node (node (lf 3154239495) (lf 97318524526737) (lf 63227757764691) (lf 8658067521)) (node (lf 118209782145159) (lf 1396146674501828646) (lf 977398781112287384) (lf 3309885)) (node (lf 2214813719) (lf 33539064504349) (lf 136905372803303) (lf 3277173)) (node (lf 15637815465) (lf 117661167575174) (lf 134706483585203) (lf 138550679928886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21063db82730fd1 0x9e613982790fcd 0x9e43d582710f61 0x1eae20b83ea84f3) (w 0x1c0c355c79d0d55 0x210e3c686d48fcf 0x7142ad82510eb6 0x211641b87fd0fda)) (q (w 0x211e415856f1061 0x61a424c79d0e05 0x1a7c386484b8282 0xf4c34e870a8e1b) (w 0x1e343c5470b8d66 0x18fc426c7070f17 0x504402484f87a6 0x214e2a6856290a3))) (q (q (w 0x1b4a42ac4f507d5 0x15bc31e46d38f3a 0x208c0a0880690af 0x1a843cd867890b3) (w 0x216e3ce87868d43 0x1bd242ec79d0f35 0x1a6c3ae46f58f3a 0x1fb4138884490bf)) (q (w 0x21743c347ed9076 0x1b9a42ec679108b 0x7e42cd46e790b6 0x218622187aa90b7) (w 0x942431c69f0d69 0x17f42d14865838a 0x1b4e369876e90cf 0x19e2434c27107a5)))) (q (q (q (w 0x1a7c3d3486b8f4a 0x1ac235ac6b50cf2 0x137a436c6d70ee6 0x5040c4486f81f2) (w 0x21ce0cd87b690e3 0x1b7a43ac2c30011 0xacc35d86df8f1e 0xc8417f48778362)) (q (w 0x21ee175863690f3 0x21f6207841709bd 0xb1243fc86d0311 0x8dc338488185be) (w 0x1bd438148838466 0x221e0d28812910b 0x1c52444c5b90bc1 0x14b41f1874b0f0a))) (q (q (w 0x1c5627b86548a5b 0x168a3a5c61d0c0d 0x1f9c0c5488b8b72 0xe54406488d87a2) (w 0xe84400488f9036 0x1932447c88f0756 0x1dcc39048918b16 0x1c8e3a787228e43)) (q (w 0x1a6437546d98db2 0x1e543cb87048d33 0x51c0a580089127 0x1d063ce8740912b) (w 0x1ab437bc7970ded 0x225e33f88328f3b 0x1a5c38c4887910e 0x19e244cc6c507c6))))) (q (q (q (q (w 0x13c442a47a18f42 0x226e24b84d690ab 0x95444ec69b0dad 0x1c0aa489f8e12) (w 0x2134320415582ae 0x2286151835e82af 0x1acc181869d0ddd 0x1cc63c687309147)) (q (w 0x229e26688a58d5e 0x412454c6990d5d 0x1b5412a48ab8172 0x1b5c3b987a2915b) (w 0x22be12a86d78cf2 0x95436dc69f0db5 0x22ce29983ea9163 0x1aca45ac7970f29))) (q (q (w 0x13dc328469d8d3a 0x204c19088308d67 0x1a4437048b78fee 0xf8a348c6c1056a) (w 0x1a5c36248b98e22 0x2f428f46978362 0x22ee30e86508d8b 0x2210dc21b0b51)) (q (w 0x1bdc37448bd817e 0x169245fc30506be 0x227c1e848c18a9a 0x230e3cb8742913f) (w 0x1874326472f8e5e 0x1a043428818918b 0x232639086b0918f 0x19ec41848cb88c2)))) (q (q (q (w 0x233e3408830919b 0x20c2468c5c50bcd 0x1baa469c8130d06 0x5c406c46eb9086) (w 0x1f9225fc2ed097e 0x1e6a421c37d06f6 0x1e6e33c83d11092 0x5d2385c70b0315)) (q (w 0x4d441048498a6a 0x21b40c548d58fba 0xebc0bd48d784aa 0x123c26d48d98a76) (w 0x7e42f448db89e2 0x10642cc48dd83e6 0x1e9246fc5e70bc6 0x1ad40c547a58e9e))) (q (q (w 0x233e467882c91c3 0x238e20b841d0bd1 0x16a2472c69b0ee1 0x14ac41048e780ae) (w 0x108a474c7dd1066 0x9042d448eb8b02 0x11342e648ed8466 0x6cc0db834e91df)) (q (w 0x23c623d8522869f 0x26a3bbc78d0eed 0x1362479c04b00a2 0x6dc1a648f58916) (w 0x7ec14e48f78366 0x23ee0fa81dc91f3 0x208a449c893079d 0x1ba247ec7f5038a)))))) (q (q (q (q (q (w 0x108a47fc7750f2e 0x1e1c32149018406 0x197c45a87889207 0x1bac12b47898c7e) (w 0x24163c786868dd7 0x241e0d880010d76 0xc023bac7970ee9 0xda484c5f711fe)) (q (w 0x1a1c000490b883e 0x18342fc46878d12 0xc0c37386428d13 0xc7c19087d08dcf) (w 0x1a7e34f86fa921b 0x1bb237dc1c50ab5 0x15c2d6490f8d36 0x106423a491180aa))) (q (q (w 0x16b2489c5e30bce 0x169248ac05100a6 0x1a6c38449178b72 0xdd4339469b8ee2) (w 0x16e433747098c16 0x22ce29788b29233 0x12e4319491b8a36 0x215407a84d8923b)) (q (w 0x24863058672923f 0x19ba491c14f0a3d 0x1d72492c67505de 0xab41af475d921e) (w 0x249e25984a2921f 0x1782494c69f06b9 0x1b4c129492b8b02 0x24b60e282fe8da7)))) (q (q (q (w 0x1ca2497c4bd0ce9 0x15b42aa47298f1e 0x1fac13787ba9263 0x24d612382711267) (w 0x2062499c2791265 0x125c2914937864e 0x1d6e3c6875a9273 0xfaa49dc3870fb1)) (q (w 0x7fc2cc493d896e 0xfaa49fc5e10bce 0x10441f549418972 0x25162d785a89287) (w 0x18d24a3c4b107d5 0x2526326865505d6 0xc0a4a5c4e90c81 0x165a3aec5590eba))) (q (q (w 0x253632686510406 0x175a4a7c4330a45 0x241438846d38da6 0x241a388c3e30002) (w 0x18da482c2a50556 0x254e335895185de 0x255603083a702e5 0x6c24abc5470c09)) (q (w 0x12e433748999132 0xce01983ea92b3 0x150a4adc41107fd 0x136a2a0c54107d2) (w 0x10b42904543892e 0x2154437495d8a66 0x257e25e860290df 0x19324b0c4910a3e))))) (q (q (q (q (w 0x19424b1c59109e6 0x136a4b2c64d0406 0x6c24b3c4e10822 0x111428f46918d22) (w 0x1e5c35649698a46 0xd7c3ce818892d7 0x19024b6c37d0336 0x1834422c679108a)) (q (w 0x25c6461879e92df 0x25ce21384290e21 0x25d620c840f0ad1 0x19ba4bbc54d0c05) (w 0x22a40c549798482 0x55c1e7497b8602 0xa5c2f141578d06 0x25fe2bf85e892fb))) (q (q (w 0x1c423a1c96b0e85 0x17a24b5c48308fa 0x4cc0c349818ada 0x28400980389307) (w 0x1d3c3bd4039814a 0x168a4c2c7470bea 0xa8c30349878b7e 0x229c0c349898c16)) (q (w 0x262e02e805a914f 0x1cd24c6c1f303bd 0x13343d2c6790f4a 0x264635a884a931f) (w 0x13724c9c79f0cf1 0x1e5c3cf44dd8802 0x197c3cac6790f2a 0x1c6638c83e28cbf)))) (q (q (q (w 0x19323cfc0270249 0x1d3c39a49958bb6 0x265e076898e8e6b 0x266616280070441) (w 0xd8c4cdc69f0f4d 0x100426b499d8cf2 0x1bc638786f0933f 0x1c3e33c83010f4e)) (q (w 0x268626b802109b5 0xc124d1c0ed0601 0x26844cf49a58de2 0xce619c8654933f) (w 0x19e242ec85d10ad 0x1dc43b987a38f46 0x1dce07681868ee3 0x19524d3c56f0aa9))) (q (q (w 0x26a62c3856503ea 0x15924d5c3070c09 0x18124d6c58703a6 0xffa4d7c6210572) (w 0x158c4d8c5650046 0x158c42d856a9367 0x26d62bf864c90b7 0x16a24dbc61d0cdd)) (q (w 0x165a4dcc209084a 0x151c2aa49bb83f2 0x26fe0a0850e937b 0x146a38bc71707c5) (w 0xb9431b49c1885a 0x267a4e1c6030c12 0x13e432849c589de 0x1d1e3a78746938f))))))) (q (q (q (q (q (q (w 0x19e23a7c1510a45 0xc21a499b9336 0x272e06a84c29393 0x19ba4cdc99b06bd) (w 0x16421a49cd8a5e 0x14324e7c5a50b46 0x178a4b8c67912e2 0x8cc11049d18ada)) (q (w 0x17824eac36913a7 0x1d40c449d78afe 0x276e18f83d293b3 0x277603a88cb0311) (w 0x24ca4efc3350ca1 0x12f44a94933878a 0x2786342882c92a7 0x236a42bc68110ad))) (q (q (w 0x1ac46c48db81ea 0x1a4e349800091b3 0x234ac6950001 0x1a34000468b8d16) (w 0x634780008d1b 0x6c2347c6bb0361 0x1afc0d846bb8d7a 0x1afe36081b08d7b)) (q (w 0xb720d8c6c30361 0x1c4c1f142dd8dca 0x103638d840c87c7 0x1aa233cc7a70cf1) (w 0x1e3416e46a98f2e 0x1b063c7875085bb 0x1b32361c78f0d8d 0x1e4434546c78f1e)))) (q (q (q (w 0x1aee3c886ba8d17 0x1d4a1f1c79107c5 0x1e1434646cd8f0a 0x1af63c286bc8d1b) (w 0x2372c76d0ea9 0x1db435f40018eda 0x1c4e3a6872a8d7f 0x1a4a38dc74d0e79)) (q (w 0x1d3438b46938e9a 0x1a5638086948e2f 0x1c5a380c05511cd 0x1282395c4e709ca) (w 0x1cf6061800907fa 0x18fa184c3091101 0x1e1c2ea8661078e 0x264c35088e5116a))) (q (q (w 0x540ef474d8f46 0x77e1bd83ce802b 0x1c0a3a8c4510bcd 0x1a4c37147538d42) (w 0x1d56258895e8dc7 0x1db630284b30c11 0x118c3c2c8c90311 0xe2e1c586968f1b)) (q (w 0x1c423c7c61f1369 0x264a3c8c3f507de 0x30c25047979186 0x1d4e3a983d28f4f) (w 0x181a473c6950e59 0x278e151895f88f6 0x255a4f2c32b10ed 0x11ec28f49578546))))) (q (q (q (q (w 0x1a740c349e78262 0x1c341e749e990d6 0x27b61d0867293d7 0x25ca4f7c2370b99) (w 0x27c61fa83ef87de 0x27ce2a3860b0be9 0x15e24fac5b9139d 0x22623b2c6bb0eca)) (q (w 0x19ba44cc5b30b62 0x109428d49f78c52 0x11ec26d49f988f6 0xf4c34d85d893f7) (w 0x27f617786748d37 0x142a4ffc2ef0c65 0x2d406b4985930a 0x138206bc17d02f2))) (q (q (w 0x27fc33a4a01803a 0x11142d149ff8cde 0x14e429d83ea9407 0x272a503c675140b) (w 0x25624e5c623091a 0x2f42524959896e 0xfdc504c4df09ae 0x28363b585b49417)) (q (w 0xfdc507c5810ac5 0x282e1f38a0a9423 0x273a509c3f70ac5 0x15345084a1587ca) (w 0x104c20785e09423 0x179c20c85e2942f 0x286e2a689c29433 0x186250ec54d0b45)))) (q (q (q (w 0x180a50fc64305b2 0x18f2510c623091a 0x3ec26f4a1f943e 0x10f421d845c9447) (w 0x289621985208877 0x10b42d14a278296 0xe8c0dc4a298b76 0x28b607c84e09457)) (q (w 0xf82517c4490139 0x1a5c3b44a318536 0x28d630589189467 0x81a512c1511449) (w 0x104c2b24a37805e 0x16e433a4a398ad6 0x287422289ce9477 0xff426f4a3d8a9a))) (q (q (w 0x290650b84d6947f 0x290e20b841d1111 0x24e2520c5b91482 0xaf43024a458866) (w 0x17f43384a478c4a 0x3042514a49939e 0x4c44504a4b8a42 0x1e6a450c51f0c0e)) (q (w 0x3ac4b94a4d86fa 0x29461f984c8949f 0x226419582770799 0x199433186170c2a) (w 0x168c10b85cc8c2b 0x16c42e948998b5a 0x36c4fd4a5388ce 0x295623d85f893f7)))))) (q (q (q (q (q (w 0x153a52bc4250a41 0x16e444489cf0b02 0x4bc05980d894b3 0x1c241e74a5b825a) (w 0x14c41f54709908a 0x11444f74a5d8a6a 0x83a4f7c5a30b5a 0x222252fc6bd0d9e)) (q (w 0x8c0ed4a618b16 0x137a531c5650ac6 0x298a532c3f709e6 0x15944d486550616) (w 0x16ec23785e094cf 0x121407284ce94d3 0x29b62c583ea94d7 0x13bc1f54a6f9292))) (q (q (w 0x1541104a7189e6 0x168c2d685c314e7 0x284e2c28a1294eb 0x29de2b184111365) (w 0x29e627d84f907d5 0x26d453dc4bd1291 0x112c3d54a7d8afe 0x162c4a447ab896e)) (q (w 0x292c28d4a7f87ce 0x2a0617381b89497 0x2a0e2e088ed0ce9 0x2a162d487010441) (w 0xf3a543c3470ca9 0x51c28f4a8986fa 0x2a361be83d09517 0x193a547c57f14cd)))) (q (q (q (w 0x261a548c62b0666 0xe6c3394987885a 0x1c404f4a938c56 0xf9c20c8948952b) (w 0x1e843bb85f4952f 0x2a6e19986509533 0x19d254ec2ef0c69 0x2a862e08a9f875e)) (q (w 0x16342f181fb0ca9 0xbc0964aa38b72 0x2a9e118829c954b 0x2942554c4250b55) (w 0x2a6a3d2c7a50902 0x224c3314a9b8c42 0x2aae24e86089127 0x17aa556c8b3136d))) (q (q (w 0x2ac62e48aaf8526 0x146a559c0dd030d 0x26da55ac451088e 0x2ad45384ab78a66) (w 0x112c1f54ab9892e 0x188415e86069577 0x29c455c8ab6957b 0x299e2a68a66956f)) (q (w 0x14fa55cc0650135 0x18744db86710742 0x2b062e38670957f 0x22cc1f585c5136d) (w 0x1e9c3024ac38922 0x151c2d547a78c06 0x2b1e2a68a12958b 0xfaa564c1ff0b2d))))) (q (q (q (q (w 0x8dc1104acb8b76 0x2b3e3168650959b 0x19c2568c4b307d5 0x27dc1f54ad38b82) (w 0x297429049f79166 0x184c15385f695ab 0x2b5e06880c48c27 0x14fa56cc60d0cc5)) (q (w 0x9dc34b4adb87ce 0x7042ab4add84ea 0x3b40c541c18ae6 0x2b7e222893c8ae7) (w 0x1234570c61f0c05 0x12740a7852295c7 0x299e2bf8a66829f 0x16e4521895907d5))) (q (q (w 0x2b960fd85e892b3 0x13f61f283e909f9 0x25f2573c2e10589 0x11144a34ae98b06) (w 0x2bae15185fa928f 0x2a2a38bc7170f01 0x12bc2524781893a 0x158c20e885a9517)) (q (w 0x1dee39a877a95db 0x2bbe1f485c513fd 0x2bc62c383490ca9 0x55a579c4810995) (w 0x18ac32841578c1a 0x2bde315867095eb 0x2be633787ab0c99 0x19ca57dc0dd12f5)))) (q (q (q (w 0x18943384afd8c4a 0x2c0634f836095ff 0x2c0e1f584510bc1 0x1782582c3450ca9) (w 0x2c1e2e2866f0c8a 0x193c584c4b90c69 0x2c362a385569617 0x2c3e20e81ff0b35)) (q (w 0x1432588c44900d9 0x153442d4b13826e 0x2c5e45b863e962b 0x2c6600f80bd0011) (w 0x2c6e34786c70421 0x16b258ec32d0ff9 0x4f434a4b1f8a9a 0xe241e74b218272))) (q (q (w 0x9a43474b238652 0x4fc3494b2584c6 0x11bc4684b278276 0x98c13481b091a3) (w 0x12e425786029653 0x1282596c54d1657 0x30428d4b2f895e 0x1c5c50f4b318a42)) (q (w 0x2cce1d38a2a8e2f 0x2d60bc80b502f9 0x29410284210071 0x8e411e86748073) (w 0x2cde20e83ea966b 0x2ce62a68b2d14ee 0x2cee15e86210c09 0x6e259ec2390bcd)))))))) (q (q (q (q (q (q (q (w 0x2d0619e8b3f8686 0x1f2a5a1c1350311 0xc7c45b8b4589ee 0x2d26459851e968f) (w 0xb1a53dca7b0c99 0x23fc1814b4b85ca 0x195430583170bea 0x2c6426f48ff8c9a)) (q (w 0xa0446f4b4d89ae 0x110c23a4b4f8366 0xfac25b851e96a3 0x2d5654584de96a7) (w 0x2aea5abc0bb0011 0x2aee29185210962 0x180c5acc2e50589 0x10442004b5b8c12))) (q (q (w 0x18225aec4e109b6 0xb943044b5f892e 0x241a5b0c4970c06 0xb143044b63844e) (w 0x2d4a5b0c49716c2 0x7e40ed4b5392d2 0x4a20fcc5630ad6 0x2d1c3fb4b65819a)) (q (w 0x2d9e22885cc968f 0x2b362d68acd0b45 0x2d4e26d896716a5 0x25d25b4c3f707d5) (w 0x6fc4834b6b8376 0x114429f41bf838e 0x1eba5b6c6730ce2 0xab42fc4b6f84e6)))) (q (q (q (w 0x2516212894496e3 0x9425b9c7750bf1 0xab417f4b758db6 0x276e13889da96ef) (w 0x2de620e841309bd 0x2a725bdc1c50a91 0x11442d54a9d8cd6 0x15aa5bec42d0a42)) (q (w 0x137a5bfc01b003a 0x7144154b8187ee 0xfac2488b489707 0x2e1e2bf8564970b) (w 0xd724c0c4651301 0x2b2a5c4c2a50702 0x24c43264acb91c6 0x16942e081b89717))) (q (q (w 0x259444082df06da 0x29c43d34b8d8ca2 0xd942d686730a26 0x1874301860506da) (w 0x220459b864e971f 0x30c5c68b8f1723 0x2e3630e86050c06 0xb842d583690589)) (q (w 0x16fc3378671088a 0x17041cf867086d3 0x259444082df0372 0x2cac5c645ab8ca2) (w 0x180c06183690b56 0x17321b4c61d0c0a 0xd2c0d981fb0bd2 0xfac430841d0c9e))))) (q (q (q (q (w 0xedc2d285ad14f2 0xda45c8836d1676 0x2cac30286030186 0x169422385ac8b57) (w 0x20f403a896c9677 0x25b63dd8809102e 0x13fa4eec46b13b9 0x8840eb856b07fa)) (q (w 0xdb416281b70012 0x13441ff4b8d8186 0x2e3e001821d03f2 0x27743d989970f59) (w 0x4940c7896d110e 0x220427182a3171a 0xff401083ed05c6 0x2dfc12c8017013e))) (q (q (w 0x1cf429081530262 0x88400481d70ad6 0x30c1b682c5036e 0x165c5c782210776) (w 0x113422384550b76 0x6dc0da83e508a2 0x30c59d836d058a 0x179c2b585968e7b)) (q (w 0x884268825904ba 0x10b421884430f4e 0x6dc327873d0b46 0xdb41628881036a) (w 0xda42d583e51676 0x2cac30286030186 0x1cf604288e08b57 0x22323d9cb830fed)))) (q (q (q (w 0x19f41c6827101da 0x20cc3ee8813103e 0x132a443c82d0fee 0x19c052496d81da) (w 0x2e0e49687e893bb 0x16925c6c0dd0e15 0xffc0fc4b8f8b7a 0x12441df84350006)) (q (w 0x2e3c4a683eb15c6 0x220410b85ad1676 0x259432882df0372 0x181430180c30b56) (w 0x21ce439881295c7 0x221a5c8c18f014a 0x22c012810f02f6 0x68c4434025810a))) (q (q (w 0x9404f80a500e2 0xd2c5c888fb0fd2 0x10cc1df83b70012 0x22043d385190a26) (w 0x181416f86030186 0x19fc342883c804b 0x2e4440989330e16 0x44c05287e9010a)) (q (w 0xedc5bc834b01b6 0x10642108317077e 0x104c2108419004a 0x8f457183e70b0a) (w 0x16b42d282410486 0x220410b8b8f06d2 0x259432882df0372 0x180c06185ab0c9a)))))) (q (q (q (q (q (w 0x24a433c40258c0a 0x12c4252411386fa 0x12f431945ab8a2a 0x21ea3d3c6750ce2) (w 0xffa41ec6050eda 0x15342b548879472 0x20541f9880e91f7 0x24a62a68564901f)) (q (w 0x1282499c3ed0ad5 0x24bc3194ae38962 0x2e4e0168126925f 0x16925a7c5c7169d) (w 0x2e5e1098b958b82 0x292318c92f0c61 0x16e42f1406980d2 0x2e6624d8b5c925f))) (q (q (w 0x1ba5cdc61d0ce1 0x2e7604d80a3089e 0x16a24afc60b12bd 0x176c2394b9f8412) (w 0x14fa5d0c44d0832 0x12f4502844b1166 0x2e962de85a89747 0x193c328841d1375)) (q (w 0xf9c4dd8654974f 0x26ee5d386350972 0x11de23b83e508f1 0x175223cc3e908e9) (w 0x103c46e4ba78ade 0x23762c785650ac6 0x6a45d4c031024d 0x7d40f983e09757)))) (q (q (q (w 0x2ebe3b683ea975b 0x27f62dc89fd1231 0x2e8e3388ba30ce9 0x2cf25d8c57f0bc5) (w 0x15c0a94b3d8b8e 0x18ac1cd86709767 0x2ede2dc8670976b 0xfaa5dcc62b0cdd)) (q (w 0x142004bbb88e2 0x19ca5dec4a51412 0x26ac0124bbf875a 0x104442949ab8a9a) (w 0x161c2b24bc1883a 0x84c2cd8a629787 0x1b6412a4bc58366 0x181415c8024978f))) (q (q (w 0x16ec2c083ea9793 0x2f362c283ea9797 0x20ca5e7c05702b1 0x225c4094bd1919a) (w 0xcd619a8654912f 0x2f4e41884e90f95 0xb942ff80c30591 0xb965e9881e8187)) (q (w 0x2f4e26b8413133d 0x2f5623d87471625 0x2f5e01580f90259 0x180c05d830f16b1) (w 0x1db4595848d09b6 0x193c25c8aca861f 0x1dec2fd4acb8caa 0x2aca3bdc48115e6))))) (q (q (q (q (w 0x104c32a4ab38322 0x105401b4b5989ae 0x2f6e3128bbe97b3 0x4ba5eec5bf0ce9) (w 0x11344a04bdf81a6 0x105c3d58ba30ce6 0x1074210812e9283 0xfa427f45998b32)) (q (w 0x12f454e4be187ca 0x16ae06085aa953b 0x1fda588c04d1621 0x188c4e64be38772) (w 0x2a3633f8a8c939b 0x2b62558c46f1561 0x84c5d24ad98cf6 0x272e27889ca8427))) (q (q (w 0x2d1a591c67b1645 0x13cc5ac4b47878a 0x2176340885c96b3 0x224a4b7c67b12dd) (w 0x19ec3a648938cfe 0x22c001808c8e9b 0x23629c89ca8117 0x276a4e5c67d14a5)) (q (w 0xf9452c49db8d0a 0x293633f8a4c94a7 0x1812089c67f0225 0x280252cc76d0c6e) (w 0x140a94a018032 0x15344d84be58006 0xfcc2ac49b190a6 0x2fa6221843497cf)))) (q (q (q (w 0x166a5f5c40109bd 0xcba5f6c5651472 0x882197c6bb0de6 0x1aee2d285a300b2) (w 0x287402c82310441 0x28cc2bd46f39182 0x28ce177864e8af7 0x1732235c46b0f6d)) (q (w 0x15aa5f7c5a51676 0x2e40804887910e 0x171c3188ac097e3 0x2fd6259863497e7) (w 0x1ff237ec6bf0df9 0x15bc31f4bf78c1a 0x2fee24b860297f3 0x14825fec4971341))) (q (q (w 0x10cc3a74bff829a 0x1384208893c8e9f 0x12dc3284c0189b6 0x105c32a4c038c52) (w 0x1e5456c4c058832 0x257c3314c078cf6 0x1d1c3c9895f8a1a 0x1952604c86b0d42)) (q (w 0x161c605c64f1612 0x3843734c0d868a 0x193a274c32709d2 0xab418046e7868a) (w 0x304619f81b8981f 0x118a373c64f0dce 0x24e2609c86b0e46 0x19ca60ac05500b2))))))) (q (q (q (q (q (q (w 0x1634497497992f2 0x25042f44c17852e 0x2e8c2f34c198caa 0x18a41f585c51837) (w 0x306660c858b176e 0x21c460ec1330fb5 0x15fc5314c1f8312 0x2edc31581b89843)) (q (w 0x306660c8291182e 0x308e1d283a90371 0x1ddc3574c199832 0x305c60c4c258bee) (w 0x306630e864e982f 0x19c260ec1411839 0xd146084c27872e 0x191c4974c29982e))) (q (q (w 0x3b406e87c69857 0x305c61586708f8f 0x16e461483a90522 0x1d760e2875c982f) (w 0x5f40bb804900d9 0x30ae09a87d69853 0x1f1c3e080df0fe5 0x71406e87cc8f8f)) (q (w 0x65e0cb87b68fe7 0x30b6129886d10e1 0x1b6612986d908bd 0x19e2616c0731859) (w 0x125c5a94b7596ea 0x104c20e889a96a7 0x103c20b889a985f 0x226c2ae8bd29863)))) (q (q (q (w 0x30bc1f58adf0eaa 0x125c28f89691272 0x30d633e87a29867 0xfcc61bc08508c5) (w 0x30ee07683029873 0x954128803f16c5 0x2ace0998ab2987b 0x255a61fcb5709b5)) (q (w 0x18fc43c85570c16 0x255e3c586990eb6 0xf425cac2171729 0x10b42d44c4184e2) (w 0x311615583049887 0x6c2623c4550b99 0x22624c1e905b2 0x313607a8c4b81f2))) (q (q (w 0x402627c5871609 0x1c00183410666 0x225c31588d298a3 0x315604288d698a7) (w 0x1c2a62bc4b90c5d 0x2dc262cc26f00e6 0x24c01b4b718902 0x9e440b40938836)) (q (w 0x7ec14f4279926a 0x1a14341883a926b 0x2740fe829e98b7 0xc843a94c5d8142) (w 0x31861f9846098bf 0x1e0a1c5c3890715 0x10cc2d64c6395ba 0x319e00881ca98cb))))) (q (q (q (q (w 0x248a634c08504a9 0x2dfc1ff4923893a 0x1a1a635ca390ad6 0x15fc3274c6d827a) (w 0x2f0e0e78bc298df 0x19e2506c6bd1419 0x16ec6214b019602 0x18243b684a09887)) (q (w 0x22d4461895e98e3 0x188419f865092bf 0x31d6074868698e7 0x41263bc583125d) (w 0x28644594c79819a 0x186e254861a98f7 0x1692361c6c30d1d 0x1d642a44c7d8466))) (q (q (w 0x3206099835e98ff 0x5f252ac60b14a9 0x187433944bb8976 0x2fe63408bf89907) (w 0x2762642ca191835 0x9c452649d98d6a 0x156c202857c990f 0x11441f544058aae)) (q (w 0xc122adc5e711c6 0x31b22bec257030a 0x32263478c6d8272 0x15f41c281c3037a) (w 0x1b6c4ce835d1712 0x2e2633c869f0de2 0x241263ac0e318e9 0x82c10681c3037a)))) (q (q (q (w 0x323616986629917 0x17ea647c54d06d1 0x1e0c2a485f70c36 0x186e34786970d82) (w 0x25d44954783837a 0x152430885f692eb 0x1a4a648c7570362 0x942649c07f00f2)) (q (w 0x16e42f34c958416 0x156e25b855a992f 0x221a64cc86d04a5 0x8f42d44c9b8a9a) (w 0x17245364c9d8462 0x2eea64fc5e70bd2 0x328664f8bbb88de 0xa64651c2930371))) (q (q (w 0xbac1738670994b 0x32a651489f6994f 0x22ec60c841d1591 0x320c20e8a049593) (w 0x4aa655c8bb1832 0x6ec18a4cad8062 0x24aa657c0db04aa 0x12b430c4cb188e2)) (q (w 0x15a230cc63f0c86 0x32c450346438822 0x161427d8654940f 0x1da42024cb38676) (w 0x32d61f88554880b 0x2f7a65bc08510e1 0x2b2c2f14cb98662 0x32ee19087d49597)))))) (q (q (q (q (q (w 0x50a15ac6e30569 0x95a0a1c68d0d4a 0xad2352c18b10da 0x1bf41c740ad815a) (w 0xe3e025817a856b 0x2ca22e1c5c30b51 0xfcc37d46e38632 0x32f618c868e8dfb)) (q (w 0x17fe2ff86010049 0x32fe12082391761 0x1fa2660c2170b85 0x1b441084cc38e7a) (w 0x331e2108036998b 0x20b2664c5870ad1 0x107427f4ccb8cfa 0x3336328864f096e))) (q (q (w 0x2c764868b1d0f81 0x24de48689370f89 0x62a667c217171d 0x9c43cd4cd1810a) (w 0x33561a0865099a7 0x1dc42ec4cd78c56 0x22be0e288ae8ee3 0x1a8a66cc1f314c5)) (q (w 0x17e2078c0f10d16 0x10cc2d446a39242 0x336e22584749243 0x2f1e0e28bc718c1) (w 0x195266ec2a31335 0x3b43fa4cdf8afe 0x82412b481d903a 0x338e34e8b4299c3)))) (q (q (q (w 0x5e2672c3410371 0x140ac4ce780ca 0x5043f74ce98006 0x33b6033817499d7) (w 0x2f3a677c3af19cd 0x4925e7c457016a 0xcdc5524cf181a6 0x33d62dc8c8499e7)) (q (w 0xf3a36bc6d704ad 0xebc5cd46e38dc6 0x34c0944cf78b82 0x1a0c1388c5e99f3) (w 0x5240a2800899f7 0x33fe00f812c99fb 0x272375c6eb0609 0x1a146694d0180ba))) (q (q (w 0x340e2de824499a7 0x340a499c5471265 0x5e2681c065042e 0xab44cd4bcf979e) (w 0x19c422886729a0b 0xd0431086509a0f 0x2f9e0e28be69a13 0x4a265dccbb0fc5)) (q (w 0x17ea685c4f901aa 0x52686c2ad0902 0x8fc0ba401583ee 0xd240dc423f8766) (w 0x223e44787d89a1f 0x1c42688c6210c9d 0x8c40dc447f88fe 0x2fca68ac1ff1a27))))) (q (q (q (q (w 0x14242fd4d178752 0x34660ed8bec8a13 0x202268dc8711019 0x16bc3694b6f96de) (w 0x64c3ee46d38412 0x347e21980089a3b 0x2ba2690cccd0ce5 0xfcc41a4d238b72)) (q (w 0x209c0a0880a9a4b 0x34a603b87b49a4f 0x1ed4694827304a9 0xa3c1f04d29904a) (w 0x6dc68b4d2b834e 0x34b62dc86ba9a2f 0x1484291860113dd 0x34c659589c29a5f))) (q (q (w 0x20a2699c44500b5 0xe9c6954d1b9a36 0x20340a088289a57 0x1ed40a087ae9a6b) (w 0x1ebe0c5818700e6 0x22c269bc3e90a01 0x69c1f048b184c2 0x87c2d64d39872a)) (q (w 0x240e35089029a77 0x240a569c3a915a5 0x99c0d84d3d8ade 0x84269895a9a7f) (w 0x69459983e089a7 0x1f5c09a880292b7 0xcbe0f8832e9a83 0x1dc26a1c08f0141)))) (q (q (q (w 0x212c3ed4d458ade 0x7fc2b247db9306 0x21fc1294d4783a6 0x10b44f78a4a90ff) (w 0x6941f04d4987d2 0x4c0494d4b872a 0x24e1218c468027 0x345a13cc24704f1)) (q (w 0x6d46064c47982e 0x21a63428868981b 0x340a5d3c681174d 0x6dc5f94d038526) (w 0x31660cd8c5897e7 0x340a30ac6850c29 0x105c54b4d03873a 0x317e3418c5e952f))) (q (q (w 0x3522650c2931941 0xf9c23c4d179452 0x280400e8b5488f3 0x8de11b81b896ab) (w 0x2fba4c1c1911305 0x34743db4d498482 0x35360c887dc9a3b 0x1d041af89e31625)) (q (w 0x125c28d47418dea 0x32061c38c809a9f 0x29126a8cad30371 0x1740d54a458296) (w 0x95a6a9c0a3013e 0x68c0924d55810a 0xeb40dc4d57819a 0x281467781771ab3))))))))) (q (q (q (q (q (q (q (q (w 0x356e066802f0062 0x319230ccc630c31 0x12343034c63843a 0x35760d1817298cb) (w 0x4926afc5370a3d 0x272485c1291216 0xb8c0bd4d618062 0x2aae1608aaa9ac7)) (q (w 0x12941f384af17d5 0x8cc5f94beb96ba 0x10d26b2cd2d122e 0xf043f44d67888a) (w 0x1a8438187089ad3 0x245c1198d2c8e13 0x31ee3368c7a9ad7 0x108a43dc4bd10f5))) (q (q (w 0x21da019c58f0066 0x6bc6144877844a 0x35b617383b0835f 0x35be05f80c10c11) (w 0x14f26b8c4b7133d 0x121423f4d738eaa 0x35d607e8b5288ff 0x31925aac00516a9)) (q (w 0x126c3044c658c46 0x135429142c18582 0x104e20984009aef 0x27ba6bcc2910371) (w 0x35ee3aa89c3128e 0x1fec41a81c510f1 0x2da444d47eb8fd6 0x35fe2bf8a769afb)))) (q (q (q (w 0x1fc26c0c40f09ad 0x6426f4937926e 0x19f441d4d83803a 0x6543d44d858cf6) (w 0x50428647a98336 0x36260cb87ca9b0f 0x1f126c5c085115d 0x1efa6c6c7d90322)) (q (w 0x337460447bf8332 0xf941f3853c9813 0x363e31089b499bb 0x67e3e5819f0f6d) (w 0x35ca36bc1c50dad 0x35ce51e854d08a2 0x267a6c8c1411811 0x264c4618d8708f6))) (q (q (w 0x364e6b98cdd0a4a 0x112c3a84d95912e 0x36566ca88208ea3 0x24fa6cbc7971b0d) (w 0x1d426ccc44b08a2 0x6e46cdc445193a 0xcd425e858d0a7a 0x1d4219ac9df1536)) (q (w 0x361c29e87491162 0x11ec2588085038a 0x1fdc1dd899f0fd2 0x364c466882b066a) (w 0x365466e85251ae6 0x1405d84dc866b 0x22c614d875089bb 0xce219ac3351041))))) (q (q (q (q (w 0x137444043398b1a 0x12f430389df0ca2 0xcd441944dd8962 0xe1c09b8c08866b) (w 0x277e1be8812919b 0x11ec6c34a9b9b22 0xcd46c28d929813 0x2ec1844d859042)) (q (w 0x19f433f88168613 0x180a6c9c3351b26 0x267a6cac64d0aba 0x1eda433c94d10ce) (w 0x69c0c7814113b2 0x1144222886693b3 0x35cc66e84dd07d6 0x36146c9833506a2))) (q (q (w 0x1efa19ac8331042 0x225c54d44dd832a 0x6823dfc8210a4a 0x31d44c8818d00ea) (w 0x70435f868f0d72 0x10a423d89c30a8e 0x26fc6c38381070a 0x1a743ad8d910282)) (q (w 0x264c43587a11186 0x208441588310fee 0x2f441dc8107078a 0x1fa20e0c15b0a02) (w 0x1c404280a10512 0x264434e8197031a 0x27643fb80dd10d6 0x114c22583b90282)))) (q (q (q (w 0x82461645018f96 0x36242d482610fd2 0x22c42ad83bb0f6e 0x2084280867d105a) (w 0x35cc0e084f7088a 0x337429e844b08a2 0x149419a84b70a82 0x32dc41041c18f7e)) (q (w 0x7060e08832866b 0x14064638c5b102d 0x1f722a0c3f910dd 0x182233ec813032a) (w 0x1ae626d8b5b0176 0x49a35fc8a3030d 0x27923dfc0cd01ea 0x16e450c48678642))) (q (q (w 0x20b4423861890df 0xf4c1bb826110de 0x18664188659079e 0x15342288a210a7d) (w 0xb5c43348b1947a 0x2a4112815d079e 0x2c043cd86a90e1a 0x264c33c89e91336)) (q (w 0x17b429287dd06f6 0x25dc23d8d9685af 0x7042928a3d0cce 0xc8419680f08d53) (w 0x186405584290102 0x1e1c6c389bf10e2 0x27a4461869d0e1a 0x264c43586790d42)))))) (q (q (q (q (q (w 0x50416b8a050d52 0x131446988311026 0x20840e085ed0a4a 0x3c61f28ada8157) (w 0x267c6cc84b10a7d 0x1f743cb8b1285af 0x14944cf847b0c33 0x1e5e0e088b101e2)) (q (w 0x1ae2433cc091481 0x135c07d83ed137a 0x66423d87cb09b6 0x219c41688471b0e) (w 0x21ac3d087470eb6 0x204c50286a91056 0x7041a885250f2e 0x2ae46988210156))) (q (q (w 0x26aa354c2710799 0x23b41d847978c3a 0x3c45b6894705ce 0x12c445d861d06a2) (w 0x1a14235869a90cf 0x365a34dc813105a 0x2084409882d0d0a 0x11ec4338a050b16)) (q (w 0x22ec292879717a6 0x704055861d0c9a 0x1e5e3ce83628157 0xb5a433c2971af1) (w 0xb5e2dc8a3d01e2 0x28e426f801f03f1 0x1862463c54d07ee 0x267c23d8821119e)))) (q (q (q (w 0x149416b80f11162 0x29041f542d78382 0x6324a3c5b91492 0x27660a089ab810a) (w 0x36c410886b0d3a 0x251c46787e909b6 0xb5c29d85390756 0x27960e080ab0776)) (q (w 0x11ec41088cf1b2d 0x14e41d5894713ca 0x2ac29282d70a76 0x5041af42d78382) (w 0x292619f8d5093cb 0x187454dc8bb12ca 0x2ae0e080ab05ae 0xb5e07888b11b31))) (q (q (w 0x70405584b70a7e 0x2b6c29d895895b7 0x266a56dc0ab0382 0xdec23d885d1312) (w 0x20b430c882b026e 0x140441888130fba 0x2b6c27185251162 0x262641080ab0382)) (q (w 0xcb45e08d3d1055 0x20b450288550f96 0x2ac27188311026 0x262429d8adb0a02) (w 0x14ec16b432d8382 0x151c65a450192b2 0x1e1c3ad86030e2e 0x1a843d0860b0952))))) (q (q (q (q (w 0x211c21b847b10ba 0x22c429f86191056 0x138c32c85ed0a4a 0x20b44678831096e) (w 0x18660e080ab0a02 0x20ac69e832717c5 0x281442a8bc10f96 0x233c41686190a76)) (q (w 0x2ac27188310a02 0xcb641081c1065a 0x5044f289e30a19 0x186609b87408a03) (w 0xd843038bd50df1 0x23b40dc820905c2 0x1874444858d0b52 0x103237cc13706ea))) (q (q (w 0x1c6423483f10ae2 0xf441e78add0216 0x32c37c882d13c2 0x1c0c353815d0192) (w 0x204c09b819d0e82 0x138c3e587dd1056 0x3261ba84f70c3a 0x1ab437b88c30a01)) (q (w 0x1f743f48191066a 0x32430e87cb0776 0x1114410837509ee 0x2db421b844b08a2) (w 0x12dc29288b10a7e 0x2ac19681c10c3a 0x2ac19684f3140a 0x13746c640ab8382)))) (q (q (q (w 0x1f3c18f87fa8197 0x1ee40e287ac8217 0x205436b87f082bb 0x362c3fb4191810a) (w 0x2d1c34d419d9056 0x73c66441c19026 0xff40eb856a865b 0x9c40428b8c87e3)) (q (w 0x1fdc4168b470f96 0x204c3e581991026 0x13761a18d4a881b 0x35c2280c0ab1009) (w 0x111410d456b8962 0xefc280421b88a2 0x1be619089568d4f 0x33742b58d990a79))) (q (q (w 0x1fcc17f47179ae6 0x1fdc3d086990e1e 0x24dc4964741963a 0x1a643a088150fe2) (w 0x2e0c41547418f42 0x2b41c48c8c8f73 0x264c45a87411066 0x198c419438997a2)) (q (w 0x10c05682d105a6 0x1c3c0bf88688e83 0x1fac19086a10e06 0x137c1f687ed0e82) (w 0x10c0058389189a 0x126c285850d0012 0x1fa42f6899f08f6 0x1a644c988b51186))))))) (q (q (q (q (q (q (w 0x8245e887f70f42 0x10c00580ac8713 0x126c285850d0012 0x182c169860708f6) (w 0xc8442287b90bda 0xdb41c484e31062 0x35ec2d48547043e 0x264c46185250fee)) (q (w 0xb4e5e887a10d32 0x7141048ac50aad 0x20643f881910ade 0x1d6c1698817102a) (w 0x11143f48bd10f42 0x2ac2b5853d08a2 0x1c5c6b98cdd0a02 0xef428083b70d4e))) (q (q (w 0x225c0ce40ab8a02 0x86c3f4875104c2 0x7143fd419d8a7a 0x17f44a642d3906a) (w 0x13dc2064389933e 0x1fa444b85a30712 0x111422880ab033a 0x15ac29e85010436)) (q (w 0x20ca055ccdd1ae6 0xedc280419d9996 0xef428040ab8156 0x2ae41080ab0437) (w 0x33421c4cbc1118d 0x22c4055440d9146 0x1a9e2b786f88a7b 0x211c38381c50df1)))) (q (q (q (w 0x20c419088691056 0xb5c3fb88d3105a 0x15ac1df853f0fd2 0x3c429e85010156) (w 0x1b343b542d78cfa 0xb5e16b88128d9b 0x9c404286a71159 0xe24415882d038a)) (q (w 0x1fdc4a383bf0fd2 0x14e429d8a051062 0xb5c46985010742 0x14041db88130156) (w 0x16e45d1893e85af 0x1a9e0fd8ac88713 0x9e4409819f0381 0x27840cf889e8383))) (q (q (w 0x1fdc409882b038a 0x16342f0419f84f2 0x15b401c81c08df3 0x294042819e8383) (w 0x1a9c0e08c190402 0x259427b81ab0df2 0xe7c22584530372 0x14fc1ba866d0736)) (q (w 0x1fa4078856b16da 0x14f430e8501077e 0x2a6a0cfc0ab05ae 0x67c613845114e2) (w 0x2ac16b861d0a02 0x21cc13c869a833f 0xdcc0af81670072 0xaf41a089350fd2))))) (q (q (q (q (w 0x17042cf81b9077e 0x32ac18b896306d2 0x19342c58ba10ada 0x281430e853b14e2) (w 0x32ac4b18a490742 0x14e41d08abf140a 0xb5c30e819f0a76 0xe610d80ab0a02)) (q (w 0xe44cf856b1779 0x57e671886a8157 0x2b3a0b3c58d1609 0x2c2c0b3419f867e) (w 0x305c0da858d068a 0x86e18388808383 0x327a16bc1c50dd5 0x1d6c4de43078522))) (q (q (w 0x109422e871f0eaa 0x14f645284ce8a03 0x1a6e0c3884b1855 0x2d52383c0750315) (w 0xbac5fa47178032 0x5d23a0c9b519be 0xbac1a5475580ba 0x1f9e3f381888f73)) (q (w 0x1954328858b15a1 0x1fb604284608fd7 0x194418a83bd0185 0x1fce31681b88187) (w 0x165a425c44308e5 0x4cc0c4488196f2 0x228e64c818a913f 0x7a412848ad80e6)))) (q (q (q (w 0x440f48b629163 0x95412980a70082 0x218c36d818b0312 0x16e44eb401185aa) (w 0x160c19b8a36918f 0x18a44da492d83a6 0x275c11e897e928f 0x255e2de8bb0929b)) (q (w 0xf420f8c1f10af5 0x4638683d30022 0x6c418c83770799 0x70c105820d0d26) (w 0x1b6c12a8253037a 0x2eec6b0457b8e1a 0x4ba4b1c539140a 0x16a24c4c1750f56))) (q (q (w 0x632477c05311de 0x1eac05249bd8d6a 0x11342d449e1824e 0x1c343c9861493c7) (w 0x19fc1be86790d42 0x5d408f80a493cb 0x166a524c067146f 0x12044b84a9b836a)) (q (w 0xe42a785a2957f 0x1406280854e958b 0x2b26238846f13ed 0x223e0a08135111d) (w 0x1c1e03a88cb0e0d 0x232e41686851025 0x19c4567c39f0371 0x1942568c897176a)))))) (q (q (q (q (q (w 0x6e256dc9651502 0x225c33a8925167a 0x2c2e1568808960b 0x2d5662983410cad) (w 0xf0a452c8a50995 0x3245974b6386e6 0x8842a78607000e 0x168c41082e104b2)) (q (w 0x366c33883b10b52 0x149429d84451166 0x325c21b8b070c8a 0x290c4ac85b91112) (w 0x232c469889706a2 0x1be43228ad08193 0x234c44b85b91112 0x231c06488051196))) (q (q (w 0x32646588d3112e 0x2e8a21bc0770f6d 0x27542d44ad186ca 0x2d4412388971746) (w 0x26dc56882c9000e 0x225c3d585df1772 0x32420b88d31196 0x2b465cf88a293ab)) (q (w 0x6e40f9831501b6 0x19bc11c864910e6 0x177c5dc82611746 0x2d4446588970f56) (w 0x234c4ea80c9082e 0x2e8c1b385a893ab 0x2d4446588970bbe 0x27541e180c9082e)))) (q (q (q (w 0x177c5dc8ca5048e 0x1eac46588d3112e 0x11bc4ac49d58192 0x3244658897160f) (w 0x232c514847496f3 0x19bc322892e9707 0x2de423a844d171b 0x232c469889713aa)) (q (w 0x275606484170f56 0x225c4ea8b07086d 0x6e24eac0c91196 0x225c14082871772) (w 0x11345c688cb11a6 0x27543f48b7908ea 0x232c06487ab082e 0xd82064c89711a6))) (q (q (w 0x24da4eac22f0452 0x16422b4937963a 0xab41824b078096 0x2de61df87e8963b) (w 0x49a383c0df0e0d 0x2f4c32640d981b2 0x10d25cfc9b5171b 0x329c32b4435800e)) (q (w 0x2e86064889718a6 0x8e42a78b830bd5 0x14cc5588675197e 0x234c06488c507ca) (w 0x2ef424f45eb912e 0x111437c8b04893f 0x225c2d189f50886 0xf43434ab191a6))))) (q (q (q (q (w 0x4c43c2845e9773 0x1e1628d8b49084a 0x19c25dec57f1365 0x84e2dc821315b6) (w 0x84c4fa856d0a01 0xfcc4a38629125e 0x112c5dd89471056 0x234c064889708ca)) (q (w 0x225c64b88cb051a 0x225a109c8cb051a 0x2462280c8cb192e 0x14045eacbbb0c52) (w 0x1fa43db828d0426 0x232c44b808500ea 0x2f5444b421391a6 0x15aa5eac8cb11a6))) (q (q (w 0x11c45dd8bd5128e 0x1fa43db828d0a02 0x225c40f808500ea 0x84c46988cb0192) (w 0x1edc1468c968427 0x232c04287e900ea 0x18a44ca4501912e 0x1edc2808ac91776)) (q (w 0x232c469821300ea 0xfaa109c8970192 0x232c299852f14c2 0x6e2280c89711a6) (w 0x177c14382811742 0x207a2efc8d31196 0x103406d80ed10fa 0x234c6028317038a)))) (q (q (q (w 0x1c1e1f98706928f 0x2656465886f112d 0xc342d58b4b16c5 0x32426f84d7017a) (w 0x3152186c8970cd6 0x251c076882b16d6 0x15a4383882a8b57 0x1fdc19d830b0f96)) (q (w 0x2a9c186881f0b56 0x9842ef81fb0fd2 0x1edc602864d132a 0x14042328471081e) (w 0x19f41f5858b118a 0x32429985370a5e 0xc2e44b88d31196 0x2a440dc8b3510dd))) (q (q (w 0xc2c44b830d8b16 0x232c06488d30672 0x171c2f583ea8a03 0x2a4432681b90c52) (w 0x3244698339112e 0x2b245c145ab9196 0x16ac2bf85db0a9e 0x232c28087851586)) (q (w 0x225c185821311a6 0x187449345db88ca 0x20ac598851b136a 0x1c8422f8c61084a) (w 0x176c3fb85730d62 0x234c46580c908ca 0x131418588970426 0x133c4fc84628bb7)))))))) (q (q (q (q (q (q (q (w 0x1abc35887310e42 0x1e322efc57301da 0x146c5a484250262 0x153c2dc8ca88bd7) (w 0x14042f58ac30e0f 0x20ac1f985df0fee 0x234c46585db118e 0x140644b830b0426)) (q (w 0x8e44688b831609 0x171433a89250372 0x122c56183eb0a9e 0xc2c2d5857f17a6) (w 0x234c46580c90672 0x32419c830d112e 0xc2c44b88d31196 0x118a186c501103e))) (q (q (w 0x137c29083ed084a 0x62c0c480db0262 0x1df43bc88630e42 0x25e44b281b88b57) (w 0x194417380c9112e 0x176e06488970ce6 0x225c1cf8aa30371 0x177e46988cb0192)) (q (w 0x17ae4bd89fb0bf1 0x17ac15685df1009 0x16ac18687f7062e 0x18ac30580c90426) (w 0x207c2ed861d105e 0x234c44b830b0a02 0x337c2c58706861b 0x187406488cb0caa)))) (q (q (q (w 0x234c44b830b0bb6 0x14041868a3a8a03 0xc3644b830b1196 0x204a280c5c7153d) (w 0x16ae3e581998332 0x4bc096801f18f1 0xd240178715040e 0xce62c683390532)) (q (w 0x176e0dc8c53177d 0x19f428085ab0672 0x324186818f10e6 0xc2c44b88d31196) (w 0x232c55188d28617 0x17a2186c8970192 0x162c2388b551946 0x232c0648897140a))) (q (q (w 0x19f4439830d11a6 0x14042ed45df8b56 0x225c33e85df0bb7 0x225a2efc30d1196) (w 0x176e18688cb0bb6 0x17ae46589fd112d 0x171c4db854f1561 0x225c2bf85eb0372)) (q (w 0xc2c18688d31196 0x1204504881e8bd7 0x1e341f685110e0f 0x17ac462882f1042) (w 0x230c44b88d30192 0x176c46a81890d5a 0x176e2ef82130616 0x18a42ed84251505))))) (q (q (q (q (w 0x232c44b85c70cde 0xab457d45db91a6 0x1f2c3fb8805062e 0x2d545488a930cae) (w 0x20bc2ed81b918a6 0x32444b85eb118a 0x177c186821311a6 0x234c064864c8bb7)) (q (w 0x10944768ada8bd7 0x230c2dc850f0ce2 0x281446a81890d5a 0x32444b85eb0b16) (w 0x177c10988d31196 0x176c292830b1042 0x232c6cd83ea8427 0x18ac0dc85db0c52))) (q (q (w 0xc3444b88d30426 0x109438389848bbf 0x2ac450b8c9d0a8e 0xc2c41080c9125e) (w 0x199c314860b0a4a 0xc3431581b90bb6 0x225c109861d105e 0x232c46985df0b16)) (q (w 0x84e03981888193 0x19ca185c6470ce1 0x1e741b0430d9166 0x177e24084ce8bb7) (w 0xbb400484930985 0x20140ef87dc8bd7 0x200a323c0c91026 0x2e8a34dc7db0d36)))) (q (q (q (w 0x110c4e747078b72 0x8cc33a47858b46 0x1e362e389171b36 0x225e4d9840f0ac5) (w 0x16a22cac1ff0b29 0x14ac46648c58cda 0x14ae295895e918f 0x264a465c735099d)) (q (w 0x116c26748cd96e6 0x19e222dc511031a 0x9c05148d393d6 0x32443548d58112) (w 0x235646a87e8924f 0x5d24a3c5830bd1 0x33445bc495f819a 0x86010842292f3))) (q (q (w 0x1aac38186e31119 0x105c06c46e38316 0xb9c51940d987ce 0x6d40db829e911b) (w 0x261619f8d10853f 0x19524caca771351 0x78a3dcc64d0f72 0x29e445d49b38036)) (q (w 0x1a46168869093d7 0x195a0f7c1ef0ec9 0x15b4427465794f2 0x1d962f385e104c2) (w 0x19d43d387ab1545 0x160c44481b50b72 0x6b406c484f8a9e 0x30425040d98836)))))) (q (q (q (q (q (w 0x2ffa0d6c4b10a2a 0x103c5d7441b885a 0x2dc2250c8530a9a 0x3b44b68c0f0c76) (w 0x1ddc39887490de2 0x199228ac4810e8a 0x119c38c463b8f2a 0xfcc4c7471988d2)) (q (w 0x18ee1be863a8e8b 0x147a32fc60d0cbd 0x77a3a4c51b1766 0xe6c56741df832a) (w 0x263e06489928f2b 0x27e640583211001 0x209641281411011 0x19e24fdc4411419))) (q (q (w 0x171c46f4a0d934a 0xab44ce4a338366 0x9461388250933b 0x133426784a70911) (w 0x29de63e86749477 0xc741bc8c890311 0x1e6c43180e90632 0x32433c88e10ea6)) (q (w 0xddc3474a91878a 0x2a7e0c28c7506be 0x27a43878c6d1979 0x19e434f8905153e) (w 0x27ea54fc3c50192 0x20454f422d845a 0xde418e8ab180f6 0x1c0c1e883d31522)))) (q (q (q (w 0x2a461e280c90d42 0x7b417f8353079d 0x2b0e1e280c903ce 0x28ba3f3c7e707a1) (w 0x2e43624a2f8886 0x2b3e06e89908d8b 0x222256dc1a31751 0x150257dcc9703fe)) (q (w 0x82436c454187ca 0x16262c484228db3 0x494094841f1279 0x2d2e0a28172960b) (w 0x193c31489430ca9 0x2d5603988d69287 0x2ed431585bf0cad 0x6a405246578682))) (q (q (w 0x3b429e857296c7 0x156e3d5855a8a7b 0x278a2efc3f30bbd 0x29e408149e38886) (w 0x12cc252410394e2 0x2dc61028a5a96d7 0x2a2e5458b6b0ca1 0x30da5b5c4310b51)) (q (w 0x1d52464ccd11192 0x63c33e88730292 0x11ae235882c96e7 0x21ca20cc4191095) (w 0x1f2a425c18f0136 0x9c43a94b8381be 0x1ad635a88709743 0x1edc4208d8916a9))))) (q (q (q (q (w 0x2d562a68d6e90e3 0x31ba0f8c40903e1 0x13fa199c3330c42 0x31bc66f84b911c6) (w 0x238e09881748813 0xf3c40c894b0f89 0x1abc355878b0e06 0x6ac052494b8192)) (q (w 0x75e0eb8a389747 0xc361f386290619 0x2ea61f3848b1691 0xf825d7cd5f0cf9) (w 0x1ec25d9c2950686 0x64e3d487d90326 0x2bba3d4c1a91765 0x19fc54447b18a66))) (q (q (w 0x1a163428c409513 0x345a496c2991259 0xf9c2b54bb3930e 0x2f561f28d988ad7) (w 0xca604c6811a89 0x68c19c403387ce 0x17ae17785ea8673 0x11ca524c1a31491)) (q (w 0x68c4b14c2787ce 0x1d96341876492c7 0xf42341c6830e11 0x1c0c1e8c3c50192) (w 0x34f2384c18b0d56 0x19ec32f46818d02 0x18ee33f863a8cbf 0x309a019c4710065)))) (q (q (q (w 0x324661467b87d2 0x64606481908cff 0x1f9e039826f0fcd 0x412613c4f717f9) (w 0x15fc56540b38166 0x19cc2288b9a9857 0x295e52b845e9883 0x9ee35e86dd04f5)) (q (w 0x179a352c2090d49 0xe9457e45c98b92 0xc2618486068dbb 0x1f2a57ec61f1b29) (w 0x1d0c0c44c539a9a 0x17344e7450d8a1a 0x179c68a85e08e87 0x315659d85bb0f0a))) (q (q (w 0x316e3e480dd0fe9 0x20c419380dd0e1d 0x1240be4c798f96 0x5da0aac15902aa) (w 0x31e43fb423f847e 0x30742ed8c1e98f3 0x1f2c56788048bb7 0x62263ec8210fee)) (q (w 0x182260fcc1f1a82 0x562646c49b0586 0x3744f44c99809e 0x2b264fc7f70f96) (w 0x50441040ad859e 0x63c0bc867c859f 0x20c44238b169947 0x1fba58bc8cf105a))))))) (q (q (q (q (q (q (w 0xc8441d49f993f2 0x27d240bc7fb102e 0x1a740c44ca998aa 0x21413c887e9957) (w 0x32d625c863690ff 0x330e6418241136d 0x355a664c3211511 0x21543df4ccb81ea)) (q (w 0x31607a80c499c7 0x210c3eb838d1019 0x5560aa81769087 0xb0e24e82c30c0d) (w 0x34462d182370b59 0x29c268ac0ed0ff1 0x15452585a90b7e 0x10cc28d8521095e))) (q (q (w 0x19d44e985a89a2f 0x14cc68b842d0b7e 0x345e56f8c9c93a7 0x2c0e25b87ab1605) (w 0x2e6a69ec4a709d9 0x34426a2c5c111da 0x2f226a6c54d1352 0x2e40044bc98c42)) (q (w 0x268421984db0a3e 0xfaa6b0cd4f092e 0x2f246884d718c3e 0x30405f874a9ae7) (w 0x13241f98d149af3 0x89452f44c98996 0xd7c1ae80411a2b 0xfac2e286749af7)))) (q (q (q (w 0x11042964d85940a 0x2d2e0668b4a9b17 0x29f26c6c8b5131d 0x30a6c8c57f1606) (w 0xcec26f84db0ac2 0x16bc3c440c381f6 0x1e262f485e70ada 0x1d761f980ed0eb9)) (q (w 0x364e03b8273178d 0x365609682e9024d 0x25926a0cc1d1a81 0x14c22b4d978c3a) (w 0x33ae67587f49b33 0x31da6cecd970371 0x1cbc5894c77850e 0xe2397c48115e6))) (q (q (w 0x145cc4b139272 0x29fe2f68a7e9733 0xc745928c950d1d 0x1f436b4c958632) (w 0x39c6224d9f841a 0x29de2e08a7681cf 0x31165d8844d12fd 0x320c45d8d971501)) (q (w 0x2f045a68a389503 0x30fa5a6c54d07ee 0x2cae246876d1656 0x256261fca2918a9) (w 0x125c5004c558f62 0x2a066618a809b43 0x280e2dc8a0313e9 0x2e1c5d881f31841))))) (q (q (q (q (w 0x266c6458b0083e7 0x18744f58ccc9917 0x168c36985ac9b47 0x331e1028cc68da7) (w 0x145624085151b0d 0x2cb65968bc107d5 0x146a5e0c7071111 0x125c23a8b510896)) (q (w 0x12bc0934da59862 0x1eee03987ba9b4f 0xfaa620c61d1881 0x36a660286510982) (w 0x20144168c871065 0xcc61988cf09b57 0x2682678c4b51b4d 0x8142cd4d319a62))) (q (q (w 0x35242d24da78842 0x299c12d89289a93 0xc24328425b8afe 0xc26246861f09b6) (w 0x2b962c68ae50ca9 0xf9c277848d133d 0x36066c0899e9b5b 0x358e1628ae71ac5)) (q (w 0x1ae26d7c3a70371 0x13826d8c4d70aba 0x180c303855d0176 0x36c42ae8c8c9b67) (w 0x36c66d9864509ae 0x1fdc3e584e91061 0xe7c2e3867489d3 0x36d63158bb69b67)))) (q (q (q (w 0x227a51bc1a3146d 0xbca3cecc810f3a 0x31ec48c4db78682 0x1c1e43787069b73) (w 0x116e24180e508b5 0x27a446983550e1d 0x28ea1aac3c50192 0x5040c644838e5a)) (q (w 0x36f665f83b29b77 0x228641784971141 0x36fe25e84b10c0d 0x370631f83cb0bb1) (w 0x370e2a68a291671 0x301c68285071199 0x20ba283c60d055a 0xc241f548fb91f6))) (q (q (w 0xda44174dc594e2 0x37262d7863a9b8f 0x23325afcb5f105d 0x279e156899d13ce) (w 0x1eb26e5cb2d1ac1 0x1d43de47ad80ea 0x1fa43d988709b9b 0x1fec16986ea90e3)) (q (w 0x1bae3f488710f76 0x1fdc3db8d931059 0x1eee23587e91056 0x20ac416856f09d1) (w 0x13a646788310f66 0x3b4438cbe30191 0x35043cb8c1e97c7 0x1826304882e8f2f)))))) (q (q (q (q (q (w 0x3223cbcd1d0f2d 0xedc0644d939846 0x151c2f986089b9f 0x33642b245f388f6) (w 0x2f9c130898099b3 0x1c8442f825518c2 0x71439b87330db6 0x260651e882e8e67)) (q (w 0x28f61db854d0d75 0x1b626e8c3b70d75 0x1b662d185a5084a 0x16942228bcd0a9d) (w 0xf840ff8d130b52 0x18ac45d86670cd6 0x194425e80c9033a 0x6e4639854e9ba7))) (q (q (w 0x16ec2228d9b0b46 0x59c66f858b07d6 0x194406484bd1ba6 0x31cc2a78dd09ba7) (w 0x35c42a74dd5836e 0x8cc4768b8f0886 0x6e414885e707c2 0x59c12386511baa)) (q (w 0xfaa6b8ccdf0192 0x16ec6ebc1b9033e 0x59c2c58d710b7a 0x7fc1f04d718192) (w 0x3242e086690372 0x2dc40dc4669833a 0x19a433a83a90756 0x35c40ce862b0c52)))) (q (q (q (w 0xd1c54386511ba6 0x2d8c3dd46698192 0x81433787ab08a6 0x207c32281ff0b0e) (w 0x29e42df83b909ee 0x1eee0ce82470192 0x274c156877b1041 0x151c3dd8c19105e)) (q (w 0x138c1a381b91ba2 0x207c3fb80ed100a 0x29e42df83b909ee 0x67412380c9076e) (w 0x19d468b83e08f77 0xe9457b49d38752 0x29e42df89d30f76 0x13ec0648347033a))) (q (q (w 0x1ccc26647bb8cd2 0x5f43cb473387e6 0x20bc5258209055a 0xf8414d86f313c6) (w 0x16ec06483b7048e 0x1b9c178888d089e 0x2144028871036e 0x275c2bf80c9076e)) (q (w 0x21845d888670b76 0x20ac2bf89d71606 0x3b42dd80850e66 0x207c3dd887114f2) (w 0x138c27d84f709f2 0x13e606483470cd2 0x311445383f31055 0x1f745f18a790266))))) (q (q (q (q (w 0xf7c0c783b7100a 0x207c27184f9034a 0x20821efc0c909ee 0x1494459882f0e5e) (w 0x29e40768bdd1882 0x1fdc0ce88050fba 0x13ec27b881f07be 0xf641db83b909c6)) (q (w 0xf6606484f9034a 0x17041f585910371 0x8242a385a51676 0x1bdc3ba83630bee) (w 0x227c41786ad055a 0x2bd445d86290266 0x67440284370fba 0x63c1db83b90fee))) (q (q (w 0x2a1c27c81a50352 0xd1c1ec86510c16 0x2e3c6eb43638192 0x95c2a382091676) (w 0x1ac43ad889d0aae 0x1cc44f81c50d5e 0x20143db87dd1056 0x59c66f858b10e2)) (q (w 0xf64543856d06c6 0x13e40c781a9034a 0xd8e06483b7068e 0xab42a387eb0c11) (w 0xc142ab83170546 0x20ac2b681c50d7e 0xa442de8bb10bc6 0x1d6c34c813318a6)))) (q (q (q (w 0x20143ee89830d5e 0x32443880dd076e 0x29ba1ecc3630f96 0xf7e60b8c73033e) (w 0x82442f8b0d171d 0x71418282d70dda 0x12441ee8154886f 0x181c3288495096a)) (q (w 0xab44178dbf0c3e 0x15b404284370546 0x178c1d383eb1056 0x16f41ec8a191762) (w 0x59c1ef81b90522 0x21c406e83b7100a 0xf661b187cb0192 0x2140cb86a50b51))) (q (q (w 0x6e41838ca10886 0x91c2a881c51baa 0x32443880dd02ce 0x16ec1f483630f96) (w 0x15fc4a4430787b2 0xfa4183882b14ce 0x91c0648c1707b2 0xc5c2a38908860f)) (q (w 0x193432a8a630c16 0xf660648c4f0772 0xc2e06483d50615 0x168c3ed85471849) (w 0x28144598445031e 0x6e41d48bdd1ba6 0xc2c3288af50c16 0xf6462783e50b7e)))))))))) (q (q (q (q (q (w 0x20bc1db8805055a 0x1f2c06e819d191e 0xee418387f706c6 0x3542185c2470192) (w 0x16141f58629033e 0x20bc15683d90616 0x6741238c8f189e 0x1fdc06e83b7100a)) (q (w 0x1f2c06483b9060e 0x2594608419f86c6 0x6740648ad30ca2 0x135c5f3881e8617) (w 0xda441785f908f6 0x155c2ac854707da 0x1bb4374885f0eea 0xd8c3e580dd060a))) (q (q (w 0x1fdc0cf882b038a 0xc2c30580c90772 0xda62b68307033a 0x149429b89bf1041) (w 0x6e43ee842514ee 0x1d1c1a28ab31a22 0xda437786550d3a 0x20bc2a782ad060a)) (q (w 0x714185862b0c3a 0x201406e819f1056 0xee418387f7033a 0xd8c3e580c9076e) (w 0xb5c54a86ea833f 0x8246898235083e 0x153c68885a515be 0x1fdc06e82470aa2)))) (q (q (q (w 0x170433a87cb0772 0x67406481b90752 0x14dc0cb87ae846b 0x218c55987dd1a56) (w 0x298c2a385f70efa 0x20bc15682351056 0x1924322861d0cea 0x2b4c2e089410c16)) (q (w 0x67c12381b90752 0x3741db8805033a 0x1f2c06483b90fee 0x16fc49e419786c6) (w 0x193c3388673083a 0x32419f83a50c56 0x22cc2df8ac4846b 0x10742c38a7115be))) (q (q (w 0x281216bc64f199a 0xc143ee81bb0c86 0x1df443186f11566 0xab42a3854f0bee) (w 0x1874333882f1ba2 0x201416b860b0c8a 0x1f2c1dc87f701ba 0x65c1a281b306c6)) (q (w 0xedc0cf819d046a 0x260a16bc0c9048e 0x17dc3ee877d10c6 0x374433a85470756) (w 0xab406e819d048e 0xee43fb83b7100a 0x292c41043078192 0x20bc2a3859d0ef6))))) (q (q (q (q (w 0xfcc266430b903e 0x71418286ef0e6a 0x207c18585631056 0xc1c2df8a711286) (w 0x191430e882f055a 0x2014271860b0972 0x1f2c1dc87f701ba 0x65c1a281b306c6)) (q (w 0xedc0cf819d046a 0x20ba183c2d70192 0xa8c156830b8e96 0x71409984af117e) (w 0x16fc41587dd07d6 0x10742c383750756 0xc1c32786730cde 0x8d40cb834505ae))) (q (q (w 0x1fdc0ce880501ba 0x1f2c06483b70772 0x2f9a0cbc19f06c6 0x71418286ed10be) (w 0x31bc327882b0ada 0x70415681b9067e 0x21c406e8805105e 0x207c2de83630f96)) (q (w 0x65c0cf85bb14e2 0x1cca0cec0c9076e 0x674596882b010a 0x138c2dd8a71103e) (w 0x65c43880dd033e 0x36220cec3630f96 0x28aa0e0c18f1462 0x33446c481c11942)))) (q (q (q (w 0x1f741518607095e 0x218c3788ab3060a 0x192c2c685570ec2 0xedc402819f0ada) (w 0x151c1b187cb01ba 0x942a6882b038a 0x3240cb88710772 0x193c1ed85e2846b)) (q (w 0x21421b42d78192 0x153c4178dd1055a 0x15b42bf82351056 0x2014123819d05ae) (w 0x65c43880dd076e 0x6761b187cb0192 0x218404281c115a1 0x178c2f0826107ae))) (w 0x1f2c43880c901ba 0x46b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(8,130870942632526845019684878),(9,114910240563337),(10,126455515504777),(16,70125667467947568205463687),(18,1121530463943147702),(25,72845750544066088493457553),(28,133605495619799),(52,62871706577759590912499848),(69,11678122127),(70,9335146994218279608473),(73,138554573168781),(85,8486497689285307326664),(86,34456525938062699905761286),(89,963870385950072966),(90,8117414157133615882380),(97,75264229494199290384801945),(98,64987511238522682488291475),(100,1572993),(101,105563586494497),(107,544757697290793403921059741836),(108,4239521317094072713489885368041616),(115,11437373171306787553299),(120,121510666248348),(129,9187455941986816770182),(133,8855256894083166642233),(137,562985691509047338),(161,27202970889757340920266758),(167,1094495119531794579),(170,544759510679549847462585991314),(171,309521584070535900715876286496),(174,8486322008206566809616),(175,576510782230208526),(179,1121528812863496361),(200,8486367065094702358570),(201,105563586428961),(203,136905304842287),(204,12885172249),(206,136905573277743),(207,136903694229551),(214,121510397894811),(215,4462635250374772020399927075176592),(216,222104838832168),(223,31131758528153741401669642),(224,8892199941622528671777),(235,1040455772226838663),(239,11806492703664504242205),(247,33853797224871843798065196),(248,36271648864106050285371436),(249,75264524664630714949877934),(252,8523413684433464967302),(265,1288055334098911249),(269,102266997989522),(278,4132561616001103700008),(282,4888645092304299651101808298827823),(283,130304208887976),(287,5111711971772808855189187672096916),(296,11142342363015744405542),(301,9187573055923462799537),(316,1080969473349263407),(317,33852284366665173325643792),(335,1080969475833340078),(346,37478951172067865624117276),(352,1094498968694874259),(353,1099011914439549075),(359,14630215707),(361,8855473083357954695207),(366,127243722429311588778786836),(370,136353804386393),(388,9187573042178493685946),(389,1139547609016713330),(390,1139547609620979900),(391,1094498968695120058),(406,1121523314097250473),(407,31736664204860319722733592),(408,55315034689386229911437448),(409,9187573055923462529205),(410,1288149344155197472),(412,75264524574524632911257745),(423,1116994424628682904),(426,2398342472750273396758),(433,136899466371119),(452,9335169526511208825020),(453,1842040971433844776),(455,66497856824778177679360139),(488,1441187618913386528),(497,216059672625224),(503,27506272508045244336586758),(504,1040455773166362759),(514,1010267275345448851108805279782),(516,75264524642103368145567896),(518,2066283060076048810006),(521,128108541304966),(524,131957033410763),(525,990912328303599773),(538,119860459298963),(541,183624683593798),(557,104584702257691367991099411),(565,16107307089),(571,16107839632),(572,14295900304),(575,34759827421229969580310534),(577,1010262439420710375717817466898),(591,73148498570862451714842824),(592,8966162581944012472498),(605,66498926925102680015872140),(607,121508719665298),(612,12618608874393092939858),(617,14564253847),(622,7121285482350571135129),(628,74962256289190369471160367),(638,136354006221005),(640,1139543211641249949),(643,316950433453550337362550546487),(644,111829881506892948152139803),(646,3394610782210772647950),(650,36574249208860685067837495),(661,8458366497383761163933457907425306),(662,3431499767861029175324),(670,3210102802481504583694),(672,118210990121095),(673,1094495120471548054),(685,132505983983792),(693,126458670014677),(697,1288077325875019790),(701,8782600290678451883182326737420302),(702,767614100285683728870908674075),(708,69823436013043914066174088),(714,1117024664621465777),(716,614088687900872197106937569428),(725,12886147105),(737,112713499254954),(740,1085481873164337325),(749,65892212823396703455674382),(751,12618090917005437362198),(757,544759813944144032382082695302),(761,97863179329587),(767,1121529912039489715),(772,124258908258418),(777,13651153627726985224245),(778,7708107968796173888456230609363004),(780,1022612225890252600466699935773),(781,7504798598752878630140239046606888),(792,9150688575525389566132),(797,563009333223759931),(803,11806781000567618994208),(811,9335174025160148033689),(815,563016481593196636),(828,3539072),(829,16107872465),(830,12886179873),(831,105564793470998),(832,544997684231733304),(833,76472675203001665288863776),(834,11806425149670160719904),(835,213856219643910),(836,13651153631026661179442),(837,216055242899462),(838,218254266155014),(839,213308745809960),(840,34456636623030742931537938),(841,222652312666118),(842,224851335921670),(843,224853617901608),(844,3449143),(845,10552519497145680920598),(846,3514655),(847,3547451),(848,3383424),(849,111834973357749775526150194),(851,76473745663680668939722921),(852,96718788444595699669467183),(853,3383583),(857,1121530462063755417),(858,576510784042172430),(860,73450582442805770187129014),(861,1062973769357050028),(862,218256548134952),(864,3187043),(865,162181455118376),(866,120960977133715),(867,3186987),(870,2990435),(873,559609953233757856638951612430),(875,4722830383870988599310),(876,8707881060290380816398),(877,3547439),(878,1139544311153041589),(879,3186995),(881,8194410412172590334375453106814990),(882,3285347),(888,3547447),(890,3383611),(891,3416379),(892,1121528814205796521),(893,13208332681418425950255),(894,13208332681419566800943),(896,15838961803),(899,1139543210903175344),(900,2398346971950310670350),(901,38688024556625685391785998),(902,3547457),(903,576491542320398358),(904,3099395317538511470598),(905,3318099),(906,1121523864993988761),(907,1089990971020664967),(908,224307956056145),(909,3318105),(912,3481935),(913,3514703),(916,3187027),(917,1824024375511933004),(920,3449175),(922,3514711),(926,70371898556438),(928,76171514204273961841918163),(929,9298240001319628275884),(930,576517383058546710),(931,3514715),(932,8117553796211801292946),(934,37783396497502685851615297),(935,120410617634955),(936,132505983885488),(937,576496490189815840),(938,66496823744058005491163275),(941,3449191),(942,3837386685925720252463),(946,596758433233301089616807788576),(950,133605831123122),(952,576522881690370096),(953,1288077325875019802),(954,3416435),(955,3449203),(960,1094495670428213395),(961,503638508511097501598698292581171825311783),(962,129757540466897),(964,4888575750733854282908680588066872),(965,3449209),(966,1139543212044165293),(967,9187573055923462799573),(968,3210111812980367835146),(970,139100906021032),(973,576496490458251296),(974,4611951758295341178894),(975,55616491349509745386070151),(976,3440768),(977,3473536),(978,4722884453457749278807),(979,9335169527061367193780),(980,869298093518168209),(981,14832836817),(982,100065222246415),(984,9335169527061702992077),(985,126456051392551),(988,75264192533143952200892568),(991,65289927079803932852248712),(995,117659959230487),(1011,38688024574639534145486865),(1014,183623811121199),(1017,1121531011685253288),(1031,1035945574924869696),(1035,9150666030035837517881),(1038,981902378725490711),(1042,1080983769819512859),(1054,9298276039463032791218),(1056,95667176218673),(1057,1135009371148263485),(1058,576527280542253112),(1059,136354877808745),(1060,66196252509633430609363084),(1061,7084342435913606955041),(1062,3088705),(1063,9335142504913243177129),(1064,12482994203),(1065,133606233923782),(1066,119311441690777),(1067,13872496542763753201752),(1068,1035947773545725979),(1069,9150666051479267770566),(1070,544999334170386520),(1071,3481959),(1072,119311240405195),(1073,3547423),(1074,11142297321521979711530),(1075,132504104632497),(1076,11806425149669892284448),(1077,3506304),(1078,2482463),(1079,139104395796656),(1080,1056822),(1081,12886081569),(1082,1094477525801844870),(1083,282266651374322594358569009170),(1084,11437526296992653131814),(1085,1135043461982691513),(1086,118211527385238),(1087,72542633375146242633629722),(1088,8855486620552029077654),(1089,139104596893867),(1090,2629947),(1091,1040455773099180166),(1092,139104396050640),(1093,139104396001482),(1094,136904768463029),(1095,7084400972809869197339),(1096,1121530463808848073),(1097,37783211921949166198521888),(1098,120407060603014),(1099,1044962122311319761),(1100,9298240001318688735419),(1101,1094495120471548102),(1102,3481903),(1103,1288061931168702478),(1104,777500097263769103972054827067),(1105,1771099123350495215630),(1106,1292581477406097430),(1108,2547999),(1109,963870386218524806),(1110,1771099123350495215633),(1111,4722830383871055749134),(1112,11142090152090762821673),(1113,139103053766856),(1114,3416445),(1115,136352328237113),(1116,213310893555784),(1117,1139547611231617208),(1118,98416693690502),(1120,133606502359210),(1121,3416411),(1122,1139532215317143722),(1123,8965694149300729634845),(1124,333304858486767638),(1125,1932092074401251350),(1126,576524531696025650),(1127,16644964481),(1128,1139543210634641553),(1129,576496490458316832),(1130,62870636594534725597585454),(1131,1771099121151471960078),(1132,9334975834338937225364),(1133,118211795427475),(1134,1085494518957547689),(1135,9150670557827942449320),(1136,70370891841550),(1137,8117288054694178029595),(1138,3481969),(1139,186368428949510),(1140,138553096110173),(1141,72846304000435343800713352),(1142,13557538989),(1143,76171182014223910121365643),(1144,120410080493651),(1145,6494024117452704669832),(1146,8080646800016091431062),(1147,1116998273120780461),(1148,7084382987553988771984),(1149,127006881923186),(1150,8486484158686758821927),(1151,5050894460773731803735194545209366),(1152,65289669010057027776749704),(1153,576527279736946744),(1154,17833685210871661313736710),(1155,1918659564040838266886),(1157,455612715245090992391564951686),(1158,1116976274834137143),(1159,11585073225236054728730),(1160,15167873163),(1161,1085497266260017296),(1162,15167774859),(1163,139104396001450),(1164,139104597450972),(1165,1139531116342493384),(1166,1117027414004408500),(1167,7933045819780329840787),(1168,129757070311563),(1169,1094495670428459155),(1170,139104060407989),(1171,3506368),(1172,133606233923750),(1173,1085497268072218825),(1174,8892371075658583056529),(1175,139104396050608),(1176,1612416766616289350),(1177,127004733890631),(1178,8855301948225745174700),(1179,1116998272919207993),(1180,1094495120404332698),(1181,7084252354570109820987),(1183,9150670557827942711496),(1184,139102785249468),(1185,9335174025161289031864),(1186,11409399883),(1187,1085494517749383337),(1188,9298280542513307254996),(1189,5821665632541562634455208732065824),(1190,1121528813870252205),(1191,120410617364619),(1192,1135043461982617789),(1193,136355885326525),(1194,58337054090517623562469515),(1195,1121528813869990061),(1196,139104395927756),(1197,7121271971551621914777),(1198,139102919434394),(1199,66496823744058005826723980),(1200,1094498968963555482),(1201,626470505813202230350223360140),(1202,136905573990569),(1203,118211594494102),(1204,120410617782426),(1205,27506272503542194532073478),(1206,1540279456911474743),(1207,563016481593032760),(1208,576511335945879578),(1209,3357685765020355543046),(1210,1085497268072161446),(1211,134156727935186),(1212,157242712391702),(1213,2066283061724913516558),(1214,1085497268139204777),(1215,1121528813870252208),(1216,1062976520485290098),(1218,1121529913448865973),(1219,139103389311181),(1220,4239479217460481894408915371786376),(1221,61057026490673648194666635),(1222,1035925232752582790),(1223,3408064),(1224,576510784042172438),(1225,3408000),(1226,9187523510829668024489),(1227,576509136654090295),(1228,56221766037669437796352171),(1229,576493741612089370),(1230,4722884429266077171738),(1231,1035946675981140168),(1232,118761685926023),(1233,1396163716999209010),(1234,1950088878576943126),(1235,13208413754460270772294),(1236,1121523315976634537),(1237,157233317101590),(1238,1121523315976364201),(1239,1121529913046130869),(1240,1094502268303753416),(1241,1035927981531652239),(1242,1121530463808970968),(1243,1139547611231781084),(1244,15838306347),(1245,623997044361407791257462669479),(1246,70370489188366),(1248,120960977617101),(1249,9298276039463033012434),(1250,9187514494833447813320),(1251,1121530461929537689),(1252,119860459298951),(1253,1657393389933232205),(1254,1139544312226996437),(1255,129757540466892),(1256,132506990280809),(1258,1414190210337841178),(1259,1121528814205984976),(1260,1288079525166833686),(1261,96718234826095207838384153),(1262,62871706577752443885592712),(1263,105561505374267),(1264,4482848325663525781442146834940040),(1265,14027432106),(1266,37783396483980339681173563),(1267,544759810697080185555228483626),(1268,70370891874326),(1269,9335174031208602861721),(1270,1139544860908806301),(1271,1135039062661112010),(1272,3357699280767241740306),(1273,1666466567536140370),(1274,1139543212044271820),(1275,9335174027361318961352),(1276,9150449853955188408377),(1277,4132561616001103659048),(1278,139104395952309),(1279,9335169527061367455956),(1280,118211594018951),(1281,1139543212044296410),(1282,139103053611165),(1283,76473450484245341574242449),(1284,8929206035155875692742),(1285,8929264583050610270409),(1286,576490992228941846),(1287,1085494518957547718),(1288,1094507216106086601),(1289,1121523315976626377),(1290,129757540466889),(1291,132506990485703),(1292,132506990485680),(1293,9298276039463368556754),(1294,133606502359242),(1295,7627107077052457967525339046019156),(1296,1139544311555875029),(1297,972895730301067417),(1298,120960977428619),(1299,120960977182859),(1300,132506319544525),(1301,869298643475431581),(1302,968389381894381703),(1303,7564079388915934544008),(1305,9335169526511208628397),(1306,139104395952245),(1307,4462667441651053929332178511077516),(1308,127008761258150),(1309,846853145309220564801958363154),(1310,8966180596341447966892),(1311,1040450275608019079),(1312,1139543211306008777),(1313,139104395927753),(1314,1094495120403964043),(1315,1139544311555645621),(1316,4462667441652123926058495919726737),(1317,8929215044004330766538),(1318,562985691509030944),(1319,27506272508045244403736594),(1320,1540287703315832914),(1321,9335142504912639361225),(1322,1666466566462398514),(1323,12323415953562860650510),(1324,9298276039463032750258),(1325,534854176828936409132123234440),(1326,121510733349021),(1327,1918668573440794230794),(1328,1139547611097333961),(1329,8560329705972183711912),(1330,1121523315238314134),(1331,9187573055923462799534),(1332,132506722082961),(1333,1540294300318351379),(1334,1121528814004502732),(1336,136903762043084),(1337,837765199746654363),(1338,8338851670303486361755),(1339,139103389319341),(1340,136903761952921),(1341,9298280542513307295960),(1342,76171514204273961841959128),(1343,9298280541962477576307),(1344,1139547611231650008),(1345,139102986518701),(1346,8707773032181896937627),(1347,1121523865061171353),(1348,11806479192865622130720),(1349,9187568539678109270162),(1350,11806479192865622065184),(1351,9187564043226314375342),(1352,292766415063482400),(1353,1139547609687875765),(1355,1135044011537080521),(1356,576524531696156754),(1357,1117024664621220021),(1358,134706416558269),(1359,1318502717786347765770225310580742),(1360,139102986281117),(1361,1139547611097399465),(1362,65288783422205408773849233),(1363,7084346957107501006992),(1364,129757540073547),(1365,1094498968963309715),(1366,9335174031210750632136),(1367,8892393620597372199057),(1368,19647221532260593261871119),(1370,130306826453197),(1371,9335174031209609765079),(1372,53199119357155448965939336),(1373,986403230916870298),(1374,1121529911972421813),(1375,4722884447410435317786),(1376,1139544862318100653),(1377,6491138615640113003696900110884896),(1379,1121529913381937353),(1380,76473745654671269923790993),(1381,1121528813937164464),(1382,1017924578943811722),(1383,4722776342875020197913),(1386,986399382491603098),(1387,64383048328715367900954771),(1388,14020088512500852293692),(1389,65289410557456870878118033),(1390,1842034374364004401),(1391,121510599155912),(1392,1121529913046376658),(1393,995415378779332754),(1394,1121528812863619241),(1395,851282596369686674),(1396,1085497268072095913),(1397,1666430276136091730),(1398,9150666051479267909830),(1399,9335169527061703000269),(1400,1121523315305160857),(1401,12618090910408166268950),(1402,1139547609419415733),(1404,9335174031760506552529),(1405,139104395853993),(1406,75264598429080764441837767),(1407,1139544312226742453),(1408,576493741612023834),(1409,1085495068377948360),(1410,66800678634040638034854036),(1411,8707854109071897878667),(1412,1135041812513890484),(1413,8855274888140710928435),(1415,1117024664621359281),(1416,111611974123661),(1417,1094496219915960474),(1418,9150679567226287751366),(1419,113648177709826069652488308),(1420,116009685147786),(1421,2140056523923073073162),(1422,11437499272096353927190),(1423,133606166577322),(1424,224854087524358),(1425,11806479223652350337056),(1426,1747432393037717551),(1427,222657211752454),(1428,1819489987075645487),(1429,8966135551550423122054),(1430,133606166700236),(1431,981904030141407378),(1432,120960977551507),(1433,106115557032093),(1434,139102986313901),(1435,128107668996300),(1436,1094501717608415436),(1437,15168282794),(1438,1139543210836074669),(1439,869296444989079705),(1440,106115288629401),(1441,1288079523354746894),(1442,136903762042904),(1443,977399328853729337),(1444,1139531116342476954),(1445,56826413324833400894414988),(1446,1094501717474091146),(1447,9335169526511208620205),(1448,114912589840528),(1449,1094495120403939478),(1450,133606166192275),(1451,98416425255046),(1452,1121514518809747640),(1453,8966135548799832473746),(1454,1035946125889290374),(1455,1017933926738837618),(1456,73450582456316567458594962),(1457,62871263855890825760309384),(1458,65288783381671362860073107),(1459,1135039063399309484),(1460,1040449725651321031),(1461,129756130787467),(1462,9335151499467107565724),(1463,8855274904080005603375),(1465,8117432186374928293921),(1466,576487143736950822),(1467,11437499272096421175334),(1468,1531950),(1469,1594328697606103079),(1470,1017933926067683482),(1471,127008760782983),(1472,1040450275608436886),(1473,10201260055),(1474,9335146996416699236506),(1475,1121528813870399654),(1476,38690238179429178918953002),(1477,108208048433055081740124230),(1478,9187577553474769576146),(1480,7674710322558048206881),(1481,65289410570967669760229511),(1482,139103389049005),(1483,139103388950701),(1484,1094501167717859475),(1485,1139547611231781052),(1486,435806883542358030672054009992),(1487,9187577559522083528914),(1488,4722875425365424463904),(1489,515041091276016255618669183112),(1490,132504708554922),(1491,13577348635934797389872),(1492,1139531116678127770),(1493,65289410719586457463455889),(1494,869298093518282912),(1495,9335038905077034336289),(1496,1121528814205984944),(1497,1089995369336193229),(1498,1139547610761617589),(1499,139104597450940),(1500,1751915099662180358),(1501,132505379938449),(1502,9187564043226314358984),(1503,1139544860908757149),(1504,1139543212446777532),(1505,1121523315976298665),(1506,614090803558139179633424572587),(1507,31133049948863736691679246),(1508,136905506963637),(1509,1085497817962438868),(1510,1121524415823773900),(1511,39216688545572550453213186462837874828),(1512,16913465473),(1513,1049465171511795922),(1514,1117025214175879373),(1515,65289927187896921448718471),(1516,896308694488260742),(1517,1139544311152943261),(1518,139102986543292),(1519,65288783476248604570755208),(1520,119311374590104),(1522,102265051635847),(1524,119860794843274),(1525,73148498570861897797746822),(1526,9150666051479267508390),(1527,1135039062660710570),(1528,819740354534367366),(1529,9335169527061702738093),(1530,1135041812513841332),(1531,9150404784419448447030),(1532,13872496542763753201720),(1533,1099011914909573335),(1534,1094495120471548039),(1535,990912328102273181),(1536,995413729243398294),(1537,1139547609755197624),(1538,136903225057464),(1539,563016481593065532),(1540,544997684231667760),(1541,9298280542513306992820),(1542,9298280542513239957673),(1543,11437499272096421175318),(1545,70373710807054),(1546,1094495120404078731),(1547,139104932995265),(1549,9335137998563024797872),(1550,119857236893723),(1551,10552519497145680920590),(1552,75264524642109965081100456),(1553,139101174472872),(1555,9187573043827760636039),(1556,544755279439118145865691332752),(1557,1121528813870055600),(1558,27505239328232134907527185),(1559,1094502817254269129),(1560,1094495120404390089),(1561,1094502817254269082),(1562,28455182449),(1563,183623408468015),(1564,1504258906229653551),(1565,1396163716999208998),(1566,6125438744705404038538038238920710),(1567,132506319429812),(1569,132505849667754),(1570,1121528813870227632),(1571,1139543762806513837),(1572,1819518574713471015),(1573,968358042658816138),(1574,118207768879242),(1575,1121523315305357481),(1576,1121498024188764299),(1577,10470228001),(1578,9335169527061702992089),(1579,1135043461982863577),(1580,4722659247634904170513),(1581,981884784526180375),(1582,4868293345967603203088656224075916),(1583,544971292731113504),(1584,1504258906229702670),(1585,124259512213643),(1586,1139544310817661106),(1587,10847144907794660253719),(1588,166029477404710),(1589,1040455773099180175),(1590,213858971246598),(1591,1121530463808970936),(1592,8966135553199758000274),(1593,1121529912375124149),(1594,213858702778378),(1595,1139543212379463849),(1596,1116992773347606578),(1597,9335137990317962666160),(1598,8043618185733815140384),(1599,27381252195),(1600,1414199006430904349),(1601,1139547611231649980),(1602,1139543212715114672),(1603,4612194960923368480800),(1604,2176950012070290743302),(1605,38687840102699596475850778),(1606,1094498968694907027),(1607,1139547611231740086),(1608,1000367381845531651190460612648),(1609,222654258888719),(1610,960732746783178471124440047654),(1611,139104395854000),(1612,981886983751221391),(1613,1094501717406695558),(1614,13557440685),(1615,819738703655338010),(1616,1121528812594897041),(1617,8117432186925086769185),(1618,132503232192657),(1619,139104060121269),(1620,1139543212044271796),(1621,235847391854606),(1622,65289410679054060817121425),(1623,747771401068381957083908726798),(1624,1085497268072161425),(1625,1121523314298642585),(1626,1135043461982658740),(1627,1288079525166833696),(1628,65288746582760457151651976),(1629,9150404801458388541468),(1630,14314966166514163875880),(1631,1121528813870096557),(1632,112713499369645),(1633,1139547611231649965),(1634,1819486138248028170),(1635,128102769434758),(1636,96718677800160054364004384),(1637,64986551913254707258335368),(1639,132506319282349),(1640,157233317150742),(1641,508942496047685664),(1642,1121530462130839705),(1643,1139547609419391129),(1644,8560329705972183736494),(1645,121510062260368),(1646,138553297944777),(1647,1121528813870317752),(1648,1360181098864492558),(1649,64987289796530653948436616),(1650,1121498023584923801),(1651,66497856833787026402918545),(1652,119859250946183),(1653,981886985562406939),(1654,66498483964537087903039633),(1655,76472675437228434505547921),(1656,7859263322892843270280),(1657,65288746528717261354746001),(1658,139104395690160),(1659,1139547611231264925),(1660,65288783476248604570755222),(1661,4464621008333423632416),(1662,102814874558598),(1663,65288783413198209518993543),(1664,62870046285209169762017416),(1665,1085470326144606353),(1666,4722884429816101527578),(1667,139104597156028),(1668,1121529912375025817),(1669,75263491412736369298186390),(1670,111829881506892948957519927),(1671,1121498024121827481),(1672,124258371403944),(1673,98967926169768),(1674,1918682085339187970058),(1676,614090803558139169737283010694),(1677,86447494243346117275418638),(1678,10470162465),(1679,120410147537030),(1680,76473745668169972097417368),(1681,1139543212379611305),(1682,1080990361923018823),(1683,1117012566838542363),(1684,91282754799923772919242790),(1685,869295894763380881),(1686,9335137993064527020204),(1687,76171292834325781498192026),(1688,76171477315281166639186055),(1689,66800715464475091397607563),(1690,1135026965348057115),(1691,1117012018358452376),(1692,7121285486749087408273),(1693,124258371461259),(1694,12691900403601294032920),(1695,14905478146905801613352),(1696,119859250954267),(1697,515036255498968831357015376006),(1698,1139547611231502509),(1699,1040455771018895529),(1700,1135039062660849834),(1701,7121285486749087408281),(1702,9187573050424897913012),(1703,1094495670428688586),(1705,515041091275998237371667669128),(1706,166029410254886),(1707,55616380669045303061651592),(1708,1139514621117661341),(1709,626446022704158281875865084041),(1710,56825306493165181198278796),(1711,1139531116342124698),(1712,1094495670428696791),(1713,544749839051600474697813344396),(1714,76473708765689471380701358),(1715,121510666264714),(1716,1499182),(1717,9335137993064728445102),(1718,7084401006901038776476),(1719,133605830647955),(1721,1121529913046286504),(1722,8966104026351018393747),(1723,8080642289268698595479),(1724,1139547611231117459),(1725,777444480735463047443700367400),(1726,73450766923757856256327884),(1727,9187564043226314383574),(1728,1035946675981140177),(1729,118761685377159),(1730,9335137985368885264541),(1731,1558296054712647739),(1732,10201727009),(1733,4021809092317688692764),(1734,3121344),(1735,9187573055923462799541),(1736,76171514204273961841959112),(1737,139100905865345),(1738,7969808679346279465096),(1739,1139547611231617193),(1740,71334740861516985543000203),(1741,132505983885485),(1742,9335174031209408135340),(1743,4722830386070548766731),(1744,1094495120403849351),(1745,76473745663670222505738424),(1746,1094495120404390032),(1747,136355549880457),(1748,9187451441139525550229),(1749,9298239979319126777888),(1750,1121529913314828501),(1751,869298644012302493),(1752,616567590404884153696295239827),(1753,1139543211641364653),(1754,1139547611097170101),(1755,75264635128894884081246356),(1756,9335151512111961055408),(1757,1288079525166628878),(1758,623997044324473749823011897524),(1759,133605495578802),(1760,62481180045574414184449226366842839073),(1761,8966203114341330002134),(1762,9187573041627999568058),(1763,1139547610090487922),(1764,1067421837338091579),(1765,8966158072297742328012),(1766,136349106503695),(1767,1532033),(1768,1062973769826812076),(1770,75264340170160131538329774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568132,get4 s2568132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ec0e285691055 0x10440e0808511ae 0x2b2c1f5826107ae 0x12e432282350b76) (w 0x21c406e819d0c92 0xd8c3e5819f032e 0xe44db41978192 0x8246168804833b)) (q (w 0x20842d483b71a3a 0x290c62a8d8515be 0x19d45db84bd04c2 0x6e457f829b0f6e) (w 0x364c2dc8cf50522 0x2f4406488cf1a46 0x137c40f419f832e 0x347445680db01da))) (q (q (w 0x1edc13083b90fee 0x36140cf8cf50536 0x8245e0888b0aba 0x12f41f584450b52) (w 0x348c6c98675176e 0x2f4446785b90192 0x26e422f419f832e 0x1de436d872104a6)) (q (w 0x24ac23282610efa 0x16e467a819f010a 0x2f440648d231b26 0x20120e0c197119e) (w 0x17dc1568235876e 0x2edc30583b90fee 0xa440dc8aff105e 0x3246918d9319ea)))) (q (q (q (w 0x65c4678bd10b72 0x151c36c41c18382 0x24ac23280850382 0x364c67a8261033e) (w 0x2f442dc80c91a46 0x37420cfc197119e 0x3241238cf50522 0x65c5e888cf0b72)) (q (w 0x7041cb8d6a8383 0x2f4446782470192 0x26e428741c1832e 0x31ec410813706c2) (w 0xdd46e788050a4a 0x1d1c3b0869f052e 0x25f42b685570ebe 0x71446785b91846))) (q (q (w 0x7042a383b90fee 0xeac3ee819f1056 0x4de064819717a2 0x2d4403b8ce10b51) (w 0x24643118bbb0f6e 0x155c3b086db026e 0x2bec4be886f0ada 0x2f442dc8c23052e)) (q (w 0x1fdc41581c5119e 0x151c06483b9032e 0x4de0cf81c10a9e 0x4dc67a8aff10cd) (w 0x16e40cf81c10a9e 0x3240cb88cf17a2 0x65e5388af4826f 0x4dc0cfc3bb0fd1))))) (q (q (q (q (w 0x32ac43540c98192 0x7065cc882e826f 0xb5e4a68d8f0371 0x369c2cd8203025d) (w 0x17641e58902860f 0x1a843b7857508d2 0x21409b43458192 0x32435441378192)) (q (w 0x5e410c815886c3 0x1dc21b1c0b5048a 0x113c61443698192 0xe5e17482e702fa) (w 0x324240860d1531 0x5041be835e87b3 0x4fc214851087bb 0x104609d845a87bf))) (q (q (w 0x25da20ec9f108bd 0x35ea214ca1b0c4e 0x10de0f682ad0632 0x283222dc0871315) (w 0x3244ce82ad049e 0x117e460882e849f 0x20ba257c54d1791 0x17b41644497892e)) (q (w 0xae615c882e8593 0x20ba15ec2bd105d 0x188441742bf857e 0x1566312882e89f3) (w 0x20ba2bac605105d 0x181c41745d98c06 0x15362a6882e8c07 0x18ca302c5ed0c5d)))) (q (q (q (w 0x17b431a46078bda 0x189643a882e8c43 0x20ba300c601105d 0x3241e945fd8bfa) (w 0xf3606483cc87a7 0x1292163c5ed058d 0x187441744a58bda 0x188e311882e8c3b)) (q (w 0x18f2313c0c90c81 0x32431f462f8192 0x1236246882e8c67 0x20ba248c491105d) (w 0x17b42514495892a 0x127624e882e8947 0x175a24dc49b105d 0x3242e945d78192))) (q (q (w 0x18d606486648ba7 0x19822eac0c90ba9 0x324331463d8192 0xb2e2f682ca8c7f) (w 0xf3a30fc61f105d 0x32447043cf8192 0x190e064870a8c83 0x153a324c939105d)) (q (w 0x17b448e454f8bda 0x19862f689488c97 0x20ba331c961105d 0x32438746659386) (w 0x19a64db882e8ccf 0x20ba352c0c9132d 0x17b44ff46a99436 0x1afe2f68a088d5b)))))) (q (q (q (q (q (w 0x20ba36cc78f105d 0x284441746e79442 0x1bae429882e8dd3 0x2112350c0c90d41) (w 0x23441746ef8192 0x19e60648678811b 0x264a379c0c90f41 0x324435470b8192)) (q (w 0x1cbe06487a28e1f 0x20ba399c0c9143d 0x2734417474b8eda 0x1db606489e88ebf) (w 0x20ba3b8c5ed14f9 0x299c4174779958e 0x1e3e50e882e8ef7 0x20ba3cbc5ed1415))) (q (q (w 0x2adc41747a19136 0x1ebe2f68a4a8f47 0x20ba3ddc5ed152d 0x17b4529414f829e) (w 0x1e9606487a48fb7 0x20ba3f5c5ed15dd 0x1e044174845962a 0x214e5b0882e8f03)) (q (w 0x20ba012c025105d 0x17b453d486b970a 0x21d62f68a9c90e3 0x18c2445cb39105d) (w 0x17b44dd46318bda 0x229e0648a989137 0x20ba41ec83d105d 0x26c441748ad94b2)))) (q (q (q (w 0x23065fe882e917f 0x2fca467cbfb105d 0x2e6c41748e18bda 0xc3e187882e9213) (w 0x30323d3c5ed0f4d 0x2af4417491d8bda 0x24e65ad882e9257 0x20ba49ecc15105d)) (q (w 0x3244cd4949955a 0x260e619882e92c3 0x20ba4c5cc31105d 0x291c417499396a6) (w 0x266e0648c12932f 0x20ba4d8c5ed1611 0x3243cd49b7985e 0x26e6641882e8f37))) (q (q (w 0x20ba45dc8bb105d 0x31c441749af935e 0x26fe647882e9377 0x20ba4e1c0c91711) (w 0x248c41749cd963e 0x274e0648b749247 0x1cf2457c0c9115d 0x324580473d8192)) (q (w 0x27c60648c5893d3 0x20ba4ffc0c91a09 0x34bc417497792ee 0x282e2f68c469413) (w 0x2eca481c0c91205 0xb044174a0d8bda 0x2846555882e8583 0x359250dcc65105d))))) (q (q (q (q (w 0x3244c84a1d8bda 0x1ec62f687b09323 0x2faa38bc5ed0e2d 0x35d44174a1f8bda) (w 0x28c66b7882e9443 0x1b5a01cc039105d 0x1ae441746d78192 0x291e6a7882e8d73)) (q (w 0x20ba30cc619105d 0x35f44174a4b99ee 0x25c6064897094a7 0x231e41780c9118d) (w 0x20ba2ffc5ff105d 0x17b43a046a78d4e 0x4606480108e83 0x1d4a52cc0c9157d))) (q (q (w 0x3242bd47538192 0x127e2f6849e8af7 0x2fd2533cc73105d 0x3240ef4a6f8bda) (w 0x1286250882e83bf 0x26724f5c9eb105d 0x324567499d8192 0x24a6494882e94f7)) (q (w 0x1d12371c0c90dc5 0x3240af47458192 0x26164c2882e82bf 0x26f2427c5ed109d) (w 0xccc41749bd8192 0x29f62f68c568667 0x2a2a54ac5ed1815 0x3242954a8b8bda)))) (q (q (q (w 0x309c417452b905e 0x233606488cc952f 0x20ba3f3c0c90fcd 0x2b844174a9995fa) (w 0x2aae661882e953b 0x20ba556cd79105d 0x36744174ab39a8a 0x2af66b0882e956f)) (q (w 0x20ba55fcb13105d 0x1b744174ac59a9a 0x2b1e5ed882e8dbb 0x234a567cbc9105d) (w 0x3243c448d38192 0x2b460648c788f13 0x20ba35ac0c90d69 0x29144174ad39b2e))) (q (q (w 0x2b860648c7c948b 0x20ba577c0c9193d 0xb0c4174af5991a 0x2bde6b9882e8587) (w 0x20ba57ec0c91b3d 0x368c4174b01969a 0x2c362f68d909613 0x20ba589c0c91915)) (q (w 0x2cb44174b1596aa 0x96e12d882e963f 0x20ba596c0c91741 0xc244174a819502) (w 0x2cae595882e8613 0x1b4a2a1c543105d 0x369441746d38192 0x2d36698882e9673))))))) (q (q (q (q (q (q (w 0x31525a9cdad105d 0x36c441745ed8bda 0x2d6e6d0882e96ab 0x20ba5b0cc9b105d) (w 0x3246e04b719b7e 0x2e166e1882e96eb 0x20ba283c0c90a0d 0x3244f34b899b8a)) (q (w 0x279e6e5882e8193 0x20ba57fcaff105d 0x6744174a3d947a 0xb5e16b882e833b) (w 0x20ba5c7cd09105d 0x12bc41744298852 0xd6c11283d0895f 0xc6417c868f06f2))) (q (q (w 0xd6e34f870d063a 0x204a417c4fb1959 0x68c4244b999b56 0x2e8618f88d29737) (w 0x9fe142827f0371 0x5e2142c055071d 0x17521c7c0b502b2 0x199a0f8c5d703e2)) (q (w 0x2040c645d7855a 0x2f261f28d369767 0x2f461f4842d0f5d 0xfa421685330f5d) (w 0x2b646c5863c97b7 0x1cc43794be38c1a 0x47c04e4be795e6 0x2fce00c800897d7)))) (q (q (q (w 0x26c04e8bbb1269 0x2fd611c83b2926b 0x26f25fdc2e70699 0x2d045824bfd810a) (w 0x176623d85d89817 0x1782606c42d148d 0x1d924dbc9b71316 0x30464188813116e)) (q (w 0x1dc5e3854d1055 0x207c60884650f6e 0x1fa4338860b136e 0xa4414082390326) (w 0xbd450c82610526 0x64e45985370b8e 0x6cc0db8d13122d 0x64e0c988b310de))) (q (q (w 0x19d44dbc2391465 0x8cc22f85c70326 0x64e2e381930cea 0x27dc2c58af90bc9) (w 0x187448485330472 0x64e2e381931556 0x32fc5e3c54f122d 0x30460c988831582)) (q (w 0x1fa403bc077115d 0x1edc64282610502 0x14bc4158a611776 0x171c60888b30cd6) (w 0x29862388aae8cd7 0x76c002801f01b1 0x25d43d582810f72 0xbd433589d71762))))) (q (q (q (q (w 0x162c53081b3036e 0x282c29b85c71166 0x8cc5e340d98326 0x171c06c8675197e) (w 0x2d3c50e40d98326 0x364470839f0a9e 0x182c319466b8326 0x4ac49b894a8f73)) (q (w 0x2f94455881f0ae6 0x2d2426b80710026 0x6dc1a6867d04be 0xdd450581b305ea) (w 0x17b459e83af073e 0x8cc2d2855f0aba 0x12cc260860b0bc6 0x36e450c87b107d6))) (q (q (w 0x238411c866b0b8e 0xf0a009c19301b2 0x4c06c88e1073e 0x4e0c98a0b05ea) (w 0x3660db839f0f4d 0x171c095c2911909 0xa4c67a419390e6 0xea433e41938326)) (q (w 0x280a0c9c193075e 0x24244a6834d8a9e 0x140400983af0b8e 0x171c1a689088cd7) (w 0xc5f4434d875e 0xa044ba8c9d03b6 0x19ac1a68bb1140a 0x171c00981b305ea)))) (q (q (q (w 0x285c50742818a02 0x20c462f8812869b 0xa040c98cf504c2 0x171c1d7812b075e) (w 0x19d40788c1a8257 0x4c1d482910b8e 0x1e344fa42818256 0x191a335c54f0026)) (q (w 0x3c433a48ab916e 0x171c2bf8cbf1782 0x1bd460e890e81e3 0xbd445b86470e06) (w 0x3644708375100a 0x19ac009812b01e2 0x3662e381930502 0xc84319884d079d))) (q (q (w 0x3214119845e81e3 0x19ae06c85c71466 0x2dc455984350589 0x2aac64b844b0a7e) (w 0x4c0db82f50cd6 0x19ae1a880d90256 0x19c425e8d9b0a7d 0x19ac11c86f58cea)) (q (w 0x19ae09580130b8e 0x202c11c89d101e1 0x64c2e38db30cea 0x2edc4bb89b6909b) (w 0x366c29f86230962 0x3640958013109a 0xe7c37a453f8cd6 0x4c2e3853f1002)))))) (q (q (q (q (q (w 0x14fe33582810256 0x2424426c39f1009 0x3642e3866b0a7e 0x220c22f8a328a7f) (w 0x182c56085c70472 0x22ea335c0d90a7e 0x1c0c3d58647062e 0x20843ee8619192e)) (q (w 0x19bc292884d0472 0x19ac560839f0b8e 0x64c009853f0c16 0x36606c82810256) (w 0x4ac06c83750de9 0x4da06cc5c70026 0xbfa095c195026a 0x2bfa09ac30118ce))) (q (q (w 0x14dc2dc83ad0fb6 0x21cc50285391776 0xa4c03280a48503 0xa642c785e88a7f) (w 0xc4140853f0372 0x21cc2d58a051776 0x33d2140c539031e 0x18661d585c78536)) (q (w 0x3340b980b91815 0x64c30c8d8900da 0x63c29d82810756 0xc45b14281800e) (w 0x186614d8bbb07d6 0x234228ac5150c05 0x145440246478536 0x2d5c07a881f076e)))) (q (q (q (w 0x14bc41088311816 0x186406884b1097a 0x1bc002852518a6 0x1c0c78d1d0c8e) (w 0xee43fb8c170326 0x4ba140c2810cfa 0x156c2f181b9040a 0xf8433684bf074a)) (q (w 0x64c62985159682 0x63c33e8d1d0536 0xa5c1f0452f8502 0x5cc0698b410372) (w 0x63c0ac85c700da 0xeac29d85370502 0x1b60c9852f076e 0x4bc01c84150d7d))) (q (q (w 0x34c582810510aa 0x14541f582970372 0x63c03680031682 0x14ec29b85390502) (w 0x1b61dc81930a5e 0x14bc1d585c71b11 0x312c093406d80da 0x326228ac16f00ba)) (q (w 0x36540b980f919fa 0xa640dc83ad01a6 0x14dc28a8b9112c6 0x63c2d580310a7e) (w 0xa041f588731776 0x1b429785390a76 0x4142ee80208a2b 0x32e46ca8bdf194e))))) (q (q (q (q (w 0x14fc14082990372 0x860c7852f0062 0x5bc02e8bf3024d 0x14540108b910146) (w 0x2eec2d58031031e 0x14ec14083eb10e6 0x290c036852f0a72 0x14bc29d853907d6)) (q (w 0xee45d681da8043 0x93e12789bc80db 0x20140a083bb0fd2 0xedc29b85ab1042) (w 0x16ac1dc87f701ba 0x952140c7cb18a6 0x31d434781bd04da 0x83412785158306))) (q (q (w 0x267436d838306fe 0xeec3f4867913fe 0x1fdc41688050266 0x94a1bfc3b70772) (w 0xd5c16a83910456 0x152462485f68457 0x1bfc115835d0416 0x7140e186930eae)) (q (w 0xc1409e81810272 0x1b6c156824f0cce 0x1ddc33c869f0de2 0x2dec2fb422b8de6) (w 0x1d5c16a82db16ee 0x82c10686930a2a 0x38c0bf89ff133a 0x1bc43bb822b01d2)))) (q (q (q (w 0xab433c86f30db6 0x1f5c3f0819f0457 0x1fdc1e2865906fe 0x19f416dc3b70772) (w 0x22940c5437f8042 0x28c405d89928707 0xfaa05dc85316be 0x28a42dc875f069a)) (q (w 0x151c5c5434d8a9a 0x187452188908723 0x3372297c5b91292 0x156e3d58b031112) (w 0x20a4413832712dd 0x2332070c0e117ce 0x2f9c306896f05f2 0x1f243e987d10902))) (q (q (w 0x1ddc37945c78f82 0xae01581248c33 0xf3a323c9330bf5 0x15b4319466b8642) (w 0x1c341e6466d8f16 0x1b342da46f58cf2 0x139c0f745b58a92 0x2ef46bf8a7e83df)) (q (w 0x210c49d881a8d9b 0x296432e88cc8dff 0x1976156848113fe 0x3742114c2290421) (w 0x98445747c18776 0x1de13980768f93 0x136026805702e9 0x1d52139c8cb0e1d)))))))) (q (q (q (q (q (q (q (w 0x210c40047558346 0x36ec5b746ff8dfe 0x1f6e0d281748faf 0x1f860c7804d0cf9) (w 0xc14421c2ad1009 0x1a6441587f7038a 0x2ff40cf484d8de6 0x1f5c41048538262)) (q (w 0x82434e86db04a6 0x21402d870f0cf2 0x2b7c1dd87e90116 0xe5442487db09ea) (w 0x215403181a502e6 0x220c14a8b629107 0x26241d183a70372 0x2154031885302e6))) (q (q (w 0x36c0888119022e 0xc08081a5020a 0x1c8c23041198772 0x220e04288538e1e) (w 0x224626b83ed033e 0x1294097802f08d6 0xe9c01c8b410372 0x21240b987db0746)) (q (w 0x21260d283e900c6 0x13542b4884d033d 0x224644880db0772 0x123435c854d133d) (w 0x41442483eb1122 0xee400181010232 0x7dc0fe8d4b08d6 0x45401a802f040a)))) (q (q (q (w 0x1ae61dc80030202 0xb2c29b860505e5 0x129401c46058f42 0x1741dd82a09093) (w 0x256c599817300c2 0x4040d281150d72 0x2d02150c3b90006 0x694150812f12aa)) (q (w 0x4641dc80030202 0x1ae63cb884c8543 0x10cc1dc8039076e 0x5e402d844507d6) (w 0x8c469587e90116 0x6941f0827d00c2 0x21360018d1e84fb 0x108a0b7c16f144d))) (q (q (w 0x5e452e84771aee 0x1ea4086884d02de 0xf8406981b903fe 0x5e20b7c1a5021e) (w 0xfaa426c0631a66 0x8241db884d0d72 0xee433c86db04a6 0x214a35cc1a501b6)) (q (w 0x11ac1f5842307da 0xe40bc806308ee 0x22c042816f0d72 0x1ea40ff82830fd2) (w 0xf84130827d0372 0x4640d2810501b6 0x354069810d021e 0xee400181010542))))) (q (q (q (q (w 0x7143eb8d2882df 0x289c3fb882b115e 0x1c3c33c869d0db6 0x1fa404280db0772) (w 0xfdc2c4427d872a 0x9f623b8b3304fa 0x167c42d83ed1105 0x313c218805b08ae)) (q (w 0x11ac23b808b0fd2 0x1b6c4ec8d288117 0x1c3c33c8b6f0d3a 0x22c41588af038a) (w 0x9f41f58a270fee 0x36c1dc87e9010a 0x4141dd83951666 0x40406a810d0232))) (q (q (w 0x5b40b883b90006 0x2d8a045c2a102de 0xa54479809b11de 0xe9c599816d0116) (w 0xa84086816f0756 0xee40018101034a 0x4c45fe87e88117 0x22e04583bb01b6)) (q (w 0x1c5208cc54d1159 0xd41f5416f8b1a 0x78c6c08207091a 0x11d213ec8550942) (w 0x1e5a141c035005e 0x5c40f183eb144e 0xa0c097820701aa 0x17a42dd885504fa)))) (q (q (q (w 0xeec00183b912fa 0x6941a1829707c2 0x267c25a812e82e3 0x20aa13ec85507d6) (w 0x16a410487f70dae 0xa0e04285bb0862 0x160c2c7820504fa 0xd0c1db82c502e2)) (q (w 0x1fa40d283b9036a 0x1c040b9427d8776 0x17745ef885500c6 0xa5e0698003198e) (w 0x2154581806302f9 0x34c001803717be 0x135c30288488543 0x13d4614812f082a))) (q (q (w 0x1c5415083e507ce 0xa440dc80d3052e 0xee44ad83b70536 0x2e9214bcb33034a) (w 0x1840b9805700aa 0x2ccc14b810f1682 0x4040d2808b04fa 0x15e1dc8003020a)) (q (w 0x90c489408b9896 0x16f4489424380d6 0x2ae4121817d0ea2 0x41400c8b41074e) (w 0x43c0d283b90116 0x20ca00cc3db022a 0x2122121c6330c1a 0x237a13ec3e90a6a)))))) (q (q (q (q (q (w 0xa442e442978b76 0x171c07087f68543 0x375443340e185ca 0x16ec3a88bd50516) (w 0xeec2a78dd087b7 0x35a211c1b714ce 0xe9c03583e1068e 0xfa421188670372)) (q (w 0x59e1ed81670b76 0xa5c0bc828b14e5 0x113c0da81b70746 0xf9449f84430b52) (w 0xa0c11044238b76 0x237c0d983bb0fd2 0x110c2d4842310ce 0xee41ed8167127e))) (q (q (w 0x59e1db85bb07ca 0xa0e2dd8ae90371 0x643c78a3f17a1 0x110c1b182190012) (w 0xf8412280b501ae 0xe9c03582a10ea2 0xedc1f482830522 0xe5a00cc5bb02ce)) (q (w 0x1d442f383e108de 0x5e2141c3a3036e 0x110c227844b150a 0xa2c1d181b70b76) (w 0x16a4224838e8523 0xd8e2dd82211886 0x16ec1b18b0716d5 0x207a1b1c3a3036e)))) (q (q (q (w 0xd8a070c6bf01c2 0x64141828b0522 0x3821b1c5bb076e 0x29cc2d340e187d2) (w 0xba40b980e10aba 0xe8c0db83b9067a 0x15c069890a85d3 0x8840708003000e)) (q (w 0xba46e885a90aba 0x14ec29a8453088a 0x28f414885e106c6 0x6dc141828b0536) (w 0x2ba41db83b90032 0x96a00cc5bb02ce 0x305c622857f0cc2 0x661f481670032))) (q (q (w 0x6a43ee813315dd 0x3860c783b9034e 0x129c05788e70911 0x2041f9874504e6) (w 0x2be320876d007a 0x1d4a0b3c41d08c1 0x254c30141a785f6 0x29740a3817684b7)) (q (w 0x2a2421b8a8c8507 0xdd467a428b86fa 0xf4c335829184c2 0x12f44f342e98642) (w 0x1ba451488cf07d6 0x15b43dc43638a9a 0xdfe29b837e872f 0x1dea1edc2271635))))) (q (q (q (q (w 0xedc409441d970a 0x1e3c22688988847 0x166c45f44498a9a 0x298a230c5cd0366) (w 0x11d62a681b50572 0x11d468881d30589 0x120a23ac54d1252 0x4fc0c444778d2a)) (q (w 0x2eec2f3448380f6 0x12e429c86768913 0x1f2c06e876c8943 0x12f631683ea8973) (w 0x54a29cc42d07d5 0x220a9c5211662 0x123c56b45898936 0x20144c88820891f))) (q (q (w 0x24a41cb85748b1b 0xc0c15181bb0a9a 0xe5e34c878b0602 0x15342a18987163d) (w 0xfac58f8b808b1f 0x136c51f85888b37 0x22dc48188308b13 0x16ec1508a3c8b4f)) (q (w 0x21142dd87850b4e 0xa86375856d0a9a 0x125c15086450049 0x1bac47d84e103b2) (w 0xfc458084e3163e 0x15340018a3f07fa 0x1aec0e781b88543 0x73e2b08889178a)))) (q (q (q (w 0x204c45b86831061 0xf943c68bc48ac3 0x4940c785608b4f 0x6e41dd82050406) (w 0x73c49485a70d76 0x182427082bf016e 0x138c24d8af50582 0x6742c480091792)) (q (w 0x1e3c2218431088a 0x166c1f28b3b0b7e 0xa842a686e70b1e 0x126c59586a8833b) (w 0x11d20e7c54d000e 0x34622b0c2c51536 0x8742b088ad036a 0x166c1f28b3b088e))) (q (q (w 0x242a68939091a 0x136a2b0c2a1039e 0x162658f859b091a 0x242238d3b0ac1) (w 0x73c2c4854d0b76 0x1b4c41244478542 0x11ac13c887f010a 0x351c1028ca3013e)) (q (w 0x22b40dc83b308ea 0xee43f4854d122a 0x95c4368c1e813f 0xbc46518285010a) (w 0x2fb42ba81bb12a2 0xee404f81b50572 0x2afc3f485bb088e 0x87c3c7844d0096))))))) (q (q (q (q (q (q (w 0x15402c821d0432 0xfa415081cf0012 0x15342c48b3b0412 0x26b44d781b8813f) (w 0x143440141cf8a9a 0x1bfc6a080850bb6 0x15d46b188e90cfa 0x11ec5628a6709f2)) (q (w 0x73c0fc893909a2 0x86410f8abf0fd2 0x24440258431043a 0x2cec10482a1000e) (w 0x67404f854d0b12 0x76c0d989988097 0x182449482bf04ba 0x126c57a82c116aa))) (q (q (w 0xa8404f804b0012 0x6742a685891676 0x264c45e8b5e8097 0x162459d804b127a) (w 0x234a025c54d0542 0x1a843818685102e 0x6760428010813f 0x81613881cf8cf2)) (q (w 0x1f6041807d0d0d 0x95c09b804118e9 0x2a41688b2500fa 0x205c18182ff18be) (w 0x8143fd82d31076 0x1cbc44e86f30d32 0x27f2041c3c5013e 0x15644bb42859406)))) (q (q (q (w 0x10ec38842b98852 0x266c2858511007a 0x120427384e512e6 0x14445dc8738857f) (w 0xb064b984ed08c6 0x32a2168c61f0c05 0x22a40c34285850a 0x135430443b38602)) (q (w 0x10a6025854d0dd6 0xa8400f83fd11f5 0x1fb43918926803f 0x2e605c81c08543) (w 0x1e4a223c1370fd1 0x1da42bc446b8d42 0x1346076864088eb 0x3d460044f9810a))) (q (q (w 0x15861ba835c8a1b 0x147c5e8849307d5 0x4dc0cf449394ba 0x163e24d80c48b13) (w 0x15a2a2c56b0a89 0x21245714057800e 0xf441ab82528b37 0x1c3436d818907a3)) (q (w 0x169e49386790d3a 0x171e40987e70f6d 0xc122e4c13313d1 0x125c28f45db855e) (w 0x18b657a80ba8c0b 0x2b52330c027145d 0x17c418046838296 0x1762180c3210c4e))))) (q (q (q (q (w 0x176642b8a510c16 0x17c64b082f90ed9 0x24e2342c54d1079 0xa3449746b98a9a) (w 0xd2453c812e8da7 0x26d419c87f28dcf 0xf8c393846c8dd3 0x1c461f9899a88db)) (q (w 0x1fea10ec21d1241 0x29c44da47279616 0x29c466f4739988a 0xbac39c4751988a) (w 0x221433547518ea2 0xa644a34769921e 0x1ee600886788f1b 0x36523ebc0dd0e79))) (q (q (w 0xfaa3f9c0f9004e 0x13bc184481781aa 0x20f634c86f28613 0xab45bb81090609) (w 0x23046a141098de2 0x2974538898b148a 0xc2406b80390a6a 0xe04106851481af)) (q (w 0x19e44ff899d0db6 0x1fdc1e2822b049e 0xe144ff424f8772 0x1fdc1e2822b049e) (w 0x12bc2cb424f8772 0xd3c695430989e6 0x834483434f8772 0x83448243858416)))) (q (q (q (w 0x1a7c1af89e90416 0x1ecc18145158cf2 0x15d437888458a9a 0xb7c424c5d70cf2) (w 0x6e41d183e105d6 0xee4418834f064e 0x20143e580dd0fd2 0x19406b42df876e)) (q (w 0xcfc1ea85d70372 0x20143e580dd062e 0x28aa06bc2df076e 0x35c16fc3e11a56) (w 0xee43fb83bb031e 0x1bc442288ac81af 0x19e419382a3055a 0x3741dc883115a2))) (q (q (w 0x22bc64981b0867f 0x182c31e85d10b66 0x15b4565864f105a 0x182c31e434f9066) (w 0x16ce3e085750b5e 0x20ac3d9834f0aad 0x1d6c2d985470a9a 0xee435086f30f26)) (q (w 0x161c214434f9066 0xaac152834e8853 0x7940d982a3055a 0x1ecc4d28678869f) (w 0x10a402b8b568b67 0x16cc48e801f0096 0xeec3f4833f069e 0xee43fb87cb01ba)))))) (q (q (q (q (q (w 0xf841d58375036a 0x35c69c8805031e 0x1ecc41e8302867f 0xd3e1dc85d71252) (w 0xc5c10181f5046a 0x1fdc06e80d7067e 0xeec3f487cb0772 0x16540ee834e81af)) (q (w 0x77640287e90772 0x80e40285d7003e 0x2614279801f0b2d 0x175c101823594ce) (w 0xa3c14a81b90536 0x82c3474203900a 0xab412789c318da 0xee43fb83c50456))) (q (q (w 0xc8c4188235049f 0x56c0058203064e 0x6e416680dd105a 0xa5414783b7100a) (w 0xeec3f480d70536 0x2e1dc87f70f96 0x80e53383091309 0x93c33c81c30211)) (q (w 0xc9c19188310406 0x20b43e583b90fee 0x201416683bb0fd2 0x12c26a88fa8213) (w 0x175c10181dd0572 0x201400581db0212 0xa3c0dc80dd076e 0x56c06b829b052a)))) (q (q (q (w 0xeec3e583b90fee 0x35e2a68a628017 0x2e6c4800b18a5 0x2daa084c0570011) (w 0x2aec38b800911e6 0x26c052844d0886 0xbc27a885500ce 0x77663a89bc83b7)) (q (w 0x208435b83df0282 0x1c3c3a381a1100a 0x76c65a860308f6 0x26c2218abb00e2) (w 0x28dc27b84f510aa 0x58c09684bf02da 0x332c162808b024a 0xbc1a184dd0756))) (q (q (w 0xf140da82950f52 0x2c0ad8091020e 0x5b60c783b90fee 0x28c033887d07d5) (w 0x35408e810f0136 0x360a087c3e102aa 0x194004817d0242 0x76e0b68b328343)) (q (w 0xf8419e816d0371 0x80e005818f03b6 0x150455c8a5d0341 0x2920d0c009004e) (w 0x5cc52e811d10fa 0x68402b814b02f2 0xf84005820300ca 0x2eaa08ec18f03b6))))) (q (q (q (q (w 0x3d4066828309ea 0x63c00581db023a 0x30409184da823b 0x1941c78d5d13c2) (w 0x1c07a80cd0372 0x136c258859a8343 0x1eac4ee41db82aa 0x5540ed88550246)) (q (w 0x326467381b883b7 0x48426d859b021e 0xcf40d081db01aa 0xcf40d0808b07c2) (w 0x5b40c7800b07c2 0xedc0b68b33023a 0x47607c879e821f 0x2fc1798a7d0071))) (q (q (w 0xa0c05a81730a76 0xc404a84f710aa 0x34c07a8ccb0252 0xb2c53e82f2812b) (w 0x13d40a58a050072 0x4a40b9817d09ee 0x254004805700ba 0xee419e80d3023a)) (q (w 0x63c00583b70372 0x2ccc087828f02da 0x126c301405782da 0x18dc4b082a3055a) (w 0x2560998659070e 0x2154091894100d1 0xb6c24d84db00d3 0x3d404a88330326)))) (q (q (q (w 0xd1c1dc87f711b6 0x2c0c7828f07c2 0xfaa04ac3b7100a 0x294122840f0b96) (w 0x2408a805f11e6 0x17e4d084db09ae 0x25c42fe852514ed 0x11ec24b882116da)) (q (w 0xb6c50d806900be 0x2014099800b0326 0xa3c1f083b70436 0x21ec301405f831e) (w 0x231c41084970e92 0x20cc1c38961055a 0x4cc04a821b00be 0xee43fb83b7100a))) (q (q (w 0x6e414783e1068e 0x2c0c780570f52 0x1a615688cc80bf 0x17e02f80570fb9) (w 0x2b9a04ac4f715a5 0x296c0978a1b01a2 0x34b4691854e816b 0xedc16d83b481a3)) (q (w 0xed2087c05700be 0x43c1dd83b701a2 0x34602f80570372 0x1f74402813313fd) (w 0xee43fb80d10726 0x34602f837500ae 0x26cc0f180031739 0x1f02087c593040e))))))))) (q (q (q (q (q (q (q (q (w 0x215408785bf0a9a 0xbc05a809509ea 0xeec1dc81b9076a 0x63c005805701a2) (w 0x25602f83d707aa 0x10b44238b591711 0x217c4108557092e 0x20ac3d98c35118e)) (q (w 0x23b46a4845f0a8e 0xea411982411066 0xeec3f483d5012a 0xee43ee882d100a) (w 0xedc068805f00ae 0x135c2ae899e812b 0x2eec278848d061e 0x9042f18a190bce))) (q (q (w 0xedc14d80d100be 0x2d2087c00b012a 0xbc1a188d110aa 0xedc08781b9076a) (w 0x17c06880950536 0x15c00583b9031e 0x17a42a6859880bf 0x15d4301848d1776)) (q (w 0x2f2c2cc40958d66 0x1acc5dd85e70bd2 0xf840da82ef05da 0x63c005833d0536) (w 0x122c26140b580be 0x20c2068c52511d2 0x13c4068810f980e 0x20cc3598095016a)))) (q (q (q (w 0xe9417782ed05c2 0x63c14d83e106ea 0x17c19e81b500ae 0x125c41040958016) (w 0x1c2c4ff852b0c06 0x1fdc3ee88050266 0xb8441983750772 0x63c1f083a505de)) (q (w 0x2c02f833d00ae 0x15b44948846816b 0x1a84036876f0baa 0x1acc2d788550fe6) (w 0x1b742ac8aff08a2 0xcf40c783a505b6 0x1b6c634406d8016 0x20cc1c386791626))) (q (q (w 0x1f74402813300da 0x98402f83b90fee 0x1fa402b8095105a 0x15e1db80b50512) (w 0x70c3478c6d03b9 0x954106820b037a 0x17e33c86db04a6 0x1fdc40287b700e6)) (q (w 0x1fa413082cd0772 0xcf41d183e1076e 0x2c02b8d1d031e 0xac0dc406d8776) (w 0x422015c0f91682 0x15c68e800b01ea 0x2d61db8ce8812b 0xd0c09281fd07c1))))) (q (q (q (q (w 0x338c5ec891e81a3 0x30406881b900d6 0x12405a80950012 0x2c0c7817702fa) (w 0x12603680571a3a 0x42658884550b51 0x2fc30189ff1009 0x4240ba81310182)) (q (w 0x4a427b8855196a 0x1c59982210686 0xdd41dd83b90fee 0xac04a83950756) (w 0x15c68e8049074e 0x4260c7800b00da 0x145403980e91379 0x4c408ac8050f6e))) (q (q (w 0x4a442a806302ea 0x245998b4103ca 0x1fa41dc87f70212 0x2541ca83750776) (w 0x347402483a70056 0x63c005806d00ae 0x18e44a8d1c8093 0x18c3ed8b1115a9)) (q (w 0xf544858125006a 0x63c1d3802b012a 0x1b402b8d1d0016 0x23d41f540358092) (w 0x2154093802d002e 0x18c07c802b00d6 0x12401a817702fa 0x15c68e800b031e)))) (q (q (q (w 0x3e45c9402d80da 0x105426f403589ea 0xd404a81270093 0x2c0c78a5d09ea) (w 0x18e01680571a3a 0x20ca024c4f50091 0x149401c806b95b2 0x13dc41886a10f26)) (q (w 0xd0c068812906ea 0x63c0248037140a 0xb402b8d1d0016 0x20ca01bc09500c6) (w 0xc5c031803912de 0x20c427a8a0509c6 0x34740168127068e 0x63c04a8037024a))) (q (q (w 0x5ca01bc00b00ae 0xe9c031823b016a 0x34740c7806d0056 0x126005803700ae) (w 0x1e1c51f8bf91055 0x18344b786a109c6 0x18c18b882d0072 0xb401a8a051066)) (q (w 0xf841a3883101f2 0xdc01583a70092 0x2c0c78d1d00da 0x336c3c440b580ae) (w 0x20c401c860d016a 0x1241f08317068e 0xd41d38a051066 0x149403180370056)))))) (q (q (q (q (q (w 0x3474005818f005a 0xfaa015c06d00ae 0x48451f8541052e 0xb607c83e10686) (w 0x2f5c3c584e30c4d 0xf5431f81b90f32 0x63c0168375074e 0x2c01580d500da)) (q (w 0xd631c80571a3a 0x18fc0b8866d0f31 0xfaa01bc3751666 0xf84090887d0032) (w 0xd404a8009006e 0xedc16280d50f12 0xac06683b9031e 0x1b402b8d1d0016))) (q (q (w 0x4540bf88488033 0xf841ba88050fee 0x1fa40dc81e50686 0x219c1db82c50776) (w 0x18dc06683b9031e 0x3474005802b01aa 0xd6036863900ae 0x102c63a85291171)) (q (w 0x52c31989bd1042 0x5e43c384ab0262 0xec03086a10dde 0xd41d3802d0012) (w 0x6429287b700e6 0xac06680d5031e 0x1b443383bb0fd2 0x18e400580571a3a)))) (q (q (q (w 0x6632c83b90fee 0x9ac45082cf0229 0x201433c805f0d3e 0xb63f487b700e6) (w 0x183432c86390231 0xc0c1068c74806b 0xd441587b30dae 0x1bc413582650d1e)) (q (w 0x2014039867900be 0x1fa400c86170f6e 0x3341db82c50776 0x2c01583b90fee) (w 0x6603680571a3a 0x1bc40bf82490609 0x19e408a805f1386 0xab43db8073100a))) (q (q (w 0xdd425f8805005a 0xc5c192831b07c2 0x35432c86370032 0x63c1db802b019a) (w 0x1b443383bb0fd2 0x18e400580571a3a 0xf8200cc3b90fee 0x63c1d58193167e)) (q (w 0xf82016c8671a3a 0x20c41a3816f1b5e 0x219c01688330032 0x3474005806d031e) (w 0x5c663401980ae 0x2a1c045812d09be 0x3340c784f7068e 0x15c68e800b0056))))) (q (q (q (q (w 0x2c07c8094802f 0xb62178ad48017 0xa9430b838105b9 0x201402f86f30636) (w 0x303201ac7b700e6 0xedc01a403794ba 0x31c1dd87e91082 0xee43fb80171062)) (q (w 0xac02b8019105a 0xedc1158804802f 0xee43fb83c50096 0x20b40058d1d02b6) (w 0x5c1dd87e90032 0x1dc3db400b80ae 0xee43fb800b1056 0x67c00c882d00ae))) (q (q (w 0x28c227809a8017 0x21cc3308854802f 0x2c0c78a470b56 0x16aa00ccb5b1182) (w 0x230400c8a5d09ea 0x297200cc00b0cfa 0x2c2d5867d0a82 0x15a42a78acc8057)) (q (w 0x146400e801b0006 0x2240a680191402 0x19f442a8067013a 0x21cc2d58027031e) (w 0x177458740198016 0x280428c84570032 0x27405284f70056 0x63c33e885500ce)))) (q (q (q (w 0x2c43985ab004e 0x2c20d867c8033 0xd44ae8bf4806b 0x645cd817901a6) (w 0x63c42a8067014a 0x21cc013867d0056 0x6e200cc00b0b56 0x2940bc81fb0472)) (q (w 0x6e41fc89008057 0xd6033806507d6 0xd4024cd830139 0x1fcc093812d01aa) (w 0x21cc07c80270032 0x2c0c785ab0cfa 0x63c01380488033 0x2c2d5800b10e6))) (q (q (w 0x15e00585aa8093 0x4b409380d50069 0x3e443980270fe6 0x2c0c7804900ae) (w 0x5f201ac00b0cfa 0x34c198811d17f6 0x3e429f82990372 0x63c01380a509ee)) (q (w 0x21cc33e885500ce 0x2cea024c00b006a 0x8e418a82210c02 0xef40ac838f0056) (w 0xa7c00d80050006 0x63c04e8089014a 0xae439867d00ce 0x20aa030c071115d))))))) (q (q (q (q (q (q (w 0x1fdc03080638096 0x1c5c13e80490056 0x3e400c80051402 0x2243f480a504c2) (w 0x19c0c78027013a 0x2c439867d10aa 0x6600585ab006a 0x16aa015c00b10e5)) (q (w 0xae005802b004e 0x344c2268a2f0b51 0x5c3f9812d03f6 0x3546c1854107d6) (w 0x16ac01580f9024e 0x2c43980190cfa 0x9846044035831e 0x741fe80171056))) (q (q (w 0x20c40158465031e 0x2eec416885509ee 0x21cc2d5803509e2 0x16aa00ec00b0032) (w 0x204a015c00b145a 0x1a041b480498796 0x138c23280618ade 0x2eec41684f71062)) (q (w 0x21cc2d5803509e2 0x12a036c00b0032 0x1b441584f1094a 0xd400e802b000a) (w 0x1ce00585ab01f2 0x1834453854715d9 0x1b44158073148e 0xac23d866f1066)))) (q (q (q (w 0x13dc41887ab003a 0x2eec42a844d10c2 0x21cc2d5803509e2 0x18ba00ec00b0032) (w 0x159c2b686a10f0e 0x13dc41884e303aa 0x17f400585ab006a 0x217441583fd09c2)) (q (w 0x254430383af0372 0x19f400e860b05de 0x13dc41884e301f2 0xd42788bbb105a) (w 0x2c00c88730b56 0x13842528448803b 0x2ffc030882b07fa 0x3e423280050cea))) (q (q (w 0x218427b883109c6 0x13c45dd882d089a 0x21543d5801d10e6 0x16ac01a867d0032) (w 0x1a44fc406d8016 0xac0ec847b0fee 0x20ac2b683fd0ad2 0x25bc30680610c5e)) (q (w 0x19dc35088330f0e 0x1b41c78a470c96 0x20b400e817d01a6 0x2eec430844f089a) (w 0x13dc27888551062 0x21cc01a84e30f56 0x6423285ab0cfa 0x66005818f0006))))) (q (q (q (q (w 0x147200eca270cf9 0x22015c499028e 0x19f400c802b144e 0x17c3f440358016) (w 0x175c22d82d90796 0x6040bf82090c7e 0x1a844b081130f26 0x19f4409837d055a)) (q (w 0x240058873100a 0x327405240698032 0xcc4679887d0372 0x63c03487f701f6) (w 0x17429a88550a4a 0x21cc2d58a5d0062 0x240a58035157e 0x1a6005867d0032))) (q (q (w 0x33452e885515b5 0xd429a806901ea 0x2c439867d0b56 0x51c5d78832806b) (w 0x1a6005867d0932 0x52c41985370a41 0x6401a80690012 0x347a01ac00b0cfa)) (q (w 0x1a601a801900d2 0x1d540bc80d317e9 0xc4671406d80ba 0x8fa039c53514ba) (w 0x314039817705c2 0x10cc00480cd0932 0x19f42d58019031e 0x225432c800b10e6)))) (q (q (q (w 0x2c33e803500d2 0x259c1f540358032 0x27fc1e485d680d3 0x226386867880e7) (w 0x112c227895f0949 0xa843f4408b87d2 0x2c1f684650782 0x1efc0608d5a812b)) (q (w 0x3161d78d58816b 0x31e41885070095 0x10042d584f709a6 0x2c419840f0032) (w 0x1df434f83dc81a3 0x11ec156860d0bf2 0x141a084c4db0096 0x3d426a86b906fa))) (q (q (w 0x208440285ab0212 0x2c41987f7006a 0x11cc2de86e88213 0x1d5208ac44d07d6) (w 0x4765dd8b0d01aa 0x1b4028810d1095 0x11cc22589e30eaa 0x16ac0c78701023a)) (q (w 0x1ae4439867d00ba 0x45407a84d50012 0xdf406881091062 0x208404a87f71066) (w 0x642008805006a 0x16ac33e8873081e 0x30425241158016 0x11cc1f4808b8116)))))) (q (q (q (q (q (w 0x45426d804b0e82 0x16ac0c781091062 0x103c00c84010cfa 0x1fdc419837d01a2) (w 0x201401a8821012a 0x2bc40dc40d18016 0x4265028cd71542 0x1ab41e186d30cf5)) (q (w 0x4243c2854d0aba 0x103c00c8401140a 0x2c2d5867d10e6 0x16e42394109806a) (w 0x2540848115889a 0x1172084c40f01a2 0x267439187770a12 0x278c104870f0de6))) (q (q (w 0x1534156810910aa 0x34408a87850a8e 0x103c20080950fee 0x16ac232801907da) (w 0x2c01a8821100a 0x16ac27b80c6812b 0x18a063c37d0016 0x20c4271882d00c2)) (q (w 0x22c00585ab09ee 0x19f4232818f09c2 0x215427888731776 0x212a030c00b0b56) (w 0xdd464c86f504c2 0x1fdc0aa81750642 0x45c07d80f50222 0x19f401a818f00c2)))) (q (q (q (w 0x1eac27b8831012a 0x2c2d58855089e 0x18e24684d680c3 0x36c25888e300e5) (w 0x18c0c784df09ae 0x1fdc5dd806381aa 0x19f402e85ab1446 0x1fa2045c00b10e6)) (q (w 0x1bd41b0826104be 0x5d41ba8c9900aa 0x346350870302aa 0x7ac1bc81c31209) (w 0x9fc1b483cd0fd2 0xf0a01dc03b04c2 0x43401d809b010e 0x63c41680d101a6))) (q (q (w 0x19f402e88050b56 0x199c350870310e6 0x20c419083030376 0x19e437887f701b6) (w 0x31445ef403b88ca 0x78204cc27f0132 0x113402a825f08be 0xc4086847302ea)) (q (w 0x21c04c809b005e 0x19f402e85ab031e 0x27643f4408790e6 0x1c3c34e803b010e) (w 0x22c2d58a231042 0x36c40280190012 0x135c2cd86bf09be 0xd404a800b00c2))))) (q (q (q (q (w 0x21e13b868e8077 0xea02ac0551399 0x64004805d00c6 0x1fdc40288730cfa) (w 0x16ac04a80611446 0x3d426f403b8016 0x16ac04a80610076 0xee00588130016)) (q (w 0x186306874d1025 0x10c40048c4d16c9 0x1842d785a3139e 0x63c2b78bf9062e) (w 0x19f42a780570032 0x20ac01a86a10f0e 0x18600588310c1a 0x18f2031ca15127d))) (q (q (w 0x20b2045c60d13be 0x153c01d806100c6 0x1e4c419808b0b5e 0x201401a88310d42) (w 0xa4c35d40618016 0x15b441685e5051a 0x184271862f10ba 0x1834439854f0076)) (q (w 0x20c43c9808b0b5e 0x20ac35087871066 0x1362030c00b100a 0x246268401016a) (w 0x168c4e7843107ca 0x21cc33e8019031e 0xf8c39d40638016 0x1a0431984ad09d6)))) (q (q (q (w 0x204c1e5846708d2 0x18c2d78ba70ba6 0x153c08384c50ade 0x1a843c3876f1062) (w 0x15c00580611056 0x27d2031c82d006a 0x2562a780210fd6 0x215450285bf0d59)) (q (w 0x25403184f109ea 0xd4005867d00c2 0x3d40e0406180ae 0x1a040248ba680c7) (w 0x115c2d785bb105a 0x20c4350876f0862 0x17441584e310aa 0x1b2024c00b10e6))) (q (q (w 0x7ec64c81b919de 0x4b4052809d1b2a 0x12426f8401082a 0xd401c803b031e) (w 0x15c031800900ba 0x21cc030867d0032 0x22bc3f440498016 0x274130827f00e2)) (q (w 0x174069810d014a 0x211c22c85d2812b 0x26f42d785bb105a 0x123428883eb08ae) (w 0x1c3c3a3882108f6 0x267a04cc6a10ede 0x2740188099022e 0x5d402681311932)))))))) (q (q (q (q (q (q (w 0x36c07d87f7012a 0x20ac004805d0092 0xec00c818f10e6 0xd401c800b0cfa) (w 0x12602b806100c6 0x3ec18b85d70fed 0x104c50f865501b6 0xf9401886bf19c6)) (q (w 0x6401c80ab0ad6 0x16ac27b88730cfa 0x1c52026c00b031e 0x175c18b8a8b17a6) (w 0x287c06d80fb0fee 0x127a02bc4f70032 0x33446d8b5d15b6 0x19f400c805701ea))) (q (q (w 0x2c2d584f710e6 0xfac0608cec80af 0x3d406688db09b6 0x12402b880480c3) (w 0x32640504057806a 0x1740aa875517ea 0x3ec04a87f68133 0x326403640ab831e)) (q (w 0x100420a80a5013a 0x17404c80ab09be 0x2a045c780630012 0xd400c804d00ae) (w 0x20ac40288730cfa 0x63c01d85ab09ee 0x16a2024c0490016 0x5cc17381b90466)))) (q (q (q (w 0x136c094802f0182 0x33407a818f0f7e 0x2c0638812809b 0x15e41983c10fee) (w 0x214317805f065d 0x8bc1c0837d0f0e 0x197c60386a104c2 0x1fa404780a112de)) (q (w 0x13dc418860d00ae 0x111401c804d09c6 0x2084419806708a2 0x63c50283eb100a) (w 0x41c01d80350032 0x12446d80f5000e 0x13d456d404d8a4a 0x20cc2e28c5c80af))) (q (q (w 0x22d41e0808b011e 0x9044ff898f0fee 0xdd400c818f0b5e 0x2144cd405f8016) (w 0x2d64ff87f68157 0x109405587e90782 0xfb458a805f08ae 0xdd4402883109c2)) (q (w 0x5f427b81310182 0x134033806102ea 0xec0c7805707d6 0x12446d80f5000e) (w 0x19f40058873019a 0x30c05a404d8016 0xf043fb405790e2 0x50402b810e80bf))))) (q (q (q (q (w 0x20141be85251042 0xe43cb8a051066 0x2c33e8049006a 0x204a02bc00b1026) (w 0x35425240618016 0xdd406d817d09b6 0x5040c789ff00e6 0x17440287f700c2)) (q (w 0x19f400c804d0012 0xd4410805710e6 0x31404c40618016 0x354094815505ce) (w 0x3ec67984db094a 0x19f401d8035031e 0x64026800910e6 0x18603080570016))) (q (q (w 0x15204cc28d0fd1 0x1240c781750fc2 0x64026800900ba 0x15c00588730cfa) (w 0x1444e6405580c2 0x63c086809d00a6 0x2402e80490076 0x1844398019009a)) (q (w 0x186005867d00aa 0xbc05281fb0259 0x9046cc80a08157 0x2ac06281b917ea) (w 0x18426f83f707d6 0x174024803b031e 0x21cc00c804d0012 0x15406a80d300ae)))) (q (q (q (w 0x2f3a030c00b0cfa 0xc40dc83eb047a 0x326404e80a1005e 0x34c06a80611946) (w 0x2402e805700aa 0x2c0c7867d10e6 0x13401d80350032 0x5f464c8bea80ab)) (q (w 0x21cc33e818f1946 0xe44ef8c0680af 0x15c2928a051066 0xd440284f50076) (w 0x2402e84f71062 0x21cc33e8019009a 0x1aa02bc00b00aa 0x18633e8525140a))) (q (q (w 0x115c52485bf00d9 0x63c4c788b500c2 0x186439867d00ba 0x14c0288c99139a) (w 0xfac01a80490076 0x13dc41884f109ea 0x15400c804d0012 0xd602b83750016)) (q (w 0x2c2d78d8d0115 0x1743f0845680a3 0x182035c8730cfa 0x1440358adf02d2) (w 0x47c06288330096 0xd404e802f022e 0x20c402e805706ea 0x21cc402800907d6)))))) (q (q (q (q (w 0x13c427a84f70cfa 0x2c0c7804d00aa 0x16ac024803b0032 0x14c68040358016) (w 0x297400480311316 0x181432489690a1a 0x640c7814d092e 0x2c439867d0b56)) (q (w 0xe40bc403b806a 0xd40c7814900ba 0x514066858e8093 0xd400c80090c4a) (w 0x136005867d0b56 0x4644168c091055 0x36a45dd82611062 0x27449a809b08ca))) (q (q (w 0x2aa028c873031e 0x17344158bbb012a 0x14402985a9139a 0x1fdc02e818f10aa) (w 0xe8401c8b73077a 0xe741cc81b9005e 0x21cc2d5803b0092 0x87c005867d077e)) (q (w 0x292028c035009a 0x1134038882b0f92 0x10c42d4805b139a 0x63c1df87e900a2) (w 0xef43fb821f00ba 0xe640dc802f0292 0xec0268049073a 0x21cc2d580350cfa)))) (w 0xec02483650016 0x2c33e804d10e6 0x49806a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(5,14429986849),(8,15975173128199684227086),(9,1139543211574140983),(10,126455515504777),(11,7563957791725995540616),(12,14429511713),(14,990912327430791201),(15,127008022519922),(16,139104395960353),(18,1121530462801936498),(21,8117553798961654112403),(22,8080597252170094690443),(25,72845750544066088493457553),(26,14429929505),(27,8080642290918033170546),(28,121510666362994),(29,120410952581153),(36,118211727999009),(37,127008022642802),(38,118206761943073),(47,1433654),(49,1035946122064060530),(52,968390482211733654),(57,34759015656392787813941270),(59,508963386433069073),(62,213858165866511),(65,74962256289190363632361504),(67,14315182343694122885164),(68,321),(69,114855036976130557658103867),(70,9335020892325443477618),(73,138554573168781),(74,34563173464703816282564307340437020727),(76,132503030603822),(79,614090802119094909275252056096),(85,534852967349624396450421153932),(86,34456525938062699905761286),(87,4206321569051258912790),(89,963870385950072966),(92,1035946122198278258),(93,8338914727845095194738),(100,66499000275189672045895722),(101,105563586494497),(107,8560329681782390980722),(108,139104395567159),(112,106113677795387),(115,11437373171306787553299),(120,36574286156377732552253472),(129,9187455941986816770182),(133,8855256894083166642233),(135,1116961434782892092),(137,562985691509047338),(140,9298276032862875959410),(149,50032141525021),(154,767611684168065468537604784168),(155,3154378778),(161,27202970889757340920266758),(167,986399381619105906),(169,8117553791813754781834),(171,309521584070535900715876286496),(174,8486322008206566809616),(175,50029926785038),(179,100948663637102303664816142),(183,9187564034427402395801),(200,8486367065094702358570),(203,9335174015815440072885),(204,12885172249),(206,1950094376000938016),(207,1581102),(211,2398324453952643661847),(214,121510397894811),(215,4462635250374772020399927075176592),(216,222104838832168),(223,31131758528153741401669642),(224,1035946121862733938),(231,35737349513248),(235,1040455772226838663),(239,1441187618846343197),(247,2454448892348718348022446475845676),(248,7464223873909382567510261274902572),(249,75264524664630714949877934),(252,8523413684433464967302),(258,62126769430560),(265,1288055334098911249),(270,129757070352523),(276,1342132616232787978),(278,4132561616001103700008),(283,130304208887976),(287,5111711971772808855189187672096916),(289,13873086517063852032056),(296,11142342363015744405542),(301,9150580471538992431218),(313,47834259308566),(316,1080969473349263407),(317,33852284366665173325643792),(320,1139532211961094177),(322,139104396001498),(325,6491148537296380661336287031443488),(328,139104394649649),(346,37478951172067865624117276),(348,1117019715275235442),(350,102816485367922),(351,57495885442121480643095490468843241478),(352,3858483556528270033699254185809302377705127942),(353,1098998718152204402),(355,819754100241612915),(356,837768498751094899),(360,1121513419297931378),(361,8855473083357954695207),(363,75264524642104469267742834),(367,58337459990950886927212689),(370,136353804386393),(372,96723400707105666021908512),(384,7626953570371634206016490975977494),(387,614090803631881119930512515220),(389,1139547609016713330),(390,1139547609620979900),(406,1121523314097250473),(408,55315034689386229911437448),(409,9187564043223428407410),(410,1288149344155197472),(412,75264524574524632911257745),(418,4464621020979015458849),(422,1139543212379824242),(426,2398342472750273396758),(429,8783244019498880289936320820887575),(432,11806425149670160793647),(433,1085494518487900274),(436,62129386946608),(447,1139532216457388065),(449,3247018815222586720270),(450,17833574512392270791196678),(452,9335169526511208825020),(453,1842040971433844776),(455,544759510679549847462585925770),(456,108208048433061136637419590),(459,127247965455200005283831830),(473,2066283061724913549334),(486,1441187618913452080),(487,1441187618913452064),(488,6491118808599484406086204083363854),(489,1441187618644951072),(492,4612231017210795745367),(493,2250764014361141116938),(494,11585118278275161350194),(495,190221619183627),(503,27506272508045244336586758),(504,1040455773166362759),(514,1010267275345448851108805279782),(516,75264524642103368145567896),(518,2066283060076048810006),(520,12766687287315840819219),(524,131957033410763),(525,990912328303599773),(526,75264524642106118937886834),(529,1531968),(538,119860459298963),(539,6368961361402918594352950725189678),(541,183624683593798),(547,11677204506),(559,129757875617906),(560,5111781310924000469468921458131058),(565,381),(566,4132449019414960472080),(570,15053047625036465766440),(571,6936866361981869341754688584892422),(572,14295900304),(575,34759827421229969580310534),(577,157236269940747),(580,1085497266796888209),(583,64987621918987124745617555),(584,120410819158130),(585,66196584731170742476103795),(586,117112149532786),(587,120410953375858),(590,120410684416114),(592,9335115470120399896733),(593,963886882650996851),(599,136904701288562),(604,83566574960666),(605,66498926925102680015872140),(606,1121531011081502901),(607,121508719665298),(612,12618608874393092939858),(616,47832447057934),(628,74962256289190369471160367),(636,47832447180832),(638,136354006221005),(640,1139543211641249949),(662,3431499767861029175324),(663,1139547611097423986),(668,120410751983816),(670,3210102802481504583694),(672,118210990121095),(673,986407080079573106),(674,9298194962574374174876),(678,15504007282),(679,15436898419),(685,1085495068377956569),(688,1414234190802993194),(697,1288077325875019790),(701,1072075721242671580855396352014),(702,767614100285683728870908674075),(708,12952272922),(710,119859249938454),(723,58030837683970552075911182),(725,12886147105),(729,8486321959278500765718),(730,4132561620952060362796),(737,112713499254954),(739,7084198275639312384026),(740,32989308600349),(745,1657386792527921232),(746,1657386792527921200),(747,517946396499173398),(748,7627032830268672713277070407041111),(749,11437499269896189689875),(751,12618090917005437362198),(757,544759813944144032382082695302),(758,9335169526510470766707),(760,2213875032562933694490),(761,97863179329587),(766,134705409843314),(767,1121512317907263602),(768,124808731189362),(769,134154512908402),(772,124258908258418),(777,13651153627726985224245),(778,7708107968796173888456230609363004),(780,371),(781,7504798598752878630140239046606888),(782,139104933027954),(783,136905641074802),(784,1135041810500321395),(785,139104664330354),(786,842271545871089778),(787,1693419988130136120),(790,8338914727844826472562),(792,9150688572223633391731),(793,1693419988130267192),(794,1711436585126035516),(797,563009333223759931),(798,1711436585663037500),(799,1711436585662906428),(800,2147663886),(801,2398328957551801188366),(803,111834161457776018038775858),(804,986406529451376754),(811,9335174025160148033689),(814,37783175023969513712836634),(817,1017933926604423282),(818,9298276030116244635762),(819,30790016974870),(820,1139547610761887858),(821,11806461178467179749408),(828,432),(830,12886179873),(831,105564793470998),(832,544997684231733304),(833,986399382491603083),(834,9298276032863211503730),(835,213856219643910),(836,13651153631026661179442),(837,216055242899462),(838,218254266155014),(839,213308745809960),(840,34456636623030742931537938),(841,222652312666118),(842,224851335921670),(843,224853617901608),(844,3449143),(845,10552519497145680920598),(846,3514655),(847,3547451),(848,413),(849,111834973357749775526150194),(850,48384350666807),(851,76473745650164368942637170),(852,9298276032865023705202),(853,3383583),(854,9335169523761758765171),(857,1121530462063755417),(858,50031738748942),(860,8523341620242357043314),(861,1062973769357050028),(862,218256548134952),(864,3187043),(865,162181455118376),(866,120960977133715),(867,3186987),(870,76171514199764864320847987),(875,463901001343385614),(876,9187564043225643262066),(877,3547439),(879,3186995),(881,1000275199001013012507903836174),(882,3285347),(883,75263159303789047847223432),(885,127558852591730),(888,3547447),(889,420),(891,3416379),(892,1121528814205796521),(893,13208332681418425950255),(894,13208332681419566800943),(895,1135012671697158205),(896,15838961803),(899,1139543210903175344),(900,2398346971950310670350),(901,416),(902,3547457),(903,428),(904,56630687907854),(905,3318099),(908,224307956056145),(909,3318105),(912,3481935),(913,3514703),(915,8855274924974552252467),(916,3187027),(917,1824024375511933004),(919,424),(920,3449175),(921,931043344219167655751412547668),(922,3514711),(924,9187577559523090161840),(926,3154378774),(928,76171514199764863649734771),(929,9298240001319628275884),(930,56630755123222),(931,3514715),(932,8117553796211801292946),(933,124259109585010),(935,120410617634955),(936,9187564043225575891120),(937,35737886392352),(938,66496713050082214595928203),(941,3449191),(942,3837386685925720252463),(943,1139540462795399282),(946,596758433233301089616807788576),(948,299616248522722925113529073690),(950,2147696662),(952,76171514199764863985320051),(953,1288077325875019802),(954,3416435),(955,3449203),(956,1121523315238314098),(957,9187564043225642942578),(960,990912325082046578),(961,503638508511097501598698292581171825311783),(965,3449209),(966,1085494517749325969),(967,129757875880050),(968,3210111812980367835146),(970,139100906021032),(971,8523377665534265466995),(973,35738154827808),(974,4611951758295341178894),(976,986407080079966322),(977,9335174018015335997554),(978,517970588104065111),(979,9335169523759611019379),(980,869298093518168209),(982,100065222246415),(983,8117553798412569755763),(984,9335169526510470668403),(985,126456051392551),(988,292760367212527630),(989,1135044009322422387),(995,117659959230487),(1003,30239724142617),(1011,2398346971400554889233),(1014,183623811121199),(1031,1035945574924869696),(1035,918844285683703957),(1038,981902378725490711),(1042,1080983769819512859),(1047,75263048690874751508447377),(1054,311),(1057,102262299353139),(1059,136354877808745),(1061,7084342435913606955041),(1063,9335137993614417010803),(1064,12482994203),(1066,119311441690777),(1067,13872496542763753201752),(1068,1035947773545725979),(1069,9150666051479267770566),(1071,3481959),(1073,3547423),(1074,11142297321521979711530),(1076,11806425149669892284448),(1077,9335038901779036323954),(1079,139104395796656),(1081,12886081569),(1082,134705007009907),(1083,282266651374322594358569009170),(1084,11437526296992653131814),(1088,8855486620552029077654),(1091,1040455773099180166),(1092,139104396050640),(1093,1040450825297166450),(1094,136904768463029),(1095,7084400972809869197339),(1097,37783211921949166198521888),(1099,1044962122311319761),(1101,623997044287575753677314777203),(1102,3481903),(1103,1288061931168702478),(1105,1771099123350495215630),(1107,63779392733266),(1109,96723216019024289165705248),(1111,463901001410535438),(1112,11142090152090762821673),(1113,139103053766856),(1114,3416445),(1115,136352328237113),(1117,1139547609419415666),(1119,1044962121505898610),(1120,986407080079450226),(1121,3416411),(1122,1139532215317143722),(1124,333304858486767638),(1126,63779392602162),(1129,35738154893344),(1130,62870636594534725597585454),(1131,1771099121151471960078),(1132,9334975834338937225364),(1134,1085494518957547689),(1136,9335169526508390031475),(1138,3481969),(1141,72846304000435343800713352),(1144,120410080493651),(1147,1116998273120780461),(1148,7084382987553988771984),(1149,127006881923186),(1150,8486484158686758821927),(1151,5050894460773731803735194545209366),(1153,66527433523256),(1154,17833685210871661313736710),(1156,1139547610761625714),(1158,1116976274834137143),(1160,15167873163),(1161,1085497266260017296),(1162,15167774859),(1163,139104396001450),(1164,139104597450972),(1165,1139531116342493384),(1169,990912327095312498),(1170,139104060407989),(1171,3506368),(1172,127558852329586),(1173,1121511768487010418),(1174,8892371075658583056529),(1175,139104396050608),(1176,1612416766616289350),(1179,1116998272919207993),(1182,986406527370879090),(1183,9150670557827942711496),(1184,139102785249468),(1185,9335174025161289031864),(1186,11409399883),(1188,9335174027361318928498),(1190,1121528813870252205),(1191,120410617364619),(1195,1121528813869990061),(1196,139104395927756),(1198,139102919434394),(1200,32989308665882),(1202,136905573990569),(1203,118211594494102),(1204,120410617782426),(1205,27506272503542194532073478),(1206,1540279456911474743),(1207,563016481593032760),(1208,50583642456090),(1212,157242712391702),(1213,2066283061724913516558),(1215,1121528813870252208),(1216,1062976520485290098),(1217,1049459124130234482),(1219,139103389311181),(1222,1035925232752582790),(1223,3408064),(1224,50031738748950),(1225,986406526230118514),(1226,9187523510829668024489),(1227,1139534963089514610),(1230,517946396431958042),(1233,1396163716999209010),(1235,13208413754460270772294),(1236,1121523315976634537),(1237,157233317101590),(1238,1121523315976364201),(1239,1121520564311597170),(1240,1135041810835865715),(1242,1121530463808970968),(1244,1139547609687883890),(1245,8338910223695174844530),(1246,1745010702),(1247,1139547610426032242),(1248,120960977617101),(1249,4611951761045328355370),(1250,9187514494833447813320),(1251,1121530461929537689),(1252,119860459298951),(1253,1657393389933232205),(1254,127007150391410),(1255,129757540466892),(1257,26391433527334),(1258,1414190210337841178),(1259,1121528814205984976),(1260,1288079525166833686),(1261,96718234826095207838384153),(1264,4482848325663525781442146834940040),(1265,14027432106),(1266,37783396483980339681173563),(1268,32989308600346),(1269,9335174009766783688818),(1270,1139544860908806301),(1271,1135039062661112010),(1272,292764765258956817),(1273,1666466567536140370),(1275,9335174027361318961352),(1276,9150449853955188408377),(1277,4132561616001103659048),(1278,139104395952309),(1279,517946946456313882),(1282,139103053611165),(1283,76473450484245341574242449),(1284,76171182059276399673557106),(1286,1017933926671949939),(1288,1017933924591100018),(1289,1121523315976626377),(1294,76473708761177622731669619),(1296,8080642278820318175346),(1298,120960977428619),(1299,120960977182859),(1300,132506319544525),(1306,139104395952245),(1308,127008761258150),(1309,846853145309220564801958363154),(1312,1139543211306008777),(1314,986406526431354994),(1315,990912328974811250),(1317,1139547606533513330),(1318,562985691509030944),(1319,27506272508045244403736594),(1320,1540287703315832914),(1321,69823546729544850863652978),(1322,1666466566462398514),(1323,12323415953562860650510),(1324,517964540790104090),(1326,121510733349021),(1327,1918668573440794230794),(1329,8560329705972183711912),(1330,1121523315238314134),(1332,132506722082961),(1333,1540294300318351379),(1334,1121528814004502732),(1335,1135041810433212531),(1336,136903762043084),(1338,8338851670303486361755),(1340,136903761952921),(1341,409860005374984217),(1343,9298280541962477576307),(1344,1139547609688113266),(1345,139102986518701),(1347,1121523865061171353),(1348,11806479192865622130720),(1350,11806479192865622065184),(1351,9187564043226314375342),(1352,292766415063482400),(1353,1139547609687875765),(1354,9298280537012527595635),(1355,9187464955233519591538),(1356,75264155639667351533183090),(1358,1121520566325100658),(1359,1318502717786347765770225310580742),(1360,139102986281117),(1361,1139547611097399465),(1362,65288783422205408773849233),(1363,7084346957107501006992),(1364,129757540073547),(1366,1139547605325471858),(1368,19647221532260593261871119),(1370,130306826453197),(1371,9335174016363585175666),(1372,53199119357155448965939336),(1373,986403230916870298),(1374,990912329042026610),(1377,6491138615640113003696900110884896),(1379,1139531664151781490),(1380,76473745654671269923790993),(1382,1017924578943811722),(1383,136904365744242),(1384,136351656902706),(1385,1139547609419292786),(1386,986399382491603098),(1388,14020088512500852293692),(1389,65289410557456870878118033),(1390,1842034374364004401),(1391,121510599155912),(1392,981886985563209760),(1393,995415378779332754),(1394,1121528812863619241),(1397,1666430276136091730),(1400,1121523315305160857),(1401,12618090910408166268950),(1402,1017931725836279922),(1403,1121520565586559090),(1404,9335174031760506552529),(1405,139104395853993),(1406,463903200903553035),(1412,76473745564587181741637746),(1414,76171514199764863985188979),(1418,127003996086386),(1419,113648177709826069652488308),(1420,116009685147786),(1422,11437499272096353927190),(1423,127008157302898),(1424,224854087524358),(1425,11806479223652350337056),(1426,1747432393037717551),(1427,222657211752454),(1428,1819489987075645487),(1430,508942495779250208),(1431,981904030141407378),(1432,120960977551507),(1434,139102986313901),(1435,128107668996300),(1436,986406529921056882),(1437,15168282794),(1441,1288079523354746894),(1442,136903762042904),(1443,977399328853729337),(1444,1139531116342476954),(1445,56826413324833400894414988),(1446,76171477238713925323776114),(1448,114912589840528),(1449,1121522765482598514),(1451,98416425255046),(1454,1035946125889290374),(1455,1017933926738837618),(1456,1040449172807925874),(1459,1135039063399309484),(1460,1040449725651321031),(1461,129756130787467),(1462,9335151499467107565724),(1465,8117432186374928293921),(1466,7627097171416228316218063256559649),(1467,11437499272096421175334),(1468,1531950),(1470,1017933926067683482),(1471,127008760782983),(1473,10201260055),(1474,8892371095453014081650),(1475,1121528813870399654),(1476,9187446934790850691186),(1478,9187577553474769576146),(1479,1121515066619011186),(1480,7674710322558048206881),(1482,139103389049005),(1483,139103388950701),(1484,9298239982625781833760),(1486,435806883542358030672054009992),(1487,9187577559522083528914),(1488,292766964819165209),(1489,515041091276016255618669183112),(1491,13577348635934797389872),(1492,1139531116678127770),(1495,9335038905077034336289),(1496,1121528814205984944),(1497,157231907782663),(1498,1139547610761617589),(1499,139104597450940),(1501,132505379938449),(1503,1139544860908757149),(1504,1139543212446777532),(1505,1121523315976298665),(1510,1121524415823773900),(1513,1049465171511795922),(1517,1139531116610953331),(1518,139102986543292),(1519,65288783476248604570755208),(1520,119311374590104),(1521,7707625170971705306018316785516572),(1522,102265051635847),(1523,517963990832963606),(1526,9150666051479267508390),(1527,1135039062660710570),(1528,819740354534367366),(1531,9150404784419448447030),(1534,3154329622),(1537,1139547609755197624),(1538,136903225057464),(1539,563016481593065532),(1543,11437499272096421175318),(1552,75264524642109965081100456),(1557,1121528813870055600),(1563,183623408468015),(1564,1504258906229653551),(1565,1396163716999208998),(1566,6125438744705404038538038238920710),(1567,132506319429812),(1569,132505849667754),(1570,1121528813870227632),(1574,118207768879242),(1581,981884784526180375),(1582,4868293345967603203088656224075916),(1583,544971292731113504),(1584,1504258906229702670),(1585,124259512213643),(1588,166029477404710),(1589,1040455773099180175),(1590,213858971246598),(1591,1121530463808970936),(1594,213858702778378),(1595,1139543212379463849),(1599,27381252195),(1600,1414199006430904349),(1603,4612194960923368480800),(1604,2176950012070290743302),(1608,1000367381845531651190460612648),(1609,222654258888719),(1610,960732746783178471124440047654),(1611,139104395854000),(1614,13557440685),(1616,1121528812594897041),(1617,8117432186925086769185),(1618,132503232192657),(1623,747771401068381957083908726798),(1624,1085497268072161425),(1625,1121523314298642585),(1627,1288079525166833696),(1628,65288746582760457151651976),(1629,9150404801458388541468),(1630,14314966166514163875880),(1631,1121528813870096557),(1632,112713499369645),(1634,1819486138248028170),(1636,96718677800160054364004384),(1637,64986551913254707258335368),(1639,132506319282349),(1640,157233317150742),(1641,508942496047685664),(1642,1121530462130839705),(1643,1139547609419391129),(1644,8560329705972183736494),(1647,1121528813870317752),(1649,64987289796530653948436616),(1650,1121498023584923801),(1653,981886985562406939),(1656,7859263322892843270280),(1657,65288746528717261354746001),(1658,139104395690160),(1660,65288783476248604570755222),(1661,4464621008333423632416),(1663,65288783413198209518993543),(1665,1085470326144606353),(1667,139104597156028),(1669,75263491412736369298186390),(1670,111829881506892948957519927),(1671,1121498024121827481),(1672,124258371403944),(1673,98967926169768),(1674,1918682085339187970058),(1677,86447494243346117275418638),(1679,120410147537030),(1680,76473745668169972097417368),(1682,1080990361923018823),(1683,1117012566838542363),(1686,9335137993064527020204),(1690,1135026965348057115),(1693,124258371461259),(1694,12691900403601294032920),(1695,14905478146905801613352),(1696,119859250954267),(1700,1135039062660849834),(1705,515041091275998237371667669128),(1706,166029410254886),(1707,55616380669045303061651592),(1711,1139531116342124698),(1715,121510666264714),(1716,1499182),(1717,9335137993064728445102),(1718,7084401006901038776476),(1725,777444480735463047443700367400),(1727,9187564043226314383574),(1731,1558296054712647739),(1738,7969808679346279465096),(1747,136355549880457),(1749,9298239979319126777888),(1753,1139543211641364653),(1754,1139547611097170101),(1755,75264635128894884081246356),(1756,9335151512111961055408),(1758,623997044324473749823011897524),(1763,1139547610090487922),(1764,1067421837338091579),(1766,136349106503695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568132 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12406a803916e5 0x13401a803b0b56 0x5ca01dc00b0cfa 0xdca024c0d30732) (w 0x854026c3bd058e 0xe745a580090292 0x640c781b700ca 0x21cc33e85ab006a)) (q (w 0x132028c03b0016 0x1360c780350092 0x204a029c3bd0069 0x14c271896f168e) (w 0x16ac01d84f71062 0x19f401a83a11066 0x11ac31e40538016 0x1563068b6b0b5e))) (q (q (w 0xec02a89651061 0x33ca02ac0510372 0x188402a405781f6 0x15601d883307d2) (w 0x21d431080d516e5 0x18633e83a10b56 0x2dcc3738525021d 0x21cc2d5802f031e)) (q (w 0x2ac04a882a80d7 0xfac3fb840f07ee 0x20cc02b806b01aa 0xdd41d0805300aa) (w 0x1c02881b9009a 0x52402488730076 0x63c01a85ab0cfa 0x1e5c58b406d8016)))) (q (q (q (w 0xec31c860d003a 0x1644329401d8016 0x1e1c00e88310692 0xfac03680330d42) (w 0x18403580d5097e 0x20cc029805700aa 0x21cc02683750742 0x1240dc80070076)) (q (w 0x2c2d5867d0292 0x87c028818f006a 0x7ec4f0401d806a 0x5d40dc802f1996) (w 0x51407a80cd0092 0x640c7801d0012 0x21cc33e85ab006a 0x123a00ec0510016))) (q (q (w 0xbc1f581b90576 0x51407a80cd15b6 0x19c004885519c6 0x21cc028801d00ba) (w 0x2c0c785ab0cfa 0x1952005c0350032 0x5a00cc317168e 0x16fc334401783fe)) (q (w 0xce1708172803b 0xadc0dc80bf11b1 0x1ee201ac009016e 0xbdc1ae403b84e2) (w 0x1f43478c950416 0xc7418c83c90af6 0x10aa024c6db0796 0x2c82026c68d0e3a))))) (q (q (q (q (w 0xbac4da40518102 0xd54402405399be 0x22c202ac8130fee 0x151c498405783da) (w 0x1ae19687e880c3 0x17ca036c37d1741 0x1bf4182807d8546 0x14dc3ee4095838a)) (q (w 0x2d62a682848157 0x1a6439883010995 0x124454e40b78f16 0x30e3a2882a8183) (w 0x32fc36c84b70975 0x2082032c0651942 0xf1c21b40c590a2 0x26f2068cc0f018f))) (q (q (w 0x1b24345807b027a 0x303c18283250396 0x35633c86f1055a 0x33e207acc7f0bf5) (w 0x3b458e40fb8682 0x3b40688a908213 0x1bdc40988050fee 0x34633c86f10e16)) (q (w 0x1bdc35087030515 0x43e643810d8e16 0x1222088c0ed0fed 0x16fc4a44115851a) (w 0x18f208bc4fb14f2 0x1b0c09a411d85b2 0x152c34a8758823f 0x1c341e088aa8243)))) (q (q (q (w 0x19f409b86790fd2 0xf0422341239a82 0x18c40da829c824f 0x238467a8bb7140e) (w 0x24940dc41358b72 0x1e5c40f41458a02 0x14ec5028a5912b2 0x16e463b81450a4a)) (q (w 0x52609180c5028f 0x20c43fb8cc91065 0x5240aac813100a 0x20841e086790e1a) (w 0xf644ea85b48293 0x109c0a388330116 0x20c424081410a22 0x2c40f8821100a))) (q (q (w 0x48c2e785510292 0x263c45a88c30dee 0x1fa406281368117 0x20ca0a3c08b0247) (w 0x15241ec88a7146a 0x3ac29286950eb2 0x10444ec8d8707be 0x207c40288310902)) (q (w 0x230c2a881470016 0x1c3c39a869d131e 0x22e410808b0fd2 0xf040aa4147816a) (w 0x48c0a386790e1a 0x273459d84348247 0x27a415182091376 0x204c1be814787ba)))))) (q (q (q (q (q (w 0x1bdc05a88330a9a 0x2c4028141131e 0x22e410808b0246 0x1da205ac233071d) (w 0x12c40f412386fa 0x4120a4c0db01da 0x4bc0948027017a 0x4162dc8144817b)) (q (w 0x20144108141024d 0x1ec13b8a9e828b 0xde407486b518be 0x20b415687690766) (w 0x5043fb88b71062 0x20840a2808b100a 0x566045882c82ab 0x1fa40428caf1355))) (q (q (w 0xf2c4b082a30782 0x218c36d83170792 0x1a5407a41698cf2 0xd8412980eb06a6) (w 0x1fa404282711356 0x207c2a881690782 0x19e443186db0e1a 0x3b403940f58016)) (q (w 0x10441ef80f50fee 0x218c39a87470eea 0x120433c870f131e 0x207c4028821018a) (w 0x204c0ac81550016 0xde41bb808681eb 0x1fdc469875318ea 0x1ad44c8807b116e)))) (q (q (q (w 0x20840ac8145100a 0x2cec4e440879026 0x6ec1048b61139a 0x19e436d825504a6) (w 0x20b43f48271010a 0x556005854d0782 0x5520acc0d30ea9 0x22e04380f50116)) (q (w 0x26ec0dd800516c1 0x199c37882a31876 0x3d42a688b70cf2 0x2c40f87f701da) (w 0xc1a043c08b010e 0x15344948a39102e 0x21c409408b963e 0x169c13787b6810f))) (q (q (w 0x20141e087e9010a 0x36e42598b4881eb 0x1ec467a886f07d6 0x62412589e882ab) (w 0xdd428f879b0262 0xfac48c86750966 0x1ec42dc8cb11166 0x5b63f4867910c6)) (q (w 0x2c8c60389fb0c79 0x98c419837d0c1a 0x1c3404283d104d2 0x1a843c986790db6) (w 0xf043f4816d024e 0x21c07a88051062 0x22dc3a940f58b9e 0x244c13080f502db))))) (q (q (q (q (w 0x5c604387b10b72 0x5ce5268c5f0ffd 0x83c0bac6930da1 0x102c45a8be282f3) (w 0x3c40c9c7050956 0x33243ce81571126 0x1d41be860d055a 0x1edc41987f7116e)) (q (w 0x140c40281711062 0x6e20b8c0f5010e 0x4dc00987e918ee 0x1da43fb40138ffa) (w 0xdd428f81310026 0x24644fe86750966 0x16e465888b307d6 0x4cc0c940138f62))) (q (q (w 0x33240ab80f11126 0x22dc1be860d0246 0x4c41888330fee 0x140c07a8171100a) (w 0x2146b44013810e 0x3d401d8d6881eb 0x9dc08f403b905a 0x19ac548837906ee)) (q (w 0x1fdc45b82ad19f6 0x19e438186f10076 0x201441688310d42 0x2ac2009c5510026) (w 0x2a44320827504ee 0x31b41948b2481eb 0x4dc2d388d301d6 0x234a091c0850e7a)))) (q (q (q (w 0x48c3f483c1116e 0xd8c419881f06fa 0x20140098087069a 0x52407a41239062) (w 0x48c416803b0fee 0x260a009c013100a 0xc445ab89291222 0x1534025801f16be)) (q (w 0x2de07680b68247 0x204a0abc5b90d59 0x6cc35d40138026 0x76451c8bed08c2) (w 0x48c5668009085a 0x48e1e0854d1422 0x198c2488b150d71 0xdf456c41718a9a))) (q (q (w 0x64e29280211066 0x9cc26584e50f21 0x4f409c851f08f6 0x1cd434e89ab0262) (w 0xaa40f741a18e1e 0x27544b783cd0c66 0x6840bf816906be 0x1834603863d0882)) (q (w 0x64c082883306fa 0x1c0c3c387930d3e 0xf043f486a10cf2 0x21c2a885cf125a) (w 0x20c440285ab103e 0x4c00588730cfa 0x100c4f28832820b 0x19f42928a5d0a6e))))))) (q (q (q (q (q (q (w 0x4c42338a568327 0x1c8c34e89ab0342 0x131c48141a18e1e 0x15240e685fb0aee) (w 0xf343ab86cb06a6 0x39407581690d26 0x95410681a102fe 0x1fa4042827104a6)) (q (w 0x1ddc36d81930782 0x1a8437986790e06 0x154417a8105105a 0x20c4402881f010e) (w 0x175a082c0130016 0x5a63fb88b701da 0x2c402881f020a 0x9c67841058026))) (q (q (w 0x144c6e4878e8327 0x14c429b86a91066 0x2ae20d0c67d0a4a 0x24b465c81b9194a) (w 0x6ce2a68b7f004e 0xfac5dd83fb11d5 0x2e1451481b302e2 0x22a0d9c0270a9a)) (q (w 0x153409181d9130e 0xf0c0eb885a8247 0x1ae423d827307da 0x240d981230222) (w 0x21c0d08a270f02 0x20142d5881f031e 0x4c00588730cfa 0x4e40981050a9a)))) (q (q (q (w 0x2c4028169103d 0xdec2f881de810f 0x41635087030266 0x207a091c0e90315) (w 0x1443b641699326 0xd6418240518c82 0x6ce102883a8343 0x72e009854f0509)) (q (w 0x28720e6c3c10fdd 0x75e009854f0782 0x27a20edc37b0b91 0xdd46af81dd8262) (w 0x55c48c86750966 0x75c0ed87d50a6e 0x287448b8209039a 0x72c009854f0b72))) (q (q (w 0x2f942f583b082af 0x33d44898bbb0a2e 0x17b42dc8c9702aa 0x202c04482e882ab) (w 0x9840b6408982ae 0x3644c382f502aa 0xa1450e821d02ae 0x4c2a785b90b46)) (q (w 0x246430580c882ab 0x82404481550a6e 0x4c2a78917050a 0x2b0c52f408982ae) (w 0x267462f8611044a 0x1fa41e087f7162e 0x31441883350906 0x1e1c38180891042))))) (q (q (q (q (w 0x1a64387869d0d42 0x32640280130de6 0x31d4636807b0311 0x3a446983770d1e) (w 0x3d4063827504ee 0x1fa41e087fd1522 0x1a7441d880b0366 0x31e33c869f0e1e)) (q (w 0x109413981850e21 0x14dc6af852108f6 0xfcc09881330fba 0x16bc38c85d282ab) (w 0x183c1ba867715ba 0x19ac29b860b0c22 0x1fdc4558b1718be 0x15bc10287e90782))) (q (q (w 0x20b406480c71056 0x1e1c3b787030112 0x8b2044c0130d42 0x2c8c31f863d0656) (w 0x18341be8a89149a 0x1e4c40288311066 0x173c04486a10e06 0x1fa4078805e818f)) (q (w 0x36ac306856f06fa 0x20c4415882d1066 0x22400980c7100a 0xba43fb405f9026) (w 0x31e6af87dc8113 0x22dc3fb80ed06a9 0x4c0aa882a8193 0x31c02f8497103e)))) (q (q (q (w 0x31440281310266 0x17f46b540c79066 0x3c62dc89190cea 0x55e06d80ed02d1) (w 0x1ef20b4c0850311 0xdd449f87e71776 0x246433a8a410c46 0xe43f485b901e2)) (q (w 0x37342dc811481e3 0x1f4404686b501e2 0x3b440f882714f6 0x1db43fe81050fc6) (w 0x2a7a078c83f024e 0x2a4403d827704ea 0x3a4078883b02db 0x49c3fe876d0d6a))) (q (q (w 0x31c02f8013104e 0x188c08a40f1900a 0xba448c83c30f5a 0x1a8438180390b72) (w 0x456387869d0312 0x6ce40f87730fed 0x49c387869d022a 0x31c093411580be)) (q (w 0x340b6882c824f 0x1db4387869d0312 0x3c408a81270fee 0x3c641980c7100a) (w 0x45614280611111 0x72e2dc8a41127d 0x150c40484e30d01 0x27e4076881f0112)))))) (q (q (q (q (q (w 0x4c40588070fde 0x1a2044c0db00be 0x23424b8a47085a 0x1f8c40f87d10a6e) (w 0x1ff408280ed01ba 0x1284034408d81b6 0xdd43a4842d0b3a 0x2e433588b31236)) (q (w 0x2ec4c9854312ce 0x2340d984970fee 0x1c0c02f80f10112 0x1c3c34e80db0d42) (w 0x31c00981270eda 0x259c01b88548113 0x207c3e984970a86 0x41407680dd0fca))) (q (q (w 0x36c044880d0ffe 0x31c02f81270eda 0x2ce40e5403781e2 0xcac68a4089892e) (w 0xdf40b98a8913d2 0x2c8c09b807b100a 0x3140c486a10e06 0x514387869d1062)) (q (w 0x132046c0370cb2 0x318423184390086 0x192407f8d1e8173 0x2ee0988a211326) (w 0x20aa063c0eb0171 0x8940d840f1815e 0x1a4c37082b30226 0x7b407880eb0002)))) (q (q (q (w 0xdf44698329149a 0x4e409e850305ea 0x4c05d8831103e 0xdc402808d00be) (w 0xca405488768003 0x1db44b089e903da 0xbd44188a4d11a6 0x17c402800106fa)) (q (w 0x31344c94001806e 0x17c465d8131148a 0xdf446987f7020a 0x2ec064881e8177) (w 0x20141be88d3126e 0x17c01b808d0002 0xde31189188003 0x29143a48c430a89))) (q (q (w 0x17e24b8007127a 0xafa000c0011025 0xfcc20885df01d6 0x1cd4391869d0f4a) (w 0x4c415870f0e8e 0x4005881f1062 0x1d6c08a408d9042 0x2eea05dc3f30de6)) (q (w 0x207c01080bb006e 0x18d201bc8730016 0x25aa05dc50f128a 0x20403d874509ce) (w 0x207c28887110306 0x139c52740c98016 0x3242828a5104e6 0x1cd420885290a4e))))) (q (q (q (q (w 0xfcc38787470d3a 0x2ec078c00b103e 0x20cc1be89e90412 0x1a843c98821006e) (w 0x1cca01bc70f0e8e 0x143c23e84270e56 0x1d1c350878712e2 0x1b943bf87570e1e)) (q (w 0x1cac2828a508177 0x1d5c05d843b0192 0x1c3c3a387350e46 0x2ee005881f07e6) (w 0x272c30a872b0689 0x1d5c05d837d01e2 0x20b42b789a70a96 0x2c40f83f3006e))) (q (q (w 0x1e4c3b787031042 0xde379875b0d42 0x1a0432d83cb174d 0x23401b40bb90ae) (w 0x20c440280131056 0xd1201bc001018a 0x236005881f09ce 0x279429684ab0175)) (q (w 0x1e1c3b7808d1396 0x207a05dc56f0d42 0x11b2064c00b02aa 0x1c4427384e50872) (w 0x207c05d874518c2 0x20cc38787230016 0x66c0bf81810192 0x20c44158503032a)))) (q (q (q (w 0x1a744d58d688177 0x52c013800881e3 0x1484598851b19e2 0x60c38884250f5e) (w 0x63c04380f101b6 0x21cc33e85ab0e1e 0x65405588050176 0x207c009882b006e)) (q (w 0x1c1a043c0010016 0x28c04d8baf02ca 0x634267807108f6 0x1cd434e800b103e) (w 0x584092409b831e 0x109419b8b910a42 0x318438887f708ca 0x26c06d818301da))) (q (q (w 0x2b1c0dc802f0532 0x1c8c0c78501010e 0x21cc33e85ab0e1e 0x65405588050176) (w 0x4c41583f3006e 0x21e000800b103e 0x11fc2f7846716e9 0x6345d984cf00f6)) (q (w 0x1e1c3b7800b103e 0x1c3c39a869d0d42 0x64c004408d811a 0x10943d78b310a36) (w 0x23406d81830e22 0x19f42d5818f144e 0x15bc0ca80ab10e6 0xfcc379875b134e)))))))) (q (q (q (q (q (q (q (w 0x236005881f1056 0x26e39587570a95 0x146c212845d08ce 0x1c8c3a284cf08f6) (w 0x1d6c4d3870f0e6a 0x2c40f83f30de6 0x119c04d85d88147 0x234051818318c2)) (q (w 0x21c41689a70a8e 0x1a843c3881f07e6 0x1d6c38787350e46 0x20c4415800b0de6) (w 0x2ac00988050176 0x20cc01b8001032a 0x1ec273847e810f 0x6343a28bb3099e))) (q (q (w 0x2aa4388408d87e6 0x11042d7808d0306 0x153c3068c070c7a 0x1a843c9800b103e) (w 0x20ac38787350d3a 0x2c423b408d8412 0x6345d984cf00f6 0x13204dc7350d3a)) (q (w 0x31843888439008a 0x26c0c180eb01ca 0x2c40f83f3011a 0x2584415870f0e46) (w 0x2ec043837d13d2 0xdc28188051062 0x28ea000c0130002 0x2e4396871f0e62)))) (q (q (q (w 0x5fc0c081391642 0xde005881f07e6 0x2f02000c0011025 0x1e6c18b8375180a) (w 0x222449782610ea6 0x20cc5268804808b 0x11e41f58c4504c2 0xbc40d7404d8f76)) (q (w 0x31bc2ad8a791362 0xc5c1ba86ff0caa 0x9842dd87530f36 0x1344a6897f13ae) (w 0x136000857f008a 0x222457c86291775 0x29c402940878b72 0x275c3c685bb0372))) (q (q (w 0x29343e14053929a 0x195469a80df14f2 0x1fa418b813719a2 0xa342dd881f0ea6) (w 0x25fc4eb805304c2 0x1c3c34e857f010e 0x8fc04b817a80a7 0x1db434d8dbd0262)) (q (w 0x26d406d82eb0982 0x13bc3a084db19be 0x2c345dd870f0d3a 0x20a2046c0010f76) (w 0x17d4240880306fa 0x26d418b860b11a6 0x25e379877719be 0x25c53c8b830b19))))) (q (q (q (q (w 0x23440f88970a8e 0x134043805308de 0x6e2026c0010afe 0x2c7c4e789a90b7a) (w 0x14e257854d187e 0x14a046cae505ad 0xfaa026c001009a 0x340b640978c52)) (q (w 0x26e3fb80f50d6a 0x5b2051c2051059 0x26c41640b18102 0x13401d88051042) (w 0x26e13b83d2809b 0x2e6540801d14e1 0x48a04dc31d0135 0x162c5c440818102))) (q (q (w 0x2ee2f385e90b76 0x20ca06fc0fd0381 0x3ec54481b901b2 0x20b40d1835b0672) (w 0x5b43db8c7509ee 0x1d403d87dd103e 0x1c0c06d80ed01d2 0x19e44c886b5020a)) (q (w 0x3143fb8ae10d42 0x40a288051042 0x2c34279877080eb 0x1d042168a7081e3) (w 0x3ee078851f0a42 0x1ce45388a6f09b5 0x15fc02240fd988a 0x98418b8c2a808b)))) (q (q (q (w 0x148208aca8d1512 0x124454c412393de 0x76447d8a3907d6 0x10b42198b1f0012) (w 0x26b450889af1a22 0x52c01641258a9a 0x34b41188cf4805b 0xf04093cd6b122e)) (q (w 0x122c4e241458a9e 0x5862798a7e8297 0x52c0b2ca2907d5 0x1e8c5cf416182c2) (w 0x1e820b6c4970c3a 0x3fc08188c907da 0x264c4b4842501b6 0x2ea07fc4970a46))) (q (q (w 0x1e8c5c640bb84c2 0x20ca081c4970c3a 0x1a843818045022a 0x11640280010076) (w 0xec2a7814502c1 0x516000804500ea 0x21439e80c7026d 0x1c8c28183c10fd2)) (q (w 0xfcc387873514d6 0x1140a2882b103e 0x55409b404580ea 0x516402816d103e) (w 0x2eec38180bb1519 0x4c40c485c70d56 0x21406f8b5301fe 0x1fa40a2883306fa)))))) (q (q (q (q (q (w 0x114092882b0782 0x2ee402800100ea 0x4dc39180e5018d 0x207c1f9870f015e) (w 0xf043f480850176 0x114092882b0a06 0xee01d800100ea 0x325a022c57f010d)) (q (w 0x23fa043c5b91592 0x135c06d81bb08f6 0x16141fb8a650ad2 0x19440b18d6c8177) (w 0x2ea424584c30b82 0xfac4fb8629061a 0x261c50980c79166 0x2206fc98714e2))) (q (q (w 0x33440cf40e5952e 0x52407fc70f0d3a 0x5566758588828b 0x1f2a0a2c3b9028a) (w 0x17e43058651068e 0x1ddc5a284db08f6 0x37440f80db0de6 0x51415680ff01da)) (q (w 0x3c06a4161900a 0x33441828d270272 0x1c3c34e86410eda 0x3e15686f30d32) (w 0x1c3c34e8cb7041d 0x1a3436789ff044e 0x38c07486b5007e 0x3c4108141133a)))) (q (q (q (w 0x20140b081450aa2 0x3c1dc8154801f 0x29744e08854801f 0x11ec3ee84db12ce) (w 0x51615686891902 0x357c1d5847b0d45 0x227c09887dd0156 0xeec3f48085026e)) (q (w 0x3b440f81451066 0x51640282ad01b6 0x1db4668813901a9 0x1ddc34f8081028a) (w 0x1bcc33c8ad10d3a 0x20c440282ad0e1e 0x3e00785510772 0x356113803f02f1))) (q (q (w 0x136c26f848b16d1 0x5220aac855028b 0x136a007c0ff001e 0xd1c27b86b314aa) (w 0x207c40287cb055a 0x1ddc06d80ed01ba 0x52407f800f0de6 0xeec3f480850c82)) (q (w 0xfaa007c3b90fee 0x187c4e341618806 0x160446e80d682c7 0x5ce27e8b1e82db) (w 0x94a0bcc4f7150d 0x5ee33c86db070a 0x984124856107c1 0x152416c85f682ff))))) (q (q (q (q (w 0x2c843ac817f02f6 0xc5c08481c3037a 0x4e434c87770d3e 0x1bcc33c86670302) (w 0x63c2a882ad17fa 0x207c1dc87f701da 0x67c402800f0016 0xc141ac82568273)) (q (w 0x10b41f58a390376 0x3b409881810246 0x19e436d86f30d32 0x4b20bdc00b103e) (w 0xa8c18b86091632 0xc40dd83050606 0x10b444583eb1472 0x26aa018c54d0866))) (q (q (w 0x15343f480ed02f6 0x2c40f870f0d3a 0x7e42108cfe82f7 0x25b41f682e50dd6) (w 0xc5c304847b04e6 0x6ec18283030546 0x261c0b983eb1472 0x1cd434c817b137e)) (q (w 0x3b40c7870f0de6 0x1534005881f0fee 0xee409c800f02e2 0x1a7406289aa82f7) (w 0x1fdc076817f8e1e 0x3c005881f0772 0x5ee1dd817b0fd2 0x5920b6c54d02d9)))) (q (q (q (w 0x5b40bf854d02e2 0xee43fb80ed0fd2 0x4e4007800b103e 0x3e40283bb02f6) (w 0x4e613682671209 0x17ec2fb84a9090d 0x267407180d482cb 0x352206ac00d13fe)) (q (w 0x22bc13083e10756 0x316c10483170352 0x15f45bb87b5030a 0x350447e8077060a) (w 0xee40a08859104a 0x1b6c37986990fd2 0xab4007854f0cf2 0xd6409c886482f7))) (q (q (w 0x4c40ab873c8273 0x349c2b6817882ff 0x32242a5831b0aae 0x82c136875905fe) (w 0x1b5c4578b2106b2 0x614074881d18b6 0x2164379875b0d32 0x5041dc800f11fa)) (q (w 0xc1403f813882f3 0x209447e81790c82 0xee40a0813d10b2 0x19e436d86f30d32) (w 0x2a9416f4139801e 0x22bc5be826110aa 0x15f40c287dd0412 0x1b6c098813302f6))))))) (q (q (q (q (q (q (w 0x1dc3db80e10cf2 0xc5c2a7882b105a 0x3743e580db16ee 0x42440f82ad0b66) (w 0x1a641dc87e90f66 0x1fa409b800f0de6 0x5fc09c40778776 0xeec3f48077026e)) (q (w 0x1b5a03bc3b90fee 0x3b40c081c50342 0x2ff4070c00b103e 0x1bcc34c83bb0fd2) (w 0x207c076800f1056 0xee403b87f70016 0x1a3c2d7811c80ef 0x82c5bb81ed0b4a))) (q (q (w 0x1a64457820906ae 0x21463a89c30f26 0x1ecc41986a10de6 0xeec3f481270b66) (w 0x3c2a7882b027a 0x1dc1dc87f7055a 0xa6c3d482de823b 0x1f743db8317034a)) (q (w 0xdd41c3821316ee 0x258425c869d0d32 0x1ecc419870f0de6 0x4741dd87e9024e) (w 0x1fdc03b854f055a 0x3fa03bc00f0772 0x1fdc09880c502ae 0x1de2c480770772)))) (q (q (q (w 0x2c40f80ed17f9 0x4761dc80ff8fee 0xeec3f4883d01c1 0x1dc41583b90fee) (w 0x4743f4400f801e 0x3e03b800f0776 0x1fc18280ad0605 0x331201ec03d038a)) (q (w 0x22bc02082250d26 0x38c07481850dae 0x3e007880480ef 0x1bc40c3803d0315) (w 0x1b1426d403d90c6 0x254139407f8932 0x2bf4073812101de 0x1bc40e283f30dfa))) (q (q (w 0x2b6379875b0cf2 0x1bea070c5490bf5 0xa1c3f4411d9a4a 0x4e6123829c8267) (w 0x1fa20abc2470785 0x91c047417984ba 0x5ee12c87e8811f 0x1dea0bfc24711f1)) (q (w 0x91c5314183848e 0x62e1238a74830b 0x2b320c6c247151d 0x91c0fc4193848e) (w 0x67e1238c5c8337 0x1aea0d0c2471841 0x91c33f41a3848e 0x49e1238126834b))))) (q (q (q (q (w 0x26320d4cc630fd1 0x91c00a41af848e 0x6c65e187e8802b 0x2a9a0d9c3f10fd1) (w 0x2e5c3f441c1848e 0x75e12381f2839b 0x10720edc24719b1 0x8743f441df848e)) (q (w 0x35e12380d683c3 0x4d20f1cc770fd1 0x91c0b64135848e 0x7ae005881e82db) (w 0x25e2c280970ca1 0x7be2a38d0d0a99 0x72a000c00f0001 0x1d7c04484971776))) (q (q (w 0x39c02440898b72 0x194452a8bd28397 0x2e3c55b41f38caa 0x3c40941f99496) (w 0x242a087ca83f7 0x31c07a807f01ba 0x6a441680ab14e2 0x3c03a8105130e)) (q (w 0x7ec40280010a9e 0x207c00780d08157 0xe2055c2f50156 0x15205cc0b90206) (w 0x30c27188bb062e 0x207c17a800f01da 0x15600080ab0172 0x3b403980c90189)))) (q (q (q (w 0x20ac40281fb03d6 0x14ec00e407380aa 0x2ae0fc8a79003b 0x1542d5867d00e6) (w 0x30f202ac001001e 0x71418280e701de 0x219401f83da80e7 0x186a061c807115e)) (q (w 0x30c156837900e6 0x334c04d8b2d05aa 0x1b6c350870304e2 0x1bcc3bb86790de2) (w 0xc5c58489b880e7 0x30e6698b2d06ea 0x10fc2db86bd0ed5 0x15b41b485d5045e))) (q (q (w 0x1dbc32c82f50032 0x6616a82710d42 0x2cb400c8073103d 0x196431c8cd30136) (w 0x660fd86a10e06 0x1a1a039c4f703e5 0x207c073809b81de 0xc5c18f87cf00e6)) (q (w 0x2ddc1828c9515fa 0x20d440482d30e4e 0x1b6c17a81fb0032 0x1bcc3bb86790de2) (w 0x200405688148033 0x16fc4844073801e 0x2b666980c306ea 0x1cc056811d1069)))))) (q (q (q (q (q (w 0x371c2a380b9103e 0x1bcc3ad82f50032 0x5d200cc00100aa 0x3411382110152) (w 0x2ddc17f8303007e 0x360e288af10ca 0xde45bb83770f05 0xd840068807055a)) (q (w 0x82c30d407384e2 0x341b040a986ba 0x26c347400d84e2 0xab4073820b060a) (w 0x3418e8319100a 0x7144578865007e 0xc64054400d84e2 0xab403983c9063a))) (q (q (w 0x431c800d100e 0x2dda006c1eb0cb2 0x3440482d30396 0x1a8438182f503f6) (w 0x19e434f86f10db6 0x7ac02a86f30eee 0x1d6c37e400d8032 0x151c41581eb0de6)) (q (w 0x3400082f51b8e 0x20ca006c0550032 0xfe0fd8019821a 0x2e6202ac805001a) (w 0x1540068073801e 0x20840a0865c80ab 0x328a04dc83303d6 0x16bc049863b0a4a)))) (q (q (q (w 0x82409885a51a92 0x204c1be811313fe 0x3c40282ad1066 0x15602a854f001a) (w 0x24e3ac848501c1 0x346c69a80d50ed9 0x2a633c8863021a 0x20402881210809)) (q (w 0x17c409e80f5106a 0xbdc379875b10c6 0xc646bd82ab05f2 0x29340f686790d3e) (w 0xdf435087031512 0x400686391066 0x2e6440281fb00aa 0x92028c00d001e))) (q (q (w 0x27040b040818722 0x18fc2d885250a5a 0x140c305861f0c7a 0xc140e48036815b) (w 0x2b430182a312c2 0x1a94139847b094e 0x204c1be882d01da 0x1bc435087930a06)) (q (w 0x19f40ad88330cf2 0xde0f5882b07e6 0x155439f857109d9 0x1f423e807b0d2a) (w 0x1a9413989bd1766 0x3b406283dd0822 0xdc4108813105a 0x20cc2d5810707e6))))) (q (q (q (q (w 0x18e4007882b100a 0x1440f58055001a 0x1cd433c869f10c6 0x1bcc3ad870f0e8e) (w 0x29b432a400d8002 0x36d201bca7902c6 0xd740998d1306ea 0x245c4fb820910de)) (q (w 0xfaa028ca290b72 0x1565388a7f0296 0x1a7c02880191025 0x2014156854f0cf2) (w 0x660068001001e 0x16b421281810e21 0xdf408989ff0412 0x26404388331026))) (q (q (w 0x20ac4028873055a 0x4007801903d6 0x7ea00cc54f001a 0xa14028c8050152) (w 0x1ee006854f0032 0xa1403d809b1009 0x662a7800d0032 0x14bc02f806301c9)) (q (w 0x207c17c80ae80bf 0xc7418c805f1af6 0x1b41be8a890f96 0x201441588331522) (w 0x64281852f03f6 0x1a7c3508703001a 0x7ea02fc0010cf2 0x17e007805f00ea)))) (q (q (q (w 0xce430f8ca10371 0x1a942718081171e 0xfcc379875b05ea 0x19f441588730b56) (w 0x3c00c805f03d6 0x55a006c001001a 0x3600682f5001e 0xde41bb81e7023d)) (q (w 0x1bc4469875316ee 0x61200cc2ad0cf2 0x15346d3892903ee 0x23dc0fa81b880bf) (w 0x4a036c12d1b2a 0x335a009c00d001e 0x3c026407594f2 0x2ec063407b801a))) (q (q (w 0x34009800f14e2 0x6e41fe806a80fb 0x54c0158a830012 0x14cc21681e1124a) (w 0x340ab807d0b7e 0x151c17a800f0026 0x29e404b86548057 0xeb4683807480d7)) (q (w 0x3b407a407d8c56 0x4c06f8081903e 0x3c4098805001a 0x21c0158080810f) (w 0x20b40078813100a 0x3c03d88128057 0x18ac57c402b8056 0x16e40f188890372))))))))) (q (q (q (q (q (q (q (q (w 0x55c015857f01b2 0x3400982f5001e 0x1ee2c389948057 0x250a040c2710ba9) (w 0x161c2b2856303ea 0x1ac5508d0e810f 0x1f40058bdb06fe 0x32c1408bbe80fb)) (q (w 0x27da03ac62b00ea 0x7342e081850b0a 0x283404380750372 0x1646b340878016) (w 0x16fc59d85a3124a 0x55c0e6405980ea 0x21c02c807b0372 0x2c006801305ea))) (q (q (w 0x19f202cc00f0056 0x3400985ab00fa 0x7ba03ac00f0056 0x1d403ec8210c32) (w 0x7ac006880500b2 0xc7430d402b8056 0x204c08683790032 0x3c40282ad06ba)) (q (w 0x1a7c31c800d0aa2 0x4c37987770cf2 0x16ac46a88868033 0x640c7800b10e6) (w 0x6e42b282cd0832 0x168c0d8817902f6 0x2fbc2e682090346 0x340158013001e)))) (q (q (q (w 0x1fc48880088033 0x8c0788a7101f6 0x15fc5c385630d9a 0x3401580130032) (w 0x62c0d980088033 0x48c4f78b311222 0x64514842d141a 0x23c200cc02b001a)) (q (w 0xab44ce85fb0262 0xfa011c6f30eee 0x8a01fc8050056 0x8e2a382090b42) (w 0x182c5788ce50ca1 0xab42d585f714f2 0x151c0078805007e 0x1bcc3bb800d0032))) (q (q (w 0xbd400781570026 0x16a40118804807f 0x8e01f842d0032 0x1bcc3bb88430bf5) (w 0x151c0118ab508f6 0x335200cc03f0032 0xac028402394f2 0x6404d403f8032)) (q (w 0xfe01f88050056 0x146402802b0135 0xfc028802b00e5 0x2bc4672403f8032) (w 0x136a028ca7919be 0x13440d40598e82 0x64015800d001e 0x1a843818114809b))))) (q (q (q (q (w 0x3c0268813100a 0x13601f8013001a 0x7ac366807d1009 0x6401f804d0016) (w 0x660158013001a 0x204c419810f1059 0xfe015800f100a 0x31bc18b875303f5)) (q (w 0x98414984790c42 0x4c01f894d12ae 0x640db802b001a 0x1362d781f0807f) (w 0x4244d181e91979 0xab40f5820f0d8e 0x12434b809280e7 0x1cc1b08319063a))) (q (q (w 0x1c0c378869f0eee 0x19e437989610082 0x20b41be81130d42 0x7ec40282ad1066) (w 0x64111802b0aa2 0xfe006803f03d6 0x1eec1498b511939 0x4c01f894d12ae)) (q (w 0x6600c802b001a 0x52432080b11059 0x204c0068019100a 0x8240ee402b801e) (w 0x5c401889cd0246 0x2c0c7854d137e 0x1bc417a800d0032 0xc6009802b0cf2)))) (q (q (q (w 0xc441080c5028d 0x7ec1be86790d3e 0x21cc2d588330292 0x2c2a689bf001e) (w 0xbd400680130032 0x232015c02b100a 0x187c58f83eb081e 0x12bc01286eb187e)) (q (w 0x642a6802b0afe 0x3617a800d0026 0x4e41983dd1041 0x5dc25a80cd0945) (w 0x102200cc5371abe 0x2a8c0fa806b14e2 0x75c0d081db0b8a 0x11d2015c57f0aca))) (q (q (w 0x125416840318716 0x2cbc5718a80807f 0x1ae00687f68093 0xec0fd40739ad2) (w 0x212a01dc06b001e 0x253a035c015035e 0x177c139882108f6 0x7ac387873507e6)) (q (w 0xb24171803280eb 0x1ac03a80db062a 0x19f40c78911122a 0x1fdc2d5833b1056) (w 0x3c004854f001a 0x3c33e800900ba 0x212c5028b348067 0x6c0e8889b0372)))))) (q (q (q (q (q (w 0x13ec53c831500ce 0x9c198812d0592 0x19f40c7803301ee 0x1fdc00785ab0676) (w 0x6e000800d0076 0x165c01a82b71529 0x5401783eb062a 0x3346858d57105e)) (q (w 0x6c002800701e6 0x16ac19d867d031e 0x3401d87f7001e 0x31a200ac0730002) (w 0x744f5401b84e2 0x4c45048012803b 0x1c2c37b82a312c2 0x1cbc3908c39084a))) (q (q (w 0x184304401386fa 0x9cc271847b0caa 0xfcc18a80db0e8a 0x20ca017c72f10be) (w 0x16ac0f5801d0026 0x6c0dd802f0cfa 0x2274039801503f6 0x2014415833b0e5e)) (q (w 0x1fdc0f5800f0b56 0x4e000800d0076 0xec00ac00f10e5 0xc542a38aea8037) (w 0x13c0ac401d910e 0x16fc5b3819f0372 0x8245b589e30b86 0x740dd81d31aaa)))) (q (q (q (w 0x10c401688210902 0x2c0c78d0b07d6 0x1cbc44e80730676 0x32cc0f586f30eee) (w 0x20b4009800d0fee 0x19f402e85ab0002 0xb600d800f0076 0x2764410843315a9)) (q (w 0x15b42ea85af0e02 0xc4c0fd856904e2 0x19f4004802d01b6 0x2014350876f00e6) (w 0x32cc1ff870f0d3a 0x20b4009800d0fee 0x3c2d5801b0002 0x2082016c03b0016))) (q (q (w 0x7405f84810926 0xcec33e800b062a 0x343fb80f303d6 0x2f7200ec00f0b56) (w 0x170c11c89b115be 0x67c050864f036e 0x82459d89e30abe 0x19c00e81bb1aaa)) (q (w 0x23c685812907d6 0xb400380f3019a 0x1cc19d867d031e 0x1bcc3bb872f113a) (w 0x4c00687f71966 0x16ac00d8001105a 0xb2200ec03b001e 0x3dc01383150662))))) (q (q (q (q (w 0x1fdc0c7800503b2 0x6c009801d001a 0x16ac19d882d0cfa 0x3401d87f7001e) (w 0x86405a401d8002 0x26b411b81b91302 0x4942a684af1676 0x19c00687f7031e)) (q (w 0x74659816307d6 0x1fdc2d5867d0676 0x44168013001a 0x4e00d800f0076) (w 0x64c53c8a7f0d05 0x4c09380011452 0x12ac20382c08037 0x177c3d28a5901d6))) (q (q (w 0x6c41081410902 0xfcc630842514d6 0x20140cc882b1872 0x153c31c85ab0cfa) (w 0x249c3a387350e46 0xec042800103d6 0x5f200dc073001e 0x29e444680d300ce)) (q (w 0x32cc66f8a95161a 0x3c2d5867d0676 0x3401d87f7031e 0x4c00d80450afe) (w 0x24b40dc401b8002 0x68a00ec33300ca 0x16ec6508a6900c2 0xcec0b180371ad2)))) (q (q (q (w 0x20ac397885f07e6 0x343fb85ab003a 0x3c00a801b0cfa 0x7ac009818f0002) (w 0x361a880018076 0x2007c3b70001 0xaf4000401396f2 0x6e1cd8000802b)) (q (w 0x200ec2170001 0x1894000402d843e 0xce0a88000805f 0x201ac14d0001) (w 0xdcc000403b86d6 0x1761d08000809f 0xac2030c00d0421 0xef40004065801a))) (q (q (w 0x1ae1b6800080cf 0x2039c36f0001 0xd94000407586e2 0x1fe1b3800080fb) (w 0x2043c39f0001 0x2894000408d873a 0x25e0a780008127 0x204cca930001)) (q (w 0x1d3c000409b976a 0x2a649580008143 0x2056c9970001 0x3415a40af9246) (w 0x2d666080008163 0x205dc00d0285 0x34ec00040bf9a06 0x3163ca80008187))))))) (q (q (q (q (q (q (w 0x2063cb950001 0x195c00040c9999e 0x33657a80008197 0x2068c2c30001) (w 0x36cc00040d393da 0x37e006822881ab 0x2070c41b0001 0x25e400040e58846)) (q (w 0x1de00680768003 0xf2073c00d0d21 0x2d34004400d801a 0x2ba01ec4970c5a) (w 0x4a057c49d04b6 0x21412940eb8322 0x622078c27101df 0x20543f8807780ee))) (q (q (w 0x1902079c1a5010a 0x3d6042807780ee 0x3ce493869d01e5 0x1a7407a40838106) (w 0x3de40a80f5924e 0x814009800f01e5 0x3d43fd40fb8026 0x3c07d8013106a)) (q (w 0x1cbc44e80f081eb 0x3ee10287f081e3 0x1cd40f580ed0bbd 0x64410882b124e) (w 0x16ac005867d00ba 0x34fa081c7f7031e 0x1b5c4e980571926 0x15e0e2872f113a)))) (q (q (q (w 0x4161048d49009d 0xa8c15782a700ae 0x20540e28c3b060a 0x3b437986990a9e) (w 0x4263d9801280af 0xc1412882a30209 0x153c07680570212 0x1cbc44e87f703d6)) (q (w 0x20b400986f30d32 0x3c07a810300af 0x16ac02e801881eb 0x66005818f0cfa) (w 0x245c2dc807f0f4d 0x21ba082c0f50a9e 0x27dc07581cf04c2 0x30fc2dc82850412))) (q (q (w 0x5ba075c013122e 0x1f3440f81098692 0x3c0758104821b 0x1da075c0f50a9e) (w 0x21403bc70f0d3a 0xc2087c013020b 0x25bc31981138816 0x1834190866b03ca)) (q (w 0x20dc41c88150372 0x1a843818787021e 0x3d406480eb0b9e 0x189a08ac00f0a9e) (w 0x1e1c33586330226 0x30da089c3210e06 0x4760df85530086 0x47e12b804100c1))))) (q (q (q (q (w 0x1b7c03285f7023a 0x29c1318b250d8e 0x1fc432081890022 0x1c3c391869d0cf2) (w 0x1bcc3bb872f113a 0x1c0c5918011810a 0x1fc43fe8bf70d42 0x3c08a87f90ffe)) (q (w 0x121a032c0eb0026 0x1d8c3b38729164e 0x2334253840b0af2 0xbec17e896f0c66) (w 0x18343508787037a 0x37408640eb81d2 0x1c3c34e86410ae6 0x4c08781b9010a))) (q (q (w 0x153c07a80650192 0x89413d40658fee 0x22bc36b83cb03da 0x3c4398091010a) (w 0xa9c18180918b9e 0x3b43798699060a 0x1fdc00981c503d6 0x19641580f500ca)) (q (w 0x3d6009800f0105 0x193418180db1101 0x6d40cb8a71062e 0x2cdc328410d8c56) (w 0x30ec18b8c030c9e 0x1a640e2810d103e 0x18ac04c80130de6 0x1f342b680ca8133)))) (q (q (q (w 0x20d440a89db0102 0x26c2d785bf0132 0x1dbc381806501ea 0x20600780130d42) (w 0x3da04cc1b717dd 0x41441a40cb81e2 0x20404c82090196 0x3c00980650a9e)) (q (w 0x1fec00780fa8103 0x94a040c0130102 0x12f204cc72f113a 0x73c00940cb94fe) (w 0x592078c00f102a 0x62407182fd164e 0x70c12686410ae6 0x1ddc387869d0e26))) (q (q (w 0x31d42ed40f58de6 0x3d412b80791926 0x1cbc379889d0d32 0x2ca459286c10a92) (w 0x194166801301e2 0x8a03cc00f102a 0x1d4a011ca790196 0x92c32040cb863e)) (q (w 0x8c3e680dd0196 0x4c03c82091676 0x205404080650a9e 0x16e404d4023801e) (w 0x8e04080650046 0x186020817500c1 0x20540118c5f106d 0x1a840894079801e)))))) (q (q (q (q (q (w 0x20e4306807904d2 0x205404085cf0026 0x1e60118837001e 0x70430584710ec9) (w 0x16e467a8bb70712 0xc8403c801b122e 0x4c40a8023106e 0x20403281b50a9e)) (q (w 0x8e0098105001e 0x19e4007819d0fe1 0x1c4440f40798026 0x10c3fa8a2900aa) (w 0x4c0e381bf164e 0x29c08f87f90a9e 0x1c3c34e86410312 0x214009872f113a))) (q (q (w 0x2ca459282630d8e 0xb3403c800f0fe2 0x4c011808100ca 0xb3400780108087) (w 0x10c3ff8bf70026 0x4601187f900ca 0x33d4104826101dd 0x2274008801b122e)) (q (w 0x1942a780130e5e 0x24461d40118102 0x20ac0e286f30d32 0x1fdc0f582cd0026) (w 0x15a011c0650022 0x8e0118011001e 0x44011800f0205 0x8e30681128023)))) (q (q (q (w 0x10e09881370025 0x25426740558022 0x19607d87fa80af 0x51203cc1a704a9) (w 0x234a040c7b10bda 0x186a048c1cf0522 0xc8418c82f90eee 0x244379826304d2)) (q (w 0x1cf42a88659039e 0x223c09a40918026 0x20440af81370fb2 0x3b440f80810122) (w 0x1964009873d01b6 0xa441e74081801e 0x20402a40918c86 0x278a040c013010a))) (q (q (w 0x213c60283eb00fe 0x2be409c817f0c52 0x2ec44eb857f008a 0x3642dc80810056) (w 0xae02a800f0026 0x1b6c03c82711059 0x11600986790c82 0x21400788130056)) (q (w 0x134440f402b8026 0xae01587f68103 0x184a04ac73d0025 0x2c9c3ab8b290a92) (w 0x11602280e48137 0x3b440f84f700b1 0x1f5c32087c501b6 0x9843a880fc80b3))))) (q (q (q (q (w 0x190436d80db00f2 0x16404080130cf2 0x18202cc013001e 0x1b6c12a8257044a) (w 0x29c07680e901d6 0x206c09b81a50cf2 0x1544009800f1032 0xac02280590b9e)) (q (w 0xbf42fd406180aa 0x151c104847b04ae 0x1b6c5148c4312d2 0x29e37987770cf2) (w 0x1f4c486896f0fa1 0x29c0a2815509c6 0x3242053c0db0026 0x2c9c33580b1054e))) (q (q (w 0x2c6414883f0256 0x9a4011809b104d 0x98c13480a70162 0x1ddc0c480790262) (w 0x3a434e870d0db6 0x19e435086f301ba 0x154400986410e1e 0x18402c80810b9e)) (q (w 0x8e022802b00aa 0x142015c59f009d 0x214011404594d2 0x27cc4da40238026) (w 0x120457984e3031a 0x2fc2bf804480a3 0x19c01187f6808b 0x6401a867c8047)))) (q (q (q (w 0x12143238a6a8033 0x6ec0e180bb055e 0x26ac04c82550082 0x1cd434e80ed010a) (w 0x1ddc33c86db0e1e 0x65428181eb0de6 0x3c416881304e2 0x175201ac0130046)) (q (w 0x15a4368856d01be 0x6ec0e183ed0d26 0x26412a813f04e6 0x2144d584810822) (w 0x1cd434e80ed1042 0x19e436d870f0e8e 0xd40f586a10ede 0x3c416881304e2))) (q (q (w 0xd600980230fee 0x2f8a00cc0190045 0x139427381bd0062 0x22dc05b82431876) (w 0x16ac41980451062 0x6542e785510cfa 0xf140f587f710e6 0x1bcc37887870f26)) (q (w 0x140c00c86790d42 0xd401180e5078a 0x14400940198026 0x59c21e850a8063) (w 0x1061fa879107de 0xc402084e51061 0x1ddc09d813f04e6 0x2f9c39187350e8e)))))))) (q (q (q (q (q (w 0x1c3c37989bd0902 0xd404280191042 0x7ac3fb80ed0026 0x3fc01140198046) (w 0x6400881310026 0x1684027401180ce 0x74046804e8033 0x1804462804e8047)) (q (w 0xb405084330126 0x2e72018c0d10012 0x2adc35384ff083e 0x2db400d8087018a) (w 0xac33840358c3a 0x23c01f803500ba 0x2e40098009005e 0x18746e38031137e))) (q (q (w 0x11c052402b8022 0x2b4c10089411aa6 0x1f4690834b0d4e 0x1c02480a90616) (w 0xc44df80b90056 0x1e008861d1b8e 0x1c4015c97b0fed 0x13c151802f00b6)) (q (w 0x5ac18b859d0b3e 0x1740698d210ce2 0x1f1c6e3861d0356 0x444df80b90b56) (w 0xdd46904007800e 0x9e43218709062e 0x4c2d5861d010a 0xc5c69040318022)))) (q (q (q (w 0x20b418588690076 0x1aac01987030092 0x4c455681870012 0xc4009861d000e) (w 0x2e43e385ab1026 0x13a003c011137e 0x16742cf85230c02 0x2e8a019c61d0ce2)) (q (w 0x2adc03786a7082e 0x6c043805d018a 0x257443580290066 0xaa001c0030022) (w 0x18746908317010a 0xa8c2d587c70026 0xc2c03e80110616 0x6e00889bf0172))) (q (q (w 0x12400181310ed9 0xc400380050036 0x371c05c87c71026 0xe00885ab137e) (w 0x2a42cf81ad009d 0x3141a58671002a 0x187445d8ad31502 0x2f844ac40059b8e)) (q (w 0x26fc05c80050006 0x62001c01100ce 0x4045ab80cd015e 0x125c32489930142) (w 0xfdc0cd40058022 0x20c00880130a9a 0x19d431185bf07d6 0x1e00880130ce6))))) (q (q (q (w 0x153402580cd0201 0x1c1ba809e802b 0xc00888130072 0x14003c0130b56) (w 0x7c04140058006 0xc00980050033 0x1a002c0110b56 0x545f88b5d092e)) (q (w 0x4400c80050022 0x1600985ab0006 0x133439b886319a1 0x15340cd800787da) (w 0x6640f80110026 0x6e40ea800711f5 0x153400c80ad018e 0x207c3e382e509d2))) (w 0xc0088013000a 0x58b56 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,19193397270),(1,139104932593816),(2,1139542660006461592),(5,1761313),(6,130870426294833415283015702),(7,193),(8,115),(9,46),(10,8523364136039457276018),(11,70427492918818678030581896),(14,1417387),(15,127008022519922),(16,139104395960353),(17,97868145991834),(18,1121530462801936498),(22,1400971),(23,98415552807026),(27,9187564028380088311922),(28,121510666362994),(30,623996741539562493402816790642),(33,1269792),(37,127008022642802),(38,7464513553994379998260925821222956),(41,1121528813870334066),(43,7261949482789720653145746348302358),(46,16980091037),(47,74962256293693968092119087),(49,1035946122064060530),(50,8855301946568222302240),(51,183),(52,968390482211733654),(53,1466539),(54,5030572429837740257951814373261448),(57,1466523),(58,1400987),(59,463901001343303694),(61,1121523315976618153),(63,1548459),(68,76473708761179823969853554),(69,5030631862747464349683287845970034),(72,792358098592357409522995871758),(74,262166),(75,120410080436338),(80,14698561675),(81,131945757794336),(85,1139547605459738738),(86,139103388999794),(89,963870385950072966),(90,13758972077),(94,4381530376503201160564180564213905),(95,132502762266769),(96,1121520566727778418),(97,15168258187),(98,16980091048),(99,16980394157),(100,16175087789),(102,124259243548786),(106,139104395952301),(107,8560329681781987885103),(112,120960977576093),(115,4206132396423546994706),(121,8486367065094702358560),(130,56628540203040),(132,1121528812796190873),(133,8855256894083166642233),(136,12214525975),(139,9335174018015335489650),(140,9298276032862875959410),(174,8486322008206566809616),(180,157233317150746),(182,8892371085555059802159),(185,1117019715745267826),(193,9187564043225642450991),(205,8523413684433464639535),(224,7084346955458032042031),(239,75264524642106118937395247),(245,704545),(322,139104396001498),(348,1117019715275235442),(370,136353804386393),(412,75264524574524632911257745),(433,1085494518487900274),(449,3247018815222586720270),(459,127247965455200005283831830),(518,2066283060076048810006),(559,129757875617906),(587,120410953375858),(612,12618608874393092939858),(636,47832447180832),(668,120410751983816),(670,3210102802481504583694),(673,986407080079573106),(678,15504007282),(697,1288077325875019790),(725,12886147105),(766,134705409843314),(767,1121512317907263602),(772,124258908258418),(783,136905641074802),(785,139104664330354),(801,2398328957551801188366),(817,1017933926604423282),(818,9298276030116244635762),(819,30790016974870),(830,12886179873),(834,9298276032863211503730),(844,3449143),(846,3514655),(853,3383583),(877,3547439),(881,1000275199001013012507903836174),(889,420),(892,1121528814205796521),(893,13208332681418425950255),(900,2398346971950310670350),(909,3318105),(912,3481935),(920,3449175),(929,9298240001319628275884),(930,56630755123222),(933,124259109585010),(941,3449191),(942,3837386685925720252463),(956,1121523315238314098),(985,126456051392551),(995,117659959230487),(1014,183623811121199),(1031,1035945574924869696),(1054,311),(1059,136354877808745),(1066,119311441690777),(1073,3547423),(1081,12886081569),(1084,11437526296992653131814),(1105,1771099123350495215630),(1115,136352328237113),(1119,1044962121505898610),(1120,986407080079450226),(1129,35738154893344),(1131,1771099121151471960078),(1138,3481969),(1156,1139547610761625714),(1164,139104597450972),(1165,1139531116342493384),(1171,3506368),(1172,127558852329586),(1179,1116998272919207993),(1204,120410617782426),(1225,986406526230118514),(1245,8338910223695174844530),(1247,1139547610426032242),(1271,1135039062661112010),(1272,292764765258956817),(1278,139104395952309),(1300,132506319544525),(1312,1139543211306008777),(1321,69823546729544850863652978),(1340,136903761952921),(1371,9335174016363585175666),(1373,986403230916870298),(1374,990912329042026610),(1383,136904365744242),(1385,1139547609419292786),(1400,1121523315305160857),(1403,1121520565586559090),(1405,139104395853993),(1437,15168282794),(1441,1288079523354746894),(1448,114912589840528),(1455,1017933926738837618),(1479,1121515066619011186),(1501,132505379938449),(1510,1121524415823773900),(1519,65288783476248604570755208),(1563,183623408468015),(1565,1396163716999208998),(1569,132505849667754),(1574,118207768879242),(1583,544971292731113504),(1589,1040455773099180175),(1640,157233317150742),(1694,12691900403601294032920),(1727,9187564043226314383574),(1755,75264635128894884081246356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568132 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x29042d48bbb16a1 0x188c2fe807f15f6 0x35448c86750372 0x224142803913fa) (w 0x52003c0110b72 0x440038015803e 0x1aac3818090800f 0x1f1c4098cd1010a)) (q (w 0x4c2d58005000e 0xe0338003126e 0x1f1c13880850c85 0x13422f4005905a) (w 0x82411382d511ca 0x334445187090d62 0x9c42a88011010a 0x204c002810b0026))) (q (q (w 0x4400a87c70026 0x35fc0c140078b56 0x15340098639000e 0x204a003c011002a) (w 0x1aba002c5ab000a 0x1fc440c8001072e 0x160c45f40018022 0x199415c83e70372)) (q (w 0xe0a00cc54d0192 0x1400c847b010a 0x16ac003893705ca 0x1f1c40f80030026) (w 0x14e2001c011002a 0x1ec06b8af70b0a 0x20ec1cb87fa800b 0x334432186af04e2)))) (q (q (q (w 0x40088013010a 0x204c05180128003 0x1fdc3d9840c800f 0x6603b87cc802b) (w 0x2143fb801301ba 0x310a00ac013002a 0x125c4c9806900ea 0x1fdc18f80188037)) (q (w 0x16ac00a8013010a 0xe03380031026 0x6e41f28587117d 0x1534567801d0e86) (w 0xe0078002802b 0xd8c529844513dd 0x30400184f7157a 0x30400280110a9a))) (q (q (w 0x15340338013137e 0x28401740058022 0x153424b8b5f003e 0x22dc00040198022) (w 0x198c039874a8003 0x207c0888000803b 0x5b41f540018032 0x153400e80131452)) (q (w 0x1400080198022 0x1704484400180ce 0x2e3c5698ab7018a 0x4408b80030022) (w 0x284626401d8006 0xc27b84970a86 0x9c446b40298022 0x204c3d98085105a))))) (q (q (q (q (w 0xae40f801301da 0x4c03280010052 0xc629a80e0805f 0x113455d80750b51) (w 0xce0018a7909f6 0x1cdc3b0869900ad 0x203c2b9800d0d5e 0x440098085102a)) (q (w 0x2fc0dc403581da 0xd244f8840d02ba 0x4c0188037062e 0x207c07680030022) (w 0x101c69e40318052 0x14f426687ed0e36 0xfcc37187250e6e 0x20ac042838d001a))) (q (q (w 0xd401887dd1066 0x41c008801301da 0xa440f86390006 0x740018011171e) (w 0x360008067005e 0x27436d807104a5 0x36dc264811b0e6e 0x191423d8453004e)) (q (w 0x14840dc82610382 0x1be42f385e112d2 0x1ac03a807f0012 0x25c0198209005a) (w 0x16ec2168c43016a 0x4400184e314f2 0x19c014881f0026 0x7400687f6803b)))) (q (q (q (w 0x360008067005e 0x2840018c4d0a85 0x5a200ec011092e 0xfb437d876110c6) (w 0x242a380f909c2 0x25a448d8131007a 0x7442a84f5085a 0x125c03180a11056)) (q (w 0x4c00680030022 0x1fdc000802b0002 0x3e4278801a801b 0x18c05080091182) (w 0x6e0018011092e 0x7640f80ed0129 0x1fdc000800d0036 0x10c457b400180ce))) (q (q (w 0x33457883eb0012 0xc27b8779003e 0x35a006c0110a9a 0x5403d8b3b179a) (w 0x9430f800d0026 0x3600889bf0a9a 0x208a00ac01100a5 0x8c3ef401b820a)) (q (w 0x1dc5a181b90086 0x21400989270d3a 0x36c26d85ff0036 0x13dc0848b8f012a) (w 0x1c00a80110006 0x1fdc00e80130002 0x1bb43908c368003 0x160c49481bb060a)))))) (q (q (q (q (w 0x182421281b90546 0xfb426a80c30572 0x33406d819b0012 0x324009804b003e) (w 0x207a004c0110a9a 0x1c009800909f2 0x21e2003c7f70002 0x9a441581c501ce)) (q (w 0x234c34c80e304c6 0xc84379809518be 0x1fdc00880131062 0x4003801301e6) (w 0x44055400180ce 0x8433a40078006 0x5c04540098b72 0x1534001892918d6))) (q (q (w 0x2cc09740178022 0x5c0ea81f500da 0x17c06380ad0372 0xc009854d02e6) (w 0x1c439800b031e 0x433e805d0012 0x211c3ae40178022 0x204c19080171056)) (q (w 0x1c41881eb0fee 0x19f402e8009105a 0x52003c0130002 0x1d6c02b400983be) (w 0x1400640158e62 0x2c00880130012 0x1a145ef40058002 0x17c33382a30232)))) (q (q (q (w 0x19f40c780030026 0x1fdc0f580ed000e 0x22dc008800b02e6 0x2f2004c001000a) (w 0x1a1430489bb019e 0x442a680030232 0x341518666801b 0x5cc45b80090032)) (q (w 0x44005818f000a 0x7ac076800710e6 0x52002c0010fee 0xfcc12a86d50d32) (w 0x9c400981eb010a 0x1ecc3fb81eb01da 0x4002882b1026 0x2e3c0dc40078026))) (q (q (w 0xe00180110672 0x2fc00184e30e89 0x21cc33e8007105a 0x20ac3fb81eb01da) (w 0x30ea001c001000a 0x1ecc00188b7107a 0x7ac3fb8013000a 0x780670002)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h55 h59 h61 h79 h95 h97 h103 h112 h117 h125
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2568132 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4050,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1010 82),(R (R Z1795 u97 97) u103 103),Z2958⟩,⟨(R u39 (R u15 Z318 15) 39),Z1212,Z2076,(R u63 Z3269 63)⟩,⟨(R Z559 u79 79),(R (R Z1364 u31 31) u59 59),(R Z2275 u112 112),Z3613⟩,⟨(R u15 Z726 15),Z1507,Z2679,Z3848⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4124 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1070 u81 81),(R u98 Z1841 98),Z2995⟩,⟨Z403,Z1231,(R Z2112 u97 97),Z3341⟩,⟨Z607,Z1401,(R (R Z2326 u111 111) u125 125),Z3684⟩,⟨(R Z803 u48 48),Z1536,(R u117 Z2745 117),Z3883⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1120 82),(R u34 Z1922 34),(R Z3094 u59 59)⟩,⟨(R u65 Z450 65),Z1277,(R u98 Z2163 98),Z3493⟩,⟨(R u15 Z634 15),Z1436,(R Z2378 u112 112),Z3733⟩,⟨Z926,(R u127 (R u95 Z1597 95) 127),(R u117 Z2788 117),Z3923⟩⟩,⟨⟨Z281,Z1182,(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3199 u61 61)⟩,⟨Z522,(R u82 Z1319 82),(R (R Z2222 u111 111) u123 123),Z3559⟩,⟨Z702,(R (R Z1471 u31 31) u61 61),Z2630,Z3792⟩,⟨(R Z967 u81 81),(R Z1658 u128 128),(R (R Z2906 u119 119) u128 128),Z3957⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4061,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1023,(R u34 Z1811 34),(R (R Z2964 u123 123) u125 125)⟩,⟨Z332,Z1216,(R Z2089 u33 33),Z3318⟩,⟨Z571,Z1370,Z2294,Z3617⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1513,Z2683,Z3859⟩⟩,⟨⟨⟨Z174,Z4132,Z174,Z174⟩,(R u18 Z1083 18),(R u39 Z1867 39),Z3003⟩,⟨(R u1 Z420 1),Z1242,(R u34 Z2125 34),Z3452⟩,⟨Z614,Z1407,Z2337,Z3697⟩,⟨Z820,Z1541,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3896⟩⟩,⟨⟨(R u65 Z225 65),Z1130,(R u98 Z1938 98),Z3113⟩,⟨Z471,(R Z1286 u81 81),(R (R Z2191 u47 47) u59 59),Z3500⟩,⟨Z652,Z1440,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3741⟩,⟨Z937,Z1618,Z2795,Z3930⟩⟩,⟨⟨Z289,Z1187,(R u39 Z2017 39),Z3221⟩,⟨(R u15 Z529 15),(R u82 Z1328 82),Z2233,Z3574⟩,⟨Z707,Z1478,(R (R Z2645 u119 119) u123 123),Z3800⟩,⟨(R u18 Z972 18),(R u98 Z1739 98),(R (R Z2910 u119 119) u128 128),(R (R Z4025 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4069,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1048 u17 17) u53 53),(R u98 Z1827 98),Z2969⟩,⟨Z353,Z1223,Z2096,Z3324⟩,⟨Z595,Z1381,(R (R Z2302 u47 47) u61 61),Z3632⟩,⟨(R u15 Z778 15),Z1526,Z2693,Z3868⟩⟩,⟨⟨⟨Z185,(R (R Z4139 u48 48) u112 112),Z185,Z185⟩,(R u82 Z1103 82),(R u117 Z1888 117),(R Z3013 u114 114)⟩,⟨(R u1 Z426 1),(R Z1256 u17 17),(R u98 Z2148 98),Z3464⟩,⟨Z618,Z1423,Z2362,Z3719⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1547,Z2767,Z3903⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1151 u31 31) u55 55),(R u98 Z1948 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z489,(R u18 Z1293 18),Z2198,Z3524⟩,⟨Z664,Z1447,Z2594,Z3765⟩,⟨Z951,(R Z1630 u31 31),Z2872,Z3938⟩⟩,⟨⟨Z300,Z1191,Z2056,(R (R Z3225 u125 125) u128 128)⟩,⟨Z536,(R u82 Z1334 82),Z2253,Z3579⟩,⟨Z716,(R u95 Z1487 95),Z2653,Z3829⟩,⟨(R u18 Z985 18),(R u39 Z1752 39),Z2922,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4077,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u117 Z1059 117),(R u98 Z1837 98),(R Z2990 u50 50)⟩,⟨Z398,Z1227,Z2103,Z3333⟩,⟨Z601,Z1395,Z2320,Z3641⟩,⟨(R u15 Z783 15),Z1532,(R Z2697 u114 114),Z3876⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4157,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1113 82),(R u34 Z1906 34),Z3071⟩,⟨(R u65 Z443 65),Z1265,(R u98 Z2157 98),Z3472⟩,⟨(R u15 Z630 15),Z1429,Z2374,Z3725⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u127 (R u95 Z1586 95) 127),(R u117 Z2781 117),Z3912⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1157 95),(R u39 Z1962 39),Z3177⟩,⟨(R Z510 u66 66),(R u18 Z1303 18),(R Z2218 u111 111),Z3542⟩,⟨(R Z670 u79 79),Z1464,(R (R Z2619 u55 55) u59 59),Z3774⟩,⟨Z963,(R u95 Z1635 95),(R Z2884 u55 55),Z3946⟩⟩,⟨⟨(R u15 Z314 15),Z1202,(R (R Z2062 u103 103) u112 112),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z547,Z1344,Z2265,Z3595⟩,⟨Z721,Z1502,(R Z2670 u50 50),Z3839⟩,⟨(R u82 Z1000 82),Z1781,(R (R Z2935 u59 59) u61 61),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4055,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1011 82),Z1799,(R (R Z2959 u123 123) u125 125)⟩,⟨(R u39 Z319 39),Z1213,Z2077,(R u63 Z3271 63)⟩,⟨(R Z560 u79 79),(R (R Z1366 u31 31) u59 59),Z2276,Z3614⟩,⟨(R u15 Z729 15),Z1508,Z2680,Z3849⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4127,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,Z1850,Z2997⟩,⟨Z404,Z1235,(R Z2114 u97 97),Z3424⟩,⟨Z611,Z1402,(R (R Z2328 u111 111) u125 125),Z3686⟩,⟨Z814,Z1538,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3884⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1121 82),(R u98 Z1932 98),(R Z3096 u59 59)⟩,⟨(R u65 Z452 65),Z1280,Z2166,Z3495⟩,⟨Z643,Z1437,(R Z2379 u112 112),Z3735⟩,⟨Z934,(R u95 (R Z1600 u79 79) 95),(R u117 Z2789 117),Z3924⟩⟩,⟨⟨Z282,Z1184,(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3200 u61 61)⟩,⟨(R u15 Z524 15),(R u82 Z1322 82),Z2223,Z3560⟩,⟨Z703,(R (R Z1473 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3793⟩,⟨(R Z969 u81 81),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2907 u119 119) u128 128),Z3959⟩⟩⟩,⟨⟨⟨⟨Z88,Z4063,Z88,Z88⟩,Z1025,(R u34 Z1813 34),Z2965⟩,⟨(R (R Z350 u79 79) u103 103),Z1217,Z2091,Z3319⟩,⟨Z579,(R u95 Z1372 95),(R (R Z2297 u47 47) u61 61),Z3618⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1515,Z2690,Z3860⟩⟩,⟨⟨⟨Z175,(R (R Z4135 u48 48) u112 112),Z175,Z175⟩,(R u18 Z1087 18),(R (R Z1877 u33 33) u53 53),Z3004⟩,⟨(R u1 Z421 1),Z1247,(R u34 Z2128 34),Z3460⟩,⟨Z615,Z1412,Z2339,Z3704⟩,⟨(R (R Z826 u79 79) u112 112),Z1542,(R (R u117 Z2751 117) u125 125),Z3900⟩⟩,⟨⟨(R u65 Z226 65),Z1132,(R u98 Z1942 98),Z3117⟩,⟨Z472,(R Z1287 u81 81),(R (R Z2193 u47 47) u59 59),Z3505⟩,⟨Z653,Z1441,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3745⟩,⟨(R Z940 u17 17),Z1623,Z2799,(R (R Z3931 u48 48) u112 112)⟩⟩,⟨⟨Z293,Z1188,(R u39 Z2021 39),Z3222⟩,⟨(R u15 Z530 15),(R u82 Z1329 82),(R Z2245 u48 48),Z3575⟩,⟨Z712,Z1479,(R (R Z2646 u119 119) u123 123),Z3813⟩,⟨(R u18 Z974 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2911 u128 128),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4070 u48 48) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u117 Z1053 117),(R u98 Z1828 98),Z2972⟩,⟨Z386,Z1224,Z2097,Z3325⟩,⟨Z597,(R u95 Z1384 95),Z2307,Z3633⟩,⟨(R u15 Z779 15),Z1528,(R Z2694 u114 114),Z3873⟩⟩,⟨⟨⟨Z186,(R (R Z4140 u48 48) u112 112),Z186,Z186⟩,(R u82 Z1107 82),(R u117 Z1898 117),(R Z3015 u114 114)⟩,⟨(R u65 Z434 65),(R Z1259 u17 17),(R u98 Z2151 98),Z3465⟩,⟨(R u15 Z621 15),Z1424,Z2363,Z3721⟩,⟨(R u82 Z906 82),Z1548,Z2768,Z3907⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1153 u31 31) u55 55),(R u98 Z1949 98),(R Z3121 u123 123)⟩,⟨Z497,(R u18 Z1297 18),Z2205,Z3536⟩,⟨(R Z665 u79 79),Z1452,Z2610,Z3769⟩,⟨Z952,(R Z1631 u31 31),(R Z2880 u55 55),Z3939⟩⟩,⟨⟨(R u15 Z308 15),Z1192,(R (R Z2058 u103 103) u112 112),(R (R Z3226 u125 125) u128 128)⟩,⟨Z541,Z1337,Z2257,Z3582⟩,⟨Z718,(R Z1498 u125 125),Z2656,Z3830⟩,⟨(R u82 Z997 82),(R u39 Z1763 39),Z2932,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4078,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u117 Z1064 117),(R u98 Z1838 98),(R Z2991 u50 50)⟩,⟨Z400,Z1228,Z2106,Z3335⟩,⟨Z604,Z1398,(R (R Z2323 u111 111) u125 125),Z3652⟩,⟨(R u15 Z785 15),Z1533,(R Z2699 u114 114),Z3880⟩⟩,⟨⟨⟨Z194,Z4163,Z194,Z194⟩,(R u82 Z1114 82),(R u34 Z1910 34),Z3087⟩,⟨(R u65 Z446 65),Z1267,(R u98 Z2158 98),Z3488⟩,⟨(R u15 Z631 15),Z1430,Z2375,Z3726⟩,⟨Z917,(R u127 (R u95 Z1588 95) 127),(R u117 Z2782 117),Z3914⟩⟩,⟨⟨Z244,(R u95 Z1160 95),(R u39 Z1971 39),Z3194⟩,⟨Z512,(R u18 Z1306 18),(R (R Z2219 u111 111) u123 123),Z3543⟩,⟨Z671,(R Z1468 u31 31),(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨(R Z964 u81 81),(R u95 Z1637 95),Z2897,Z3951⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1208,Z2064,(R u63 Z3265 63)⟩,⟨Z548,Z1349,Z2269,Z3596⟩,⟨Z722,Z1503,(R Z2671 u50 50),Z3840⟩,⟨(R u82 Z1007 82),Z1782,(R (R Z2938 u59 59) u61 61),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4056 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1012 82),(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u39 (R u15 Z320 15) 39),Z1214,Z2080,(R u63 Z3273 63)⟩,⟨(R Z564 u79 79),(R (R Z1367 u31 31) u59 59),Z2281,Z3615⟩,⟨(R u15 Z735 15),Z1509,Z2681,Z3854⟩⟩,⟨⟨⟨Z139,Z4129,Z139,Z139⟩,(R u18 Z1077 18),Z1852,Z2998⟩,⟨Z405,Z1236,(R Z2115 u97 97),Z3445⟩,⟨Z612,Z1403,Z2329,Z3688⟩,⟨Z815,Z1539,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3885⟩⟩,⟨⟨(R u1 Z213 1),Z1126,(R u98 Z1936 98),Z3111⟩,⟨Z455,(R Z1282 u81 81),Z2170,Z3496⟩,⟨Z650,Z1438,(R Z2381 u112 112),Z3737⟩,⟨Z935,Z1606,Z2793,Z3925⟩⟩,⟨⟨Z287,Z1185,Z2011,(R Z3201 u61 61)⟩,⟨(R u15 Z525 15),(R u82 Z1323 82),Z2226,Z3566⟩,⟨Z705,(R u95 Z1474 95),(R (R Z2642 u119 119) u123 123),Z3794⟩,⟨Z970,(R u98 Z1735 98),(R Z2908 u119 119),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4064,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1037,Z1824,Z2966⟩,⟨(R (R Z351 u79 79) u103 103),Z1218,Z2093,Z3321⟩,⟨Z593,(R u95 Z1373 95),(R (R Z2299 u47 47) u61 61),Z3619⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1516,Z2691,Z3861⟩⟩,⟨⟨⟨Z176,(R (R Z4137 u48 48) u112 112),Z176,Z176⟩,(R u18 Z1089 18),(R u117 Z1886 117),Z3007⟩,⟨(R u1 Z423 1),Z1248,(R u34 Z2131 34),Z3462⟩,⟨Z616,Z1413,(R Z2351 u48 48),Z3706⟩,⟨(R (R Z827 u79 79) u112 112),Z1545,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3901⟩⟩,⟨⟨(R u65 Z227 65),Z1135,(R u98 Z1943 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z486,Z1288,(R (R Z2195 u47 47) u59 59),Z3517⟩,⟨Z654,Z1442,(R u117 Z2525 117),Z3756⟩,⟨(R Z941 u17 17),(R Z1628 u31 31),(R Z2805 u114 114),Z3934⟩⟩,⟨⟨(R Z296 u66 66),Z1189,(R Z2037 u48 48),Z3223⟩,⟨(R u15 Z531 15),(R u82 Z1331 82),(R Z2249 u48 48),Z3577⟩,⟨Z714,(R u95 Z1484 95),Z2647,Z3823⟩,⟨(R u18 Z981 18),Z1746,Z2912,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4073,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1057,(R u98 Z1829 98),Z2977⟩,⟨Z391,Z1225,Z2100,Z3327⟩,⟨Z599,(R Z1391 u123 123),Z2309,Z3635⟩,⟨(R u15 Z780 15),Z1529,(R Z2695 u114 114),Z3874⟩⟩,⟨⟨⟨Z187,Z4154,Z187,Z187⟩,(R u82 Z1108 82),(R (R Z1900 u97 97) u103 103),(R Z3016 u114 114)⟩,⟨(R u65 Z437 65),(R Z1260 u17 17),(R u98 Z2152 98),Z3467⟩,⟨(R u15 Z622 15),Z1427,Z2364,Z3722⟩,⟨(R u82 Z907 82),Z1551,(R (R Z2776 u50 50) u53 53),Z3908⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1154 u31 31) u55 55),(R u98 Z1950 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z498,(R u18 Z1299 18),Z2211,Z3539⟩,⟨(R Z667 u79 79),Z1453,(R (R Z2615 u55 55) u59 59),Z3771⟩,⟨Z953,(R u95 Z1633 95),(R Z2881 u55 55),Z3944⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1197,(R (R Z2059 u103 103) u112 112),(R (R Z3227 u125 125) u128 128)⟩,⟨Z542,Z1341,Z2258,Z3589⟩,⟨Z719,Z1500,Z2664,Z3835⟩,⟨(R u82 Z998 82),(R u39 Z1764 39),(R (R Z2933 u59 59) u61 61),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4114,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u117 Z1065 117),(R u98 Z1839 98),Z2992⟩,⟨Z401,Z1229,Z2109,Z3337⟩,⟨Z605,Z1399,(R Z2324 u111 111),Z3665⟩,⟨Z789,Z1534,(R u117 Z2732 117),Z3881⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4164,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),(R u34 Z1916 34),(R Z3092 u59 59)⟩,⟨(R u65 Z447 65),Z1268,(R u98 Z2160 98),Z3489⟩,⟨(R u15 Z632 15),Z1432,(R Z2376 u112 112),Z3730⟩,⟨Z922,(R u127 (R u95 Z1592 95) 127),(R u117 Z2783 117),Z3916⟩⟩,⟨⟨Z275,(R u95 Z1166 95),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3196⟩,⟨(R u15 Z518 15),Z1311,(R Z2220 u123 123),Z3547⟩,⟨Z694,(R (R Z1469 u31 31) u61 61),Z2623,Z3789⟩,⟨(R Z965 u81 81),(R u95 Z1638 95),Z2898,(R (R Z3952 u48 48) u112 112)⟩⟩,⟨⟨(R u39 Z316 39),Z1210,Z2065,(R u63 Z3266 63)⟩,⟨Z554,Z1355,(R Z2270 u112 112),Z3602⟩,⟨Z723,Z1504,(R Z2673 u50 50),Z3841⟩,⟨(R u82 Z1008 82),Z1792,Z2946,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4059,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1021,(R u34 Z1810 34),(R (R Z2961 u123 123) u125 125)⟩,⟨Z329,Z1215,(R Z2086 u33 33),Z3317⟩,⟨Z565,(R u95 Z1368 95),Z2283,Z3616⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1510,Z2682,Z3858⟩⟩,⟨⟨⟨Z172,Z4131,Z172,Z172⟩,(R u18 Z1081 18),(R u39 Z1854 39),Z3001⟩,⟨(R u1 Z417 1),Z1239,(R u34 Z2119 34),Z3451⟩,⟨Z613,Z1404,Z2335,Z3690⟩,⟨Z817,Z1540,(R (R u117 Z2749 117) u119 119),Z3886⟩⟩,⟨⟨(R u65 Z221 65),Z1129,(R u98 Z1937 98),Z3112⟩,⟨Z459,(R Z1285 u81 81),Z2174,Z3498⟩,⟨Z651,Z1439,Z2488,Z3739⟩,⟨Z936,Z1617,Z2794,Z3929⟩⟩,⟨⟨Z288,Z1186,(R u39 Z2014 39),Z3220⟩,⟨Z528,(R u82 Z1325 82),Z2231,Z3572⟩,⟨Z706,(R u95 Z1475 95),(R Z2644 u123 123),Z3799⟩,⟨(R u18 Z971 18),(R u98 Z1736 98),(R (R Z2909 u119 119) u128 128),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4068,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1046 u17 17) u53 53),(R u98 Z1826 98),Z2968⟩,⟨(R (R Z352 u79 79) u103 103),Z1222,Z2094,Z3323⟩,⟨Z594,(R u95 Z1379 95),(R (R Z2300 u47 47) u61 61),Z3620⟩,⟨Z777,Z1525,Z2692,Z3866⟩⟩,⟨⟨⟨Z184,(R (R Z4138 u48 48) u112 112),Z184,Z184⟩,(R u18 Z1094 18),Z1887,(R Z3012 u114 114)⟩,⟨(R u1 Z424 1),Z1251,(R u98 Z2145 98),Z3463⟩,⟨Z617,Z1415,Z2361,Z3718⟩,⟨(R (R Z828 u79 79) u112 112),Z1546,Z2753,Z3902⟩⟩,⟨⟨(R u65 Z231 65),Z1141,(R u98 Z1944 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z488,(R u18 Z1290 18),(R (R Z2196 u47 47) u59 59),Z3521⟩,⟨Z663,Z1444,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3763⟩,⟨Z950,(R Z1629 u31 31),Z2859,Z3936⟩⟩,⟨⟨(R Z298 u66 66),Z1190,Z2053,(R (R Z3224 u125 125) u128 128)⟩,⟨Z532,(R u82 Z1332 82),Z2252,Z3578⟩,⟨Z715,(R u95 Z1485 95),Z2652,Z3826⟩,⟨(R u18 Z983 18),(R u39 Z1751 39),Z2920,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4075,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u117 Z1058 117),(R u98 Z1836 98),Z2978⟩,⟨Z394,Z1226,Z2102,Z3328⟩,⟨Z600,Z1394,Z2311,Z3639⟩,⟨(R u15 Z782 15),Z1530,(R Z2696 u114 114),Z3875⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4156,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1109 82),Z1905,(R Z3017 u114 114)⟩,⟨(R u65 Z440 65),Z1264,(R u98 Z2154 98),Z3469⟩,⟨Z628,Z1428,Z2365,Z3724⟩,⟨(R u82 Z910 82),(R u127 (R u95 Z1583 95) 127),(R (R Z2778 u50 50) u53 53),(R (R Z3909 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1155 u31 31) u55 55),Z1955,(R Z3123 u128 128)⟩,⟨(R Z509 u66 66),(R u18 Z1302 18),(R (R Z2217 u111 111) u123 123),Z3540⟩,⟨(R Z668 u79 79),Z1455,(R (R Z2616 u55 55) u59 59),Z3773⟩,⟨Z962,(R u95 Z1634 95),(R Z2883 u55 55),Z3945⟩⟩,⟨⟨(R u39 Z310 39),Z1200,(R (R Z2061 u103 103) u112 112),(R Z3228 u125 125)⟩,⟨Z546,Z1343,Z2259,Z3591⟩,⟨Z720,Z1501,Z2665,Z3837⟩,⟨(R u82 Z999 82),Z1780,(R (R Z2934 u59 59) u61 61),(R (R Z4041 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),(R (R Z4115 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u117 Z1069 117),(R u98 Z1840 98),Z2994⟩,⟨Z402,Z1230,(R Z2111 u97 97),Z3339⟩,⟨Z606,Z1400,(R (R Z2325 u111 111) u125 125),Z3683⟩,⟨Z794,Z1535,(R u117 Z2733 117),Z3882⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4167,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1119 82),(R u34 Z1917 34),(R Z3093 u59 59)⟩,⟨(R u65 Z449 65),Z1271,(R u98 Z2161 98),Z3491⟩,⟨(R u15 Z633 15),Z1433,(R Z2377 u112 112),Z3732⟩,⟨Z924,(R u127 (R u95 Z1594 95) 127),(R u117 Z2787 117),Z3918⟩⟩,⟨⟨Z276,(R Z1178 u119 119),(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z3198 u61 61)⟩,⟨(R u15 Z519 15),(R u82 Z1316 82),(R (R Z2221 u111 111) u123 123),Z3553⟩,⟨Z701,(R (R Z1470 u31 31) u61 61),Z2624,Z3791⟩,⟨(R Z966 u81 81),(R u95 Z1640 95),Z2901,Z3955⟩⟩,⟨⟨(R u15 Z317 15),Z1211,Z2067,(R u63 Z3268 63)⟩,⟨Z558,(R (R Z1363 u31 31) u59 59),(R Z2271 u112 112),Z3603⟩,⟨(R u15 Z725 15),Z1506,Z2678,Z3847⟩,⟨(R u82 Z1009 82),(R (R Z1794 u97 97) u103 103),Z2948,Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
